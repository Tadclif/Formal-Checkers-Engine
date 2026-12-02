Require Import Coq.ZArith.ZArith.
Require Import Coq.Init.Nat.
Require Import Coq.Bool.Bool.
Require Import Coq.Arith.EqNat.
Require Import Coq.Arith.PeanoNat.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Arith.Le.
Require Import Coq.Arith.Arith.
Require Import Coq.Arith.Compare_dec.
Require Import Lia.
Require Import Coq.Logic.FunctionalExtensionality.
Import ListNotations.
Require Import Coq.Logic.ProofIrrelevance.

Open Scope string_scope.
Open Scope Z_scope.
Open Scope nat_scope.
Open Scope bool_scope.


(* Players: there are two players, Black and White. *)
Inductive Player : Type :=
  | Black
  | White.


(* Boolean equality on players; used to check a piece's owner. *)
Definition player_eqb (p1 p2 : Player) : bool :=
  match p1, p2 with
  | White, White => true
  | Black, Black => true
  | _, _ => false
  end.

(* The opposite player. Used for turn changes and board mirroring. *)
Definition flip_player (p : Player) : Player :=
  match p with
  | Black => White
  | White => Black
  end.

(* Forward direction depends on player *)
Definition forward_dir (p : Player) : Z :=
  match p with
  | White => -1  (* White moves "down" the board *)
  | Black => 1 (* Black moves "up" the board *)
  end.

(* Piece types: every piece starts as a Man; Kings move differently. *)
Inductive PieceType : Type :=
  | Man
  | King.

(* A Piece consists of its owner and whether it's a man or king *)
Record Piece : Type := {
  owner : Player;
  ptype : PieceType
}.

(* A BoundedNat8 is not just a nat: it is a number paired with a proof that it is
   less than 8. Off-board coordinates therefore cannot be constructed at all. *)
Definition BoundedNat8 := { n : nat | n < 8 }.

(* Board coordinates: (row, col), each a BoundedNat8, so 0 <= row, col <= 7. *)
Record Coord : Type := {
  row : BoundedNat8;
  col : BoundedNat8
}.

(* A Man is promoted when it lands on the opponent's back row. *)
Definition should_promote (p : Player) (r : nat) : bool :=
  match p with
  | White => r =? 0
  | Black => r =? 7
  end.


(* Two kinds of move. A SingleMove goes from a source to a destination. A MultiJump
   is a source plus the list of squares landed on, all within ONE turn. Without this
   split, a multi-jump would look like one player taking several turns in a row. *)
Inductive Move :=
| SingleMove : Coord -> Coord -> Move
| MultiJump : Coord -> list Coord -> Move.

(* Converts (src, dst) pairs into SingleMoves. *)
Definition convert_to_moves (l : list (Coord * Coord)) : list Move :=
  map (fun '(src, dst) => SingleMove src dst) l.

(* ===========================
      FORMATTING BOUNDS
===============================  *)

(* Converts a nat into a BoundedNat8 when it is less than 8, building the proof. *)
Definition to_bounded_nat8 (n : nat) : option BoundedNat8 :=
  match lt_dec n 8 with
  | left pf => Some (exist _ n pf)
  | right _ => None
  end.

(* All BoundedNat8 values 0..7, prebuilt so we can iterate over them. *)
Definition all_bounded8 : list BoundedNat8 :=
  fold_right (fun n acc =>
    match to_bounded_nat8 n with
    | Some bn => bn :: acc
    | None => acc
    end
  ) [] (seq 0 8).


(* All 64 board coordinates, (0,0) through (7,7). *)
Definition all_coords : list Coord :=
  List.concat (List.map (fun r =>
    List.map (fun c =>
      {| row := r; col := c |}
    ) all_bounded8
  ) all_bounded8).
  
(* ===========================
    end  FORMATTING BOUNDS
===============================  *)





(* ===========================
      THIS IS WHAT A BOARD IS 
===============================  *)
(* A board is a function from coordinates to optional pieces:
   Some p means piece p is there; None means the square is empty. *)
Definition Board := Coord -> option Piece.

(* Game states. *)
Inductive GameState :=
  | InProgress (b : Board) (next : Player)
  | Won (winner : Player)
  | Draw
  | IllegalMove.

(* Squares where row + col is even are dark. Checkers is played only on dark squares. *)
Definition is_dark_square (r c : nat) : bool :=
  Nat.even (r + c).


(* Safe constructor: given proofs that r < 8 and c < 8, builds the coordinate (r, c).
   The bound proofs travel inside the Coord, so later proofs never re-establish them. *)
Definition mkCoord (r c : nat) (Hr : r < 8) (Hc : c < 8) : Coord :=
  {| row := exist _ r Hr; col := exist _ c Hc |}.


(* Checked constructor: decides the bounds itself, so it returns an option Coord.
   mkCoord is still preferred in proofs, since an option adds a case to handle. *)
Definition mkCoord_checked (r c : nat) : option Coord :=
  match lt_dec r 8, lt_dec c 8 with
  | left Hr, left Hc => Some (mkCoord r c Hr Hc)
  | _, _ => None
  end.


(* Whether player p has any piece on the board. Used to detect a win by capture. *)
Definition has_piece (b : Board) (p : Player) : bool :=
  existsb (fun r =>
    existsb (fun c =>
      match mkCoord_checked r c with
      | Some coord =>
          match b coord with
          | Some pc => player_eqb (owner pc) p
          | None => false
          end
      | None => false
      end
    ) (seq 0 8)
  ) (seq 0 8).


(* Project a coordinate's row or column to a plain nat, for ordinary arithmetic. *)
Definition row_nat (c : Coord) : nat := proj1_sig (row c).
Definition col_nat (c : Coord) : nat := proj1_sig (col c).

(* Boolean equality on coordinates. *)
Definition eqb_coord (c1 c2 : Coord) : bool :=
  Nat.eqb (row_nat c1) (row_nat c2) &&
  Nat.eqb (col_nat c1) (col_nat c2).

(* Remove a piece from a board *)
Definition remove_piece (b : Board) (coord : Coord) : Board :=
  fun c => if eqb_coord c coord then None else b c.

(* Midpoint of two coordinates (the square jumped over), when it exists. *)
Definition mid_coord (src dst : Coord) : option Coord :=
  let r := row_nat src in
  let c := col_nat src in
  let r' := row_nat dst in
  let c' := col_nat dst in
  if ((r + r') mod 2 =? 0) && ((c + c') mod 2 =? 0) then
    let rm := (r + r') / 2 in
    let cm := (c + c') / 2 in
    mkCoord_checked rm cm
  else None.

(* Place a piece on a board. *)
Definition place_piece (b : Board) (coord : Coord) (p : Piece) : Board :=
  fun c => if (Nat.eqb (row_nat c) (row_nat coord)) && (Nat.eqb (col_nat c) (col_nat coord))
           then Some p else b c.

(* Apply a move. DOES NOT CHECK LEGALITY.
   Moves the piece, promotes it if needed, and removes a captured piece on a jump. *)
Definition apply_move (b : Board) (src dst : Coord) : Board :=
  match b src with
  | None => b
  | Some pc =>
    let b1 := remove_piece b src in
    let b2 := remove_piece b1 dst in
    let promoted_pc :=
      if andb (match ptype pc with | Man => true | King => false end)
              (should_promote (owner pc) (row_nat dst))
      then {| owner := owner pc; ptype := King |}
      else pc in
    let b3 := place_piece b2 dst promoted_pc in
    match mid_coord src dst with
    | Some m =>
        let row_diff :=
          if row_nat dst <? row_nat src then row_nat src - row_nat dst
          else row_nat dst - row_nat src in
        let col_diff :=
          if col_nat dst <? col_nat src then col_nat src - col_nat dst
          else col_nat dst - col_nat src in
        let is_jump :=
          (row_diff =? 2) && (col_diff =? 2) in
        if is_jump then remove_piece b3 m else b3
    | None => b3
    end
  end.


(* ===========================
      end THIS IS WHAT A BOARD IS 
===============================  *)

(* ===========================
      making a test board 
===============================  *)
(* An empty board. *)
Definition test_empty_board : Board := fun _ => None.
(* =========================== *)


(* ===========================
      CHECKER MAN LOGIC 
===============================  *)

(* Specification of a legal (non-capturing) step by a Man. *)
Inductive LegalManMove : Board -> Player -> Coord -> Coord -> Prop :=
| LM_DiagStep : forall (b : Board) (pl : Player)
                       (r c r' c' : nat)
                       (Hr : r < 8) (Hc : c < 8)
                       (Hr' : r' < 8) (Hc' : c' < 8),
    let src := mkCoord r c Hr Hc in
    let dst := mkCoord r' c' Hr' Hc' in
    (* Piece at source must be a Man owned by the player *)
    b src = Some {| owner := pl; ptype := Man |} ->
    (* Destination must be empty *)
    b dst = None ->
    (* Must move forward diagonally, depending on player *)
    (* Written as additions, so nat subtraction cannot truncate at 0 *)
    (match pl with
     | White => r = r' + 1
     | Black => r' = r + 1
     end) ->
    (c' = c + 1 \/ c = c' + 1) ->
    (* Must land on a dark square *)
    Nat.even (r' + c') = true ->
    LegalManMove b pl src dst.

(* Example: a single Black man at (2,2). *)
Definition test_board : Board :=
  fun coord =>
    if (row_nat coord =? 2) && (col_nat coord =? 2) then
      Some {| owner := Black; ptype := Man |}
    else
      None.

Definition src_test1 : Coord := mkCoord 2 2 ltac:(lia) ltac:(lia).
Definition dst_test1 : Coord := mkCoord 3 3 ltac:(lia) ltac:(lia). (* Forward-right for Black *)

(* Example: a Black man at (2,2) may step to (3,3). *)
Lemma black_man_can_move_forward_right :
  LegalManMove test_board Black src_test1 dst_test1.
Proof.
  unfold src_test1, dst_test1, test_board.
  apply LM_DiagStep with (r := 2) (c := 2) (r' := 3) (c' := 3).
  - simpl. reflexivity. 
  - simpl. reflexivity.
  - simpl. reflexivity.  (* 3 = 2 + 1 *)
  - simpl. left. reflexivity.  (* 3 = 2 + 1 *)
  - reflexivity.
Qed.

(* Specification of a legal capture by a Man. *)
Inductive LegalManJump : Board -> Player -> Coord -> Coord -> Prop :=
| LMJ_Jump : forall (b : Board) (pl : Player)
                    (r c r' c' : nat)
                    (Hr : r < 8) (Hc : c < 8)
                    (Hr' : r' < 8) (Hc' : c' < 8)
                    (Hrm : ((r + r') / 2) < 8)
                    (Hcm : ((c + c') / 2) < 8),
    let src := mkCoord r c Hr Hc in
    let dst := mkCoord r' c' Hr' Hc' in
    let mid := mkCoord ((r + r') / 2) ((c + c') / 2) Hrm Hcm in
    (* Source must contain a player's man *)
    b src = Some {| owner := pl; ptype := Man |} ->
    (* Destination must be empty *)
    b dst = None ->
    (* Jump must be forward 2 rows (depends on player) *)
    (match pl with
     | White => r = r' + 2
     | Black => r' = r + 2
     end) ->
    (* Jump must be 2 columns diagonally *)
    (c' = c + 2 \/ c = c' + 2) ->
    (* Middle square must contain an opponent's piece *)
    (b mid = Some {| owner := match pl with | White => Black | Black => White end; ptype := Man |}
  \/ b mid = Some {| owner := match pl with | White => Black | Black => White end; ptype := King |}) ->
    (* Must land on a dark square *)
    Nat.even (r' + c') = true ->
    LegalManJump b pl src dst.

(* Bound proofs for small constants, used in the jump example below. *)
Definition lt_n_8 (n : nat) (H : n < 8) : n < 8 := H.
Definition lt_2_8 := lt_n_8 2 ltac:(repeat constructor).
Definition lt_3_8 := lt_n_8 3 ltac:(repeat constructor).
Definition lt_4_8 := lt_n_8 4 ltac:(repeat constructor).
Definition lt_5_8 := lt_n_8 5 ltac:(repeat constructor).

Definition mid1 : Coord := mkCoord 3 3 ltac:(repeat constructor) ltac:(repeat constructor).

Definition src1 : Coord := mkCoord 2 2 lt_2_8 lt_2_8.
Definition dst1 : Coord := mkCoord 4 4 lt_4_8 lt_4_8.

Definition board1 : Board :=
  place_piece
    (place_piece test_empty_board src1 {| owner := Black; ptype := Man |})
    mid1
    {| owner := White; ptype := Man |}.


(* Example: a Black man at (2,2) may capture a White man at (3,3), landing on (4,4). *)
Lemma black_man_jump_valid : LegalManJump board1 Black src1 dst1.
Proof.
  apply LMJ_Jump with
    (r := 2) (c := 2) (r' := 4) (c' := 4)
    (Hr := lt_2_8) (Hc := lt_2_8)
    (Hr' := lt_4_8) (Hc' := lt_4_8)
    (Hrm := lt_3_8) (Hcm := lt_3_8).
  all: simpl; reflexivity || (left; reflexivity).
Qed.


(* Multi-jumps: a sequence of legal jumps, each on the board left by the previous one. *)
Inductive LegalManMultiJump : Board -> Player -> Coord -> Coord -> list Coord -> Prop :=
| LMMJ_Single : forall b p src dst,
    LegalManJump b p src dst ->
    LegalManMultiJump b p src dst []
| LMMJ_Next : forall b p src mid dst rest next_b,
    LegalManJump b p src mid ->
    apply_move b src mid = next_b ->
    LegalManMultiJump next_b p mid dst rest ->
    LegalManMultiJump b p src dst (mid :: rest).
    
(* ===========================
      end CHECKER MAN LOGIC
===============================  *)



(* ===========================
      CHECKER KING LOGIC
===============================  *)

(* Same structure as the Man rules, except Kings may move in both row directions. *)

Inductive LegalKingMove : Board -> Player -> Coord -> Coord -> Prop :=
| LKM_DiagStep :
    forall (b : Board) (pl : Player)
           (src dst : Coord),
      b src = Some {| owner := pl; ptype := King |} ->
      b dst = None ->
      let r := row_nat src in
      let c := col_nat src in
      let r' := row_nat dst in
      let c' := col_nat dst in
      (r' = r + 1 \/ r = r' + 1) ->
      (c' = c + 1 \/ c = c' + 1) ->
      Nat.even (r' + c') = true ->
      LegalKingMove b pl src dst.

Inductive LegalKingJump : Board -> Player -> Coord -> Coord -> Prop :=
| LKJ_Jump :
    forall (b : Board) (pl : Player)
           (src dst mid : Coord),
      row_nat mid = (row_nat src + row_nat dst) / 2 ->
      col_nat mid = (col_nat src + col_nat dst) / 2 ->
      b src = Some {| owner := pl; ptype := King |} ->
      b dst = None ->
      (row_nat dst = row_nat src + 2 \/ row_nat src = row_nat dst + 2) ->
      (col_nat dst = col_nat src + 2 \/ col_nat src = col_nat dst + 2) ->
      (b mid = Some {| owner := flip_player pl; ptype := Man |}
       \/ b mid = Some {| owner := flip_player pl; ptype := King |}) ->
      Nat.even (row_nat dst + col_nat dst) = true ->
      LegalKingJump b pl src dst.
    

(* Example: a White king at (3,3) captures a Black man at (2,2). *)
Definition src_k := mkCoord 3 3 ltac:(repeat constructor) ltac:(repeat constructor).
Definition dst_k := mkCoord 1 1 ltac:(repeat constructor) ltac:(repeat constructor).
Definition mid_k := mkCoord 2 2 ltac:(repeat constructor) ltac:(repeat constructor).

Definition board_white_king_jump : Board :=
  place_piece
    (place_piece test_empty_board mid_k {| owner := Black; ptype := Man |})
    src_k
    {| owner := White; ptype := King |}.

Lemma white_king_jump_valid :
  LegalKingJump board_white_king_jump White src_k dst_k.
Proof.
  unfold board_white_king_jump, src_k, dst_k, mid_k.
  apply LKJ_Jump with (mid := mkCoord 2 2 ltac:(repeat constructor) ltac:(repeat constructor)).
  - simpl. reflexivity. (* row_nat mid = (row_nat src + row_nat dst) / 2 *)
  - simpl. reflexivity. (* col_nat mid = (col_nat src + col_nat dst) / 2 *)
  - simpl. repeat rewrite Nat.eqb_refl. reflexivity.
  - simpl. reflexivity.
  - simpl. (* 3 = 1 + 2 *)
    right. reflexivity.
  - simpl. (* 3 = 1 + 2 *)
    right. reflexivity.
  - simpl. (* middle piece is Black *)
    left. simpl. repeat rewrite Nat.eqb_refl. reflexivity.
  - simpl. reflexivity. (* destination is a dark square *)
Qed.
(* ===========================
      end CHECKER KING LOGIC
===============================  *)




(* ===========================
      Legality Validation
===============================  *)
(* Any legal single move: a Man step or jump, or a King step or jump. *)
Inductive LegalMove : Board -> Player -> Coord -> Coord -> Prop :=
  | Move_ManStep : forall b p src dst,
      LegalManMove b p src dst -> LegalMove b p src dst
  | Move_ManJump : forall b p src dst,
      LegalManJump b p src dst -> LegalMove b p src dst
  | Move_KingStep : forall b p src dst,
      LegalKingMove b p src dst -> LegalMove b p src dst
  | Move_KingJump : forall b p src dst,
      LegalKingJump b p src dst -> LegalMove b p src dst.



(* Executable (boolean) versions of the legality specifications above. *)
Definition check_LegalManMove (b : Board) (p : Player) (src dst : Coord) : bool :=
  match (b src, b dst) with
  | (Some pc, None) =>
    match pc with
    | {| owner := pl; ptype := Man |} =>
      player_eqb pl p
      && ((match p with
          | White => row_nat src =? row_nat dst + 1
          | Black => row_nat dst =? row_nat src + 1
          end)
          && ((col_nat dst =? col_nat src + 1) || (col_nat src =? col_nat dst + 1)))
      && (row_nat dst <? 8) && (col_nat dst <? 8)
      && (Nat.even (row_nat dst + col_nat dst))
    | _ => false
    end
  | _ => false
  end.

(* Executable check for a Man capture. *)
Definition check_LegalManJump (b : Board) (p : Player) (src dst : Coord) : bool :=
  match (b src, b dst, mid_coord src dst) with
  | (Some pc, None, Some mid) =>
    match pc with
    | {| owner := pl; ptype := Man |} =>
      player_eqb pl p
      && ((match p with
            | White => row_nat src =? row_nat dst + 2
            | Black => row_nat dst =? row_nat src + 2
          end)
          && ((col_nat dst =? col_nat src + 2) || (col_nat src =? col_nat dst + 2)))
      && (match b mid with
          | Some midp => negb (player_eqb (owner midp) p)
          | None => false
          end)
      && (row_nat dst <? 8) && (col_nat dst <? 8)
      && (Nat.even (row_nat dst + col_nat dst))
    | _ => false
    end
  | _ => false
  end.

(* Executable check for a King step. *)
Definition check_LegalKingMove (b : Board) (p : Player) (src dst : Coord) : bool :=
  match (b src, b dst) with
  | (Some pc, None) =>
    match pc with
    | {| owner := pl; ptype := King |} =>
      player_eqb pl p
      && ((row_nat dst =? row_nat src + 1) || (row_nat src =? row_nat dst + 1))
      && ((col_nat dst =? col_nat src + 1) || (col_nat src =? col_nat dst + 1))
      && (row_nat dst <? 8) && (col_nat dst <? 8)
      && (Nat.even (row_nat dst + col_nat dst))
    | _ => false
    end
  | _ => false
  end.

(* Executable check for a King capture. *)
Definition check_LegalKingJump (b : Board) (p : Player) (src dst : Coord) : bool :=
  match (b src, b dst, mid_coord src dst) with
  | (Some pc, None, Some mid) =>
    match pc with
    | {| owner := pl; ptype := King |} =>
      player_eqb pl p
      && ((row_nat dst =? row_nat src + 2) || (row_nat src =? row_nat dst + 2))
      && ((col_nat dst =? col_nat src + 2) || (col_nat src =? col_nat dst + 2))
      && (match b mid with
          | Some midp => negb (player_eqb (owner midp) p)
          | None => false
          end)
      && (row_nat dst <? 8) && (col_nat dst <? 8)
      && (Nat.even (row_nat dst + col_nat dst))
    | _ => false
    end
  | _ => false
  end.

(* Executable check for any legal single move. *)
Definition check_LegalMove (b : Board) (p : Player) (src dst : Coord) : bool :=
  check_LegalManMove b p src dst
  || check_LegalManJump b p src dst
  || check_LegalKingMove b p src dst
  || check_LegalKingJump b p src dst.

(* Check if a player has any legal moves *)
Definition has_legal_moves (b : Board) (p : Player) : bool :=
  existsb (fun src =>
    match b src with
    | Some pc =>
        if player_eqb (owner pc) p then
          existsb (fun dst => check_LegalMove b p src dst) all_coords
        else false
    | None => false
    end) all_coords.

(* End player p's turn on board b: p wins if the opponent has no pieces left, the game
   is a draw if the opponent has no legal move, and otherwise the opponent moves next. *)
Definition end_turn (b : Board) (p : Player) : GameState :=
  let opponent := flip_player p in
  if negb (has_piece b opponent) then Won p
  else if negb (has_legal_moves b opponent) then Draw
  else InProgress b opponent.

(* Advance the game by one single move: the next state if the move is legal,
   IllegalMove otherwise. *)
Definition game_step (g : GameState) (src dst : Coord) : GameState :=
  match g with
  | InProgress b p =>
    if check_LegalMove b p src dst then end_turn (apply_move b src dst) p
    else IllegalMove
  | _ => g
  end.


(* Executable check that a list of landing squares is a legal Man multi-jump.
   n is fuel to guarantee termination. *)
Fixpoint check_LegalManMultiJump (n : nat) (b : Board) (p : Player) (src : Coord) (jumps : list Coord) : bool :=
  match n with
  | 0 => false
  | S n' =>
      match jumps with
      | [] => false
      | dst :: rest =>
          if check_LegalManJump b p src dst then
            let b' := apply_move b src dst in
            match rest with
            | [] => true
            | _ => check_LegalManMultiJump n' b' p dst rest
            end
          else false
      end
  end.


(* Plays out a Man multi-jump one hop at a time, returning each intermediate state.
   The turn does not change between hops; validate_move_sequence ends the turn afterwards. *)
Fixpoint validate_jump_sequence (g : GameState) (start : Coord) (jumps : list Coord) : list GameState :=
  match jumps with
  | nil => [g]
  | dst :: rest =>
      match g with
      | InProgress b p =>
          if check_LegalManJump b p start dst then
            let b' := apply_move b start dst in
            let next := InProgress b' p in 
            g :: validate_jump_sequence next dst rest
          else g :: [IllegalMove]
      | _ => [g]
      end
  end.


(* King version of check_LegalManMultiJump. *)
Fixpoint check_LegalKingMultiJump (n : nat) (b : Board) (p : Player) (src : Coord) (jumps : list Coord) : bool :=
  match n with
  | 0 => false
  | S n' =>
      match jumps with
      | [] => false
      | dst :: rest =>
          if check_LegalKingJump b p src dst then
            let b' := apply_move b src dst in
            match rest with
            | [] => true
            | _ => check_LegalKingMultiJump n' b' p dst rest
            end
          else false
      end
  end.

(* King version of check_LegalManMultiJump. *)
Fixpoint validate_king_jump_sequence (g : GameState) (start : Coord) (jumps : list Coord) : list GameState :=
  match jumps with
  | nil => [g]
  | dst :: rest =>
      match g with
      | InProgress b p =>
          if check_LegalKingJump b p start dst then
            match mid_coord start dst with
            | Some m =>
                let b1 := remove_piece b start in
                let b2 := remove_piece b1 m in
                let b3 :=
                  place_piece b2 dst
                    (match b start with Some pc => pc | None => {| owner := p; ptype := King |} end) in
                let next := InProgress b3 p in
                g :: validate_king_jump_sequence next dst rest
            | None => g :: [IllegalMove]
            end
          else g :: [IllegalMove]
      | _ => [g]
      end
  end.

(* After the last hop of a multi-jump, end the turn (pass play, or detect a win/draw). *)
Definition finish_multijump (g : GameState) : GameState :=
  match g with
  | InProgress b p => end_turn b p
  | _ => g
  end.

(* Apply a sequence of moves, validating each one; returns every state along the way. *)
Fixpoint validate_move_sequence (g : GameState) (moves : list Move) : list GameState :=
  match moves with
  | nil => [g]
  | m :: rest =>
      match g with
      | InProgress b p =>
          match m with
          | SingleMove src dst =>
              if check_LegalMove b p src dst then
                let next := game_step g src dst in
                g :: validate_move_sequence next rest
              else g :: [IllegalMove]

          | MultiJump start jumps =>
              (* Look at what piece is at the start *)
              match b start with
              | Some pc =>
                  if player_eqb (owner pc) p then
                    match pc.(ptype) with
                    | Man =>
                        if check_LegalManMultiJump 20 b p start jumps then
                          let states := validate_jump_sequence g start jumps in
                          let next := finish_multijump (last states g) in
                          g :: validate_move_sequence next rest
                        else g :: [IllegalMove]
                    | King =>
                        if check_LegalKingMultiJump 20 b p start jumps then
                          let states := validate_king_jump_sequence g start jumps in
                          let next := finish_multijump (last states g) in
                          g :: validate_move_sequence next rest
                        else g :: [IllegalMove]
                    end
                  else g :: [IllegalMove]
              | None => g :: [IllegalMove]
              end
          end
      | _ => [g]
      end
  end.


(* ===========================
    end  Legality Validation end
===============================  *)


(* ===========================
      Board Render Stuff and Traces
===============================  *)

(* Rendering: turns boards and move sequences into text traces, so games can be
   inspected with Compute. *)

(* w/b for men, W/B for kings. *)
Definition show_piece (p : Piece) : string :=
  match p.(owner), p.(ptype) with
  | White, Man => "w"
  | White, King => "W"
  | Black, Man => "b"
  | Black, King => "B"
  end.

(* One square: its piece, or '.' if empty. *)
Definition show_cell (b : Board) (r c : nat) : string :=
  match mkCoord_checked r c with
  | Some coord =>
      match b coord with
      | Some p => show_piece p
      | None => "."
      end
  | None => "?"  
  end.

(* A whole board as one string per row, top row first. *)
Definition show_board (b : Board) : list string :=
  map (fun r =>
    String.concat " " (map (show_cell b (7 - r) ) (seq 0 8))
  ) (seq 0 8).

(* Result markers for finished games. *)
Definition W : string := "WHITE WINS".
Definition B : string := "BLACK WINS".
Definition D : string := "DRAW".
Definition ILLEGAL : string := "ILLEGAL MOVE".


(* Render a game state: the board, or a result marker. *)
Definition show_gamestate (g : GameState) : list string :=
  match g with
  | InProgress b p => show_board b
  | Won p => match p with 
            | White => W :: nil
            | Black => B :: nil
            end
  | Draw => D :: nil
  | IllegalMove => ILLEGAL :: nil
  end.

(* Render every state reached by playing a list of moves. *)
Definition trace_game_boards (g : GameState) (moves : list Move) : list (list string) :=
  map show_gamestate (validate_move_sequence g moves).
(* ===========================
      end Render Stuff end
===============================  *)





(* ===========================
      Trace stuff (translates renders into a way we can read nicely)
===============================  *)

(* Flatten a trace into lines, with a separator line between boards. *)
Definition flatten_traces (traces : list (list string)) : list string :=
  flat_map (fun board => app board (String (Ascii true false false false false false false false) EmptyString :: nil)) traces.

(* A newline character. *)
Definition newline : string :=
  String (Ascii.ascii_of_nat 10) EmptyString.

(* A trace as a single printable string. *)
Definition show_trace (traces : list (list string)) : string :=
  newline ++ String.concat newline (flatten_traces traces).

(* ===========================
     end  Trace stuff end
===============================  *)




(* ===========================
      Helpful Boards to use when Testing
===============================  *)
(* Quad board: each player has four men on their home row. *)
Definition quad : Board :=
  fun coord =>
    let r := row_nat coord in
    let c := col_nat coord in
    if is_dark_square r c then
      match r with
      | 0 => Some {| owner := Black; ptype := Man |}
      | 7 => Some {| owner := White; ptype := Man |}
      | _ => None
      end
    else None.

Definition quad_state : GameState := InProgress quad Black.

Definition starting_board : Board :=
  fun coord =>
    let r := row_nat coord in
    let c := col_nat coord in
    if is_dark_square r c then
      if Nat.ltb r 3 then Some {| owner := Black; ptype := Man |}
      else if Nat.leb 5 r then Some {| owner := White; ptype := Man |}
      else None
    else None.

Definition initial_state : GameState := InProgress starting_board Black.
(* ===========================
      end Helpful Boards end
===============================  *)


(* ===========================
     Initial tests of game logic
===============================  *)

(* test of basic moves *)
Definition moves1 : list (Coord * Coord) :=
  [ ((mkCoord 2 6 ltac:(repeat constructor) ltac:(repeat constructor)),
   (mkCoord 3 7 ltac:(repeat constructor) ltac:(repeat constructor))) ].

Definition moves4 : list Move :=
  [ SingleMove (mkCoord 2 6 ltac:(repeat constructor) ltac:(repeat constructor))
               (mkCoord 3 7 ltac:(repeat constructor) ltac:(repeat constructor));

    SingleMove (mkCoord 5 1 ltac:(repeat constructor) ltac:(repeat constructor))
               (mkCoord 4 0 ltac:(repeat constructor) ltac:(repeat constructor));

    SingleMove (mkCoord 3 7 ltac:(repeat constructor) ltac:(repeat constructor))
               (mkCoord 4 6 ltac:(repeat constructor) ltac:(repeat constructor));

    SingleMove (mkCoord 4 0 ltac:(repeat constructor) ltac:(repeat constructor))
               (mkCoord 3 1 ltac:(repeat constructor) ltac:(repeat constructor))
  ].

Compute show_trace [show_board starting_board].

Compute show_trace (trace_game_boards initial_state moves4).

Compute check_LegalManMove starting_board Black (mkCoord 2 6 ltac:(repeat constructor) ltac:(repeat constructor)) (mkCoord 3 7 ltac:(repeat constructor) ltac:(repeat constructor)).

(* tests of basic jumps *)

(* fastest jump possible in game *)
Definition moves3j : list Move :=
  [ SingleMove (mkCoord 2 2 ltac:(repeat constructor) ltac:(repeat constructor))
               (mkCoord 3 3 ltac:(repeat constructor) ltac:(repeat constructor));

    SingleMove (mkCoord 5 5 ltac:(repeat constructor) ltac:(repeat constructor))
               (mkCoord 4 4 ltac:(repeat constructor) ltac:(repeat constructor));

    SingleMove (mkCoord 3 3 ltac:(repeat constructor) ltac:(repeat constructor))
               (mkCoord 5 5 ltac:(repeat constructor) ltac:(repeat constructor))
  ].

Compute show_trace (trace_game_boards initial_state moves3j).

(* Multi-jump example on the quad board *)
Compute show_trace [show_board quad].

(* Local notations for writing move lists compactly; scoped to this section only. *)
Section LocalNotations.

Notation "'(' r ',' c ')'" := (mkCoord r c ltac:(lia) ltac:(lia)) (at level 0).
Notation "src -->> dst" := (SingleMove src dst) (at level 50).
Notation "src ==>> [ dst1 ; dst2 ]" := (MultiJump src [dst1; dst2]) (at level 50).

Definition movesMJ1 : list Move :=
  [ (0,0) -->> (1,1);
    (7,1) -->> (6,0);
    (1,1) -->> (2,2);
    (6,0) -->> (5,1);
    (2,2) -->> (3,1);
    (5,1) -->> (4,2);
    (0,2) -->> (1,3);
    (7,3) -->> (6,4);
    (0,4) -->> (1,5);
    (7,5) -->> (6,6);
    (3,1) ==>> [ (5,3) ; (7,5) ]
  ].

End LocalNotations.

Compute show_trace (trace_game_boards quad_state movesMJ1).



(* KING JUMPS*)
Definition mj_srcK : Coord := mkCoord 2 2 ltac:(lia) ltac:(lia).
Definition mj_mid1K : Coord := mkCoord 3 3 ltac:(lia) ltac:(lia).
Definition mj_mid2K : Coord := mkCoord 5 5 ltac:(lia) ltac:(lia).
Definition mj_dst1K : Coord := mkCoord 4 4 ltac:(lia) ltac:(lia).
Definition mj_dst2K : Coord := mkCoord 6 6 ltac:(lia) ltac:(lia).

Definition mj_boardK : Board :=
  place_piece
    (place_piece
      (place_piece test_empty_board mj_mid2K {| owner := Black; ptype := Man |})
      mj_mid1K {| owner := Black; ptype := Man |})
    mj_srcK {| owner := White; ptype := King |}.

Compute show_trace [show_board mj_boardK].

Definition kingMJ_state : GameState := InProgress mj_boardK White.

Definition moves1kj : list Move :=
  [ SingleMove (mkCoord 2 2 ltac:(repeat constructor) ltac:(repeat constructor))
               (mkCoord 4 4 ltac:(repeat constructor) ltac:(repeat constructor))
  ].

  Definition moves1kMJ : list Move :=
  [ MultiJump (mkCoord 2 2 ltac:(lia) ltac:(lia))
              [ (mkCoord 4 4 ltac:(lia) ltac:(lia));
                (mkCoord 6 6 ltac:(lia) ltac:(lia)) ]
  ].

Compute show_trace (trace_game_boards kingMJ_state moves1kMJ).


(* ==================================================================================================
    END OF CHECKERS RULES. BEGINNING OF PARRALLEL GAME CHECKS
================================================================================================== *)


(* Goal: if the second player always mirrors the first player's move, the second
   player can never win. The final theorem is stated below; its proof is open. *)

(* HELPER LEMMAS *)

(* 7 - (7 - r) = r, which appears whenever a coordinate is mirrored twice. *)
Lemma nat_sub_sub :
  forall r, r <= 7 -> 7 - (7 - r) = r.
Proof.
  intros. lia.
Qed.

(* Two BoundedNat8s with the same number are equal, whatever their bound proofs
   (by proof irrelevance). *)
Lemma eq_bounded_nat8 :
  forall (n : nat) (p1 p2 : n < 8),
    exist (fun n => n < 8) n p1 = exist _ n p2.
Proof.
  intros. apply f_equal. apply proof_irrelevance.
Qed.

(* Coordinates with equal row and column are equal. *)
Lemma Coord_eq :
  forall (c1 c2 : Coord),
    row_nat c1 = row_nat c2 ->
    col_nat c1 = col_nat c2 ->
    c1 = c2.
Proof.
  intros [ [n1 pr1] [m1 pc1] ] [ [n2 pr2] [m2 pc2] ] Hr Hc.
  simpl in Hr, Hc.
  (* extract that the nat parts are equal *)
  assert (Hn : n1 = n2) by exact Hr.
  assert (Hm : m1 = m2) by exact Hc.
  (* rewrite the existentials *)
  subst n2 m2.
  (* show dependent parts equal via proof irrelevance *)
  assert (Hp1 : pr1 = pr2) by apply proof_irrelevance.
  assert (Hp2 : pc1 = pc2) by apply proof_irrelevance.
  subst pr2 pc2.
  reflexivity.
Qed.

(* ===========================
     FLIP BOARD
===============================  *)

Lemma lt_7_sub (n : nat) (H : n < 8) : 7 - n < 8.
Proof. lia. Qed.

(* Mirroring a coordinate: (r, c) maps to (7 - r, 7 - c). *)
Definition mirror_coord (c : Coord) : Coord :=
  let r := row_nat c in
  let co := col_nat c in
  mkCoord (7 - r) (7 - co) (lt_7_sub r (proj2_sig (row c))) (lt_7_sub co (proj2_sig (col c))).

(* Mirror both ends of a move. *)
Definition mirror_move (m : Coord * Coord) : Coord * Coord :=
  (mirror_coord (fst m), mirror_coord (snd m)).


(* Mirror a piece: swap its owner, keep its type. *)
Definition mirror_piece (p : Piece) : Piece :=
  {|
    owner := flip_player (owner p);
    ptype := ptype p
  |}.

(* A copycat sequence: every second move mirrors the move just before it. *)
Inductive copycat_sequence : list (Coord * Coord) -> Prop :=
  | copycat_nil : copycat_sequence []
  | copycat_one : forall m, copycat_sequence [m]
  | copycat_step : forall m1 m2 rest,
      m2 = mirror_move m1 ->
      copycat_sequence rest ->
      copycat_sequence (m1 :: m2 :: rest).


(* Mirror a board: rotate it 180 degrees and swap every piece's owner. *)
Definition mirror_board (b : Board) : Board :=
  fun c =>
    match b (mirror_coord c) with
    | Some p => Some (mirror_piece p)
    | None => None
    end.

(* Mirroring is an involution. *)
Lemma mirror_coord_involutive :
  forall c, row_nat c <= 7 -> col_nat c <= 7 ->
            mirror_coord (mirror_coord c) = c.
Proof.
  intros c Hr Hc.
  destruct c as [[r Hr'] [c' Hc']]. simpl in *.

  (* mirror_coord (mirror_coord c) = mkCoord (7 - (7 - r)) (7 - (7 - c')) ... *)
  apply Coord_eq.
  - apply nat_sub_sub. lia.
  - apply nat_sub_sub. lia.
Qed.


Lemma solve_sub_eq :
  forall x y : nat,
    x <= 7 -> y <= 7 -> 7 - x = y -> x = 7 - y.
Proof.
  intros x y Hx Hy H.
  rewrite <- H. lia.
Qed.

Lemma eqb_coord_eq : forall c1 c2,
  eqb_coord c1 c2 = true -> c1 = c2.
Proof.
  intros [ [r1 Hr1] [c1 Hc1] ] [ [r2 Hr2] [c2 Hc2] ].
  simpl.
  unfold eqb_coord.
  simpl.
  intros H.
  apply andb_true_iff in H as [Hr_eq Hc_eq].
  apply Nat.eqb_eq in Hr_eq.
  apply Nat.eqb_eq in Hc_eq.
  apply Coord_eq; assumption.
Qed.

Lemma row_nat_le_7 : forall c : Coord, row_nat c <= 7.
Proof.
  intros [ [r Hr] [c' Hc] ]. unfold row_nat. simpl.
  lia.
Qed.

(* Mirror a whole GameState *)
Definition mirror_gamestate (g : GameState) : GameState :=
  match g with
  | InProgress b p => InProgress (mirror_board b) (flip_player p)
  | Won Black => Won White
  | Won White => Won Black
  | Draw => Draw
  | IllegalMove => IllegalMove
  end.

(* ===========================
     end FLIP BOARD end
===============================  *)


(* Theorem (OPEN): starting from the quad board, if White always mirrors Black's
   previous move, then no state reached along the way is a White win.
   Status: stated, proof not yet complete. Admitted below so the file compiles. *)
Theorem copycat_cannot_lose :
  forall moves,
    copycat_sequence moves ->
    forall s, In s (validate_move_sequence quad_state (convert_to_moves moves)) ->
      match s with
      | Won White => False
      | _ => True
      end.
Proof.
Admitted.
