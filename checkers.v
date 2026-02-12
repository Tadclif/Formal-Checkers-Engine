Require Import Coq.ZArith.ZArith.
Require Import Coq.Init.Nat.
Require Import Coq.Bool.Bool.
Require Import Coq.Arith.EqNat.
Require Import Coq.Arith.PeanoNat.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Arith.PeanoNat.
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


(* Players: There are two players, black and white. these are the pieces *)
Inductive Player : Type :=
  | Black
  | White.


(* used later when checking if the owner of a piece is the correct player *)
Definition player_eqb (p1 p2 : Player) : bool :=
  match p1, p2 with
  | White, White => true
  | Black, Black => true
  | _, _ => false
  end.

(* Switch piece to opposite player. Will help with flipping the board later *)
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

(* Piece Types: Man is default, they move differently so we need different types *)
Inductive PieceType : Type :=
  | Man
  | King.

(* A Piece consists of its owner and whether it's a man or king *)
Record Piece : Type := {
  owner : Player;
  ptype : PieceType
}.

(* All coords are less than 8 so it makes life easier to define Coord this way. This definition is 
Bounded nat is not just a nat, it is a number paired with a proof that nat is less than 8. *)
Definition BoundedNat8 := { n : nat | n < 8 }.

(* Board coordinates: (row, col), where 0 ≤ row, col_nat ≤ 7 because they are bounded nates*)
Record Coord : Type := {
  row : BoundedNat8;
  col : BoundedNat8
}.

(* Check if a player should be promoted after landing on final row_nat *)
Definition should_promote (p : Player) (r : nat) : bool :=
  match p with
  | White => r =? 0
  | Black => r =? 7
  end.


(* The difference between the two types of move is very important. A sigle move is just from a source coord to a destination coord, but a multijump requires a bit more thought. Later, the way we define a multijump to be legal, is if the first jump is legal, and then there is still another legal jump. Since that would technically mean that a player doing a multijump would be doing 2 turns in one turn. With two types of move, we are able to put the source coord and then a list of coords that denotes the sequence of jumps, all of which happens in ONE TURN. *)
Inductive Move :=
| SingleMove : Coord -> Coord -> Move
| MultiJump : Coord -> list Coord -> Move.

(* allows me to use my old moves from before i made the inductive Move Type when doing new moves *)
Definition convert_to_moves (l : list (Coord * Coord)) : list Move :=
  map (fun '(src, dst) => SingleMove src dst) l.

(* ===========================
      FORMATTING BOUNDS
===============================  *)

(*creates a proof for any natural number so that it may be a bounded nat. Allows us to make nats into natural numbers *)
Definition to_bounded_nat8 (n : nat) : option BoundedNat8 :=
  match lt_dec n 8 with
  | left pf => Some (exist _ n pf)
  | right _ => None
  end.

(*makes all nats 0-7 into boundedNat8. a pre built list of our possible nats so we can do like 'for all r in all_bounded8' instead of building them each time*)
Definition all_bounded8 : list BoundedNat8 :=
  fold_right (fun n acc =>
    match to_bounded_nat8 n with
    | Some bn => bn :: acc
    | None => acc
    end
  ) [] (seq 0 8).


(* Same as all_bounded8 but premakes the list of all coordinate pairs on the board. (0,0)->(7,7) *)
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
(* We represent the board as a function from coordinates to optional pieces. For all input coords, there is the 'option Piece'. either returns some p (there is a piece there) or None (the space is empty) *)
Definition Board := Coord -> option Piece.

(* Game state. Possible states of what the game can be *)
Inductive GameState :=
  | InProgress (b : Board) (next : Player)
  | Won (winner : Player)
  | Draw
  | IllegalMove.

(*  All of the coords where r+c add to even numbers are dark squares, all coords with odd sums are light squares. Checkers is played on the dark squares so all useful coords must fit this bool *)
Definition is_dark_square (r c : nat) : bool :=
  Nat.even (r + c).


(* if you prove that r and c is less than 8, it will make a coord (r,c). the proofs are usually dumb, but this is makes our proofs easier. Since we wrap the 'lt8' inside the coordinate, we do not have to prove it later. It is a safe constructor *)
Definition mkCoord (r c : nat) (Hr : r < 8) (Hc : c < 8) : Coord :=
  {| row := exist _ r Hr; col := exist _ c Hc |}.


(* even BETTER constructor where you dont need to provide the proofs like before. I still use the other one, since the type of this one is an option Coord, where mkCoord is a coord. 
more options = more to prove *)
Definition mkCoord_checked (r c : nat) : option Coord :=
  match lt_dec r 8, lt_dec c 8 with
  | left Hr, left Hc => Some (mkCoord r c Hr Hc)
  | _, _ => None
  end.


(* checks if player p has any piece on the board true if they do false if they dont. pretty cut and dry, butsuper helpful when checking for win-by-taking-all-pieces *)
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


(* takes ordered pair of boundedNat8 (r,c) -> just row part or col part as plain nat nums. Good because boundedNat8 ensures that the nats are lt8, but can still use nat arithmetic in proofs *)
Definition row_nat (c : Coord) : nat := proj1_sig (row c).
Definition col_nat (c : Coord) : nat := proj1_sig (col c).

(*checks if two coords are the same coord. obviously helpful*)
Definition eqb_coord (c1 c2 : Coord) : bool :=
  Nat.eqb (row_nat c1) (row_nat c2) &&
  Nat.eqb (col_nat c1) (col_nat c2).

(* Remove a piece from a board *)
Definition remove_piece (b : Board) (coord : Coord) : Board :=
  fun c => if eqb_coord c coord then None else b c.

(*midpoint of two coords. makes proving jumps are valid much easier.*)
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

(* place piece onto a board *)
Definition place_piece (b : Board) (coord : Coord) (p : Piece) : Board :=
  fun c => if (Nat.eqb (row_nat c) (row_nat coord)) && (Nat.eqb (col_nat c) (col_nat coord))
           then Some p else b c.

(* Apply a move (DOES NOT CHECK LEGALITY)
Given a board and a move from source to destination, it returns a new board with the move applied. Checks if the piece needs to be promoted and removes captured pieces. Super useful  *)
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
(* this is just a sanity check of what making a board looks like *)
Definition test_empty_board : Board := fun _ => None.
(* =========================== *)


(* ===========================
      CHECKER MAN LOGIC 
===============================  *)

(* now this is where it gets fun. it is the inductive type of what a legal move is. comments in the block show what things we are checking to ensure a move is allowed. *)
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
    (match pl with
     | White => r' = r - 1
     | Black => r' = r + 1
     end) ->
    (c' = c + 1 \/ c' = c - 1) ->
    (* Must land on a dark square *)
    Nat.even (r' + c') = true ->
    LegalManMove b pl src dst.

(*making a test board and placing a piece at 2,2 so that i can move it and see if it works *)
Definition test_board : Board :=
  fun coord =>
    if (row_nat coord =? 2) && (col_nat coord =? 2) then
      Some {| owner := Black; ptype := Man |}
    else
      None.

(*source and destintion for the first test*)
Definition src_test1 : Coord := mkCoord 2 2 ltac:(lia) ltac:(lia).
Definition dst_test1 : Coord := mkCoord 3 3 ltac:(lia) ltac:(lia). (* Forward-right for White *)

(* silly test case to make sure that movement of pieces works *)
Lemma black_man_can_move_forward_right :
  LegalManMove test_board Black src_test1 dst_test1.
  unfold src_test1, dst_test1, test_board.
  apply LM_DiagStep with (r := 2) (c := 2) (r' := 3) (c' := 3).
  - simpl. reflexivity. 
  - simpl. reflexivity.
  - simpl. reflexivity.  (* 3 = 2 + 1 *)
  - simpl. left. reflexivity.  (* 3 = 2 + 1 *)
  - reflexivity.
Qed.

(*logic here gets pretty repetitive with tiny differences. same as a legal move but a lil different*)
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
     | White => r' = r - 2
     | Black => r' = r + 2
     end) ->
    (* Jump must be 2 columns diagonally *)
    (c' = c + 2 \/ c' = c - 2) ->
    (* Middle square must contain an opponent's piece *)
    (b mid = Some {| owner := match pl with | White => Black | Black => White end; ptype := Man |}
  \/ b mid = Some {| owner := match pl with | White => Black | Black => White end; ptype := King |}) ->
    (* Must land on a dark square *)
    Nat.even (r' + c') = true ->
    LegalManJump b pl src dst.

(*i wrote this before i changed to the BoundedNat but dont to change it. literally only used to check if the jump logic works *)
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


(* stupid test case to be like yo this is a jump yes it works *)
Lemma black_man_jump_valid : LegalManJump board1 Black src1 dst1.
Proof.
  apply LMJ_Jump with
    (r := 2) (c := 2) (r' := 4) (c' := 4)
    (Hr := lt_2_8) (Hc := lt_2_8)
    (Hr' := lt_4_8) (Hc' := lt_4_8)
    (Hrm := lt_3_8) (Hcm := lt_3_8).
  all: simpl; reflexivity || (left; reflexivity).
Qed.


(*MULTI JUMP SUPPORT*)
(*same logic as before but now for multijumps. multi jumps are just several legal jumps in a row*)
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
      end CHECKER KING LOGIC
===============================  *)

(*This ENTIRE section is the Man Logic repeater but with King rules not Man rules. not gonna explain it all because its the same *)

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
      (r' = r + 1 \/ r' = r - 1) ->
      (c' = c + 1 \/ c' = c - 1) ->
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
      (row_nat dst = row_nat src + 2 \/ row_nat dst = row_nat src - 2) ->
      (col_nat dst = col_nat src + 2 \/ col_nat dst = col_nat src - 2) ->
      (b mid = Some {| owner := flip_player pl; ptype := Man |}
       \/ b mid = Some {| owner := flip_player pl; ptype := King |}) ->
      Nat.even (row_nat dst + col_nat dst) = true ->
      LegalKingJump b pl src dst.
    

(*tests for king jumps and king moves*)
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
  - simpl. (* Is row_nat dst = row_nat src + 2 \/ row_nat dst = row_nat src - 2 *)
    right. reflexivity.
  - simpl. (* Is col_nat dst = col_nat src + 2 \/ col_nat dst = col_nat src - 2 *)
    right. reflexivity.
  - simpl. (* middle piece is Black *)
    left. simpl. repeat rewrite Nat.eqb_refl. reflexivity.
  - simpl. reflexivity. (* parity odd *)
Qed.
(* ===========================
      end CHECKER KING LOGIC
===============================  *)




(* ===========================
      Legality Validation
===============================  *)
(* General Legal Move *)
(* Wrapping all legal move types into one so that we can say any move is a legalMove, regardless of what type of legal move it is. Useful in proofs later. makes it so i dont have to say legalJump or Legalmove or legalking or legal etc *)
Inductive LegalMove : Board -> Player -> Coord -> Coord -> Prop :=
  | Move_ManStep : forall b p src dst,
      LegalManMove b p src dst -> LegalMove b p src dst
  | Move_ManJump : forall b p src dst,
      LegalManJump b p src dst -> LegalMove b p src dst
  | Move_KingStep : forall b p src dst,
      LegalKingMove b p src dst -> LegalMove b p src dst
  | Move_KingJump : forall b p src dst,
      LegalKingJump b p src dst -> LegalMove b p src dst.



(* New computable legal move check functions. useful in debugging logic, lets us check if a specific move we do is legal, so we can check whats wrong in the broader context *)
Definition check_LegalManMove (b : Board) (p : Player) (src dst : Coord) : bool :=
  match (b src, b dst) with
  | (Some pc, None) =>
    match pc with
    | {| owner := pl; ptype := Man |} =>
      player_eqb pl p
      && ((match p with
          | White => row_nat dst =? row_nat src - 1
          | Black => row_nat dst =? row_nat src + 1
          end)
          && ((col_nat dst =? col_nat src + 1) || (col_nat dst =? col_nat src - 1)))
      && (row_nat dst <? 8) && (col_nat dst <? 8)
      && (Nat.even (row_nat dst + col_nat dst))
    | _ => false
    end
  | _ => false
  end.

(*same thing as above but for jumps*)
Definition check_LegalManJump (b : Board) (p : Player) (src dst : Coord) : bool :=
  match (b src, b dst, mid_coord src dst) with
  | (Some pc, None, Some mid) =>
    match pc with
    | {| owner := pl; ptype := Man |} =>
      player_eqb pl p
      && ((match p with
            | White => row_nat dst =? row_nat src - 2
            | Black => row_nat dst =? row_nat src + 2
          end)
          && ((col_nat dst =? col_nat src + 2) || (col_nat dst =? col_nat src - 2)))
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

(*same thing as above but for King moves*)
Definition check_LegalKingMove (b : Board) (p : Player) (src dst : Coord) : bool :=
  match (b src, b dst) with
  | (Some pc, None) =>
    match pc with
    | {| owner := pl; ptype := King |} =>
      player_eqb pl p
      && ((row_nat dst =? row_nat src + 1) || (row_nat dst =? row_nat src - 1))
      && ((col_nat dst =? col_nat src + 1) || (col_nat dst =? col_nat src - 1))
      && (row_nat dst <? 8) && (col_nat dst <? 8)
      && (Nat.even (row_nat dst + col_nat dst))
    | _ => false
    end
  | _ => false
  end.

(*same thing as above but for King jumps*)
Definition check_LegalKingJump (b : Board) (p : Player) (src dst : Coord) : bool :=
  match (b src, b dst, mid_coord src dst) with
  | (Some pc, None, Some mid) =>
    match pc with
    | {| owner := pl; ptype := King |} =>
      player_eqb pl p
      && ((row_nat dst =? row_nat src + 2) || (row_nat dst =? row_nat src - 2))
      && ((col_nat dst =? col_nat src + 2) || (col_nat dst =? col_nat src - 2))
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

(*this is important for debugging as well. computes whether a move is legal*)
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
          existsb (fun dst =>
            match LegalMove b p src dst with
            | _ => true
            end) all_coords
        else false
    | None => false
    end) all_coords.

(* Advance game step: returns a new game state if the move is valid, illegal move if it is not, and win or draw if it ends the game *)
Definition game_step (g : GameState) (src dst : Coord) : GameState :=
  match g with
  | InProgress b p =>
    if check_LegalMove b p src dst then
      let b' := apply_move b src dst in
      let opponent := flip_player p in
      if negb (has_piece b' opponent) then Won p
      else if negb (has_legal_moves b' opponent) then Draw
      else InProgress b' opponent
    else IllegalMove
  | _ => g
  end.


(*checks if the sequence of jumps is a legal multijump. *)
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


(*checks if a list of moves in a jump sequence are all valid moves. allows us to make a multijump in ONE MOVE. this is why we did the inductive move split *)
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


(* Same as above but for kings *)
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

(* Same as above but for kings *)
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

(* Apply a sequence of moves and validate each step *)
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
                          let last_state := last states g in
                          g :: validate_move_sequence last_state rest
                        else g :: [IllegalMove]
                    | King =>
                        if check_LegalKingMultiJump 20 b p start jumps then
                          let states := validate_king_jump_sequence g start jumps in
                          let last_state := last states g in
                          g :: validate_move_sequence last_state rest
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

(*At this point in the process, we wanted to have a way to see what Coq was seeing, but that meant translating from Coqs abstract numerical understanding of checkers to a board that we can easily understand. we decided to make 'Traces' of the moves so we could visualize games easier *)

(* Helper to render a piece as string. Turns the white pieces in 'w' and black pieces into 'b' and uppercase if it is a king. *)
Definition show_piece (p : Piece) : string :=
  match p.(owner), p.(ptype) with
  | White, Man => "w"
  | White, King => "W"
  | Black, Man => "b"
  | Black, King => "B"
  end.

(* Render a cell. at each coord, places a . if it is empty and the letter from above if there is a piece  *)
Definition show_cell (b : Board) (r c : nat) : string :=
  match mkCoord_checked r c with
  | Some coord =>
      match b coord with
      | Some p => show_piece p
      | None => "."
      end
  | None => "?"  
  end.

(* Render a full board as a list of strings per row_nat. uses show_cell to place the correct piece or . *)
Definition show_board (b : Board) : list string :=
  map (fun r =>
    String.concat " " (map (show_cell b (7 - r) ) (seq 0 8))
  ) (seq 0 8).

(*this is super weird. the Ascii thing is just binary representations of the character i want *)
Definition W := String (Ascii false true true false true true true false) EmptyString.
Definition B := String (Ascii false false true false false true true false) EmptyString.
Definition D := String (Ascii false false true false false true true false) EmptyString.
Definition ILLEGAL : string := "ILLEGAL MOVE"%string.


(*shows the gamestate. if white wins, print W, if black wins, print B. if there is an illegal move, rpint 'ILLEGAL MOVE'. if there is a draw print D. *)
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

(*takes a gamestate and list of moves and spits out a list of board displays in order of the moves*)
Definition trace_game_boards (g : GameState) (moves : list Move) : list (list string) :=
  map show_gamestate (validate_move_sequence g moves).
(* ===========================
      end Render Stuff end
===============================  *)





(* ===========================
      Trace stuff (translates renders into a way we can read nicely)
===============================  *)

(*makes it easier to read the Trace by making it one string and separating the boards by blank lines *)
Definition flatten_traces (traces : list (list string)) : list string :=
  flat_map (fun board => app board (String (Ascii true false false false false false false false) EmptyString :: nil)) traces.

(*defines a newline*)
Definition newline : string :=
  String (Ascii.ascii_of_nat 10) EmptyString.

(*adds the newlines into the flattened trace*)
Definition show_trace (traces : list (list string)) : string :=
  newline ++ String.concat newline (flatten_traces traces).

(* ===========================
     end  Trace stuff end
===============================  *)




(* ===========================
      Helpful Boards to use when Testing
===============================  *)
(* Quad board: each player has four pieces on their respective home rows, on dark squares *)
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

Compute show_trace [show_board starting_board].

Compute show_trace (trace_game_boards initial_state moves3j).

(* multijump attempt *)
Compute show_trace [show_board quad].

(*i dont like the notation stuff but want to show i know how to do it so i am making it local lol*)
Section LocalNotations.

(*Some notation quirks to make defining new coords much easier*)
Notation "'(' r ',' c ')'" := (mkCoord r c ltac:(lia) ltac:(lia)) (at level 0).
Notation "src -->> dst" := (SingleMove src dst) (at level 50).
Notation "src ==>> [ dst1 ; dst2 ]" := (MultiJump src [dst1; dst2]) (at level 50).

(* i only use the notation stuff here to prove i know what it is and how it works, i prefer the long way for better visuals *)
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

(*end this so the (a,b) doesnt ruin everything later*)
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


(* Theorem: If Player 2 always copies Player 1’s moves (with roles reversed), then either the game reaches a draw or does not terminate. *)


(*after this is all my bs attempts to prove copy cat *)


(* HELPER LEMMAS *)

(*this 7 - (7 - r) = r appears all the time so i made a helper lemma to get rid of it*)
Lemma nat_sub_sub :
  forall r, r <= 7 -> 7 - (7 - r) = r.
Proof.
  intros. lia.
Qed.

(*since the bounded nats are nats WITH a proof that its lt8, this lets us prove that two of the same nats with two different proofs are still the same*)
Lemma eq_bounded_nat8 :
  forall (n : nat) (p1 p2 : n < 8),
    exist (fun n => n < 8) n p1 = exist _ n p2.
Proof.
  intros. apply f_equal. apply proof_irrelevance.
Qed.

(*if coords have the same r and c they are the same coord. trivial but helpful*)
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

(*Board flip stuff*)
Lemma lt_7_sub (n : nat) (H : n < 8) : 7 - n < 8.
Proof. lia. Qed.

(*the 'mirror coord' is just 7 - old row and 7 - old col *)
Definition mirror_coord (c : Coord) : Coord :=
  let r := row_nat c in
  let co := col_nat c in
  mkCoord (7 - r) (7 - co) (lt_7_sub r (proj2_sig (row c))) (lt_7_sub co (proj2_sig (col c))).

(* a mirrored move is just mirrored coords of everything in the move*)
Definition mirror_move (m : Coord * Coord) : Coord * Coord :=
  (mirror_coord (fst m), mirror_coord (snd m)).


(*flip the owner and keeps the piece type*)
Definition mirror_piece (p : Piece) : Piece :=
  {|
    owner := flip_player (owner p);
    ptype := ptype p
  |}.

(*an empty sequence is a copycat, one move is a copycat if it is, and inductive step *)
Inductive copycat_sequence : list (Coord * Coord) -> Prop :=
  | copycat_nil : copycat_sequence []
  | copycat_one : forall m, copycat_sequence [m]
  | copycat_step : forall m1 m2 rest,
      m2 = mirror_move m1 ->
      copycat_sequence rest ->
      copycat_sequence (m1 :: m2 :: rest).


(* Mirror an entire Board: just flip every piece from one player to the other *)
Definition mirror_board (b : Board) : Board :=
  fun c =>
    match b (mirror_coord c) with
    | Some p => Some (mirror_piece p)
    | None => None
    end.

(*mirroring a coord twice is just the coord*)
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


(* Theorem: If Player 2 always copies Player 1’s moves (with roles reversed), then either the game reaches a draw or does not terminate. *)
Theorem copycat_cannot_lose :
  forall moves,
    copycat_sequence moves ->
    forall s, In s (validate_move_sequence quad_state (convert_to_moves moves)) ->
      match s with
      | Won White => False
      | _ => True
      end.
Proof.
