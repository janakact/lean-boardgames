/-
  Checkers rules on an N×N board (N even): N = 8 is English draughts; N = 4, 6 are small
  variants with identical rules. Executable and kernel-reducible.

  Board: the N²/2 dark squares, indexed 0 .. N²/2 - 1, with w = N/2 squares per rank.
  Rank r = s / w. Column c = 2*(s % w) + (1 if r is even else 0), so every square has (r + c) odd.
  Black starts on the first (N-2)/2 ranks, moves first and moves "up" (rank increasing).
  White starts on the last (N-2)/2 ranks and moves "down".

  Rules modelled:
  * men move one square diagonally forward; kings move one square in any diagonal direction;
  * capturing is mandatory; a capture continues as a multi-jump as long as possible
    (the full sequence is one move); the same piece cannot be jumped twice;
    captured pieces are removed only at the end of the move;
  * a man reaching the far rank is crowned, and if this happens during a jump the move ends;
  * a side with no legal move (including having no pieces) loses.

  Positions are bitboards stored as `Nat`, because the Lean kernel evaluates `Nat` bitwise
  arithmetic with GMP. That keeps `decide` usable on small searches.
-/
namespace Checkers

inductive Color | black | white
  deriving DecidableEq, Repr, Inhabited

def Color.opp : Color → Color
  | .black => .white
  | .white => .black

structure Pos where
  black : Nat   -- bitmask of black pieces
  white : Nat   -- bitmask of white pieces
  kings : Nat   -- bitmask of kings (either colour)
  turn  : Color
  deriving DecidableEq, Repr

structure Move where
  src  : Nat
  dst  : Nat
  caps : Nat    -- bitmask of captured squares
  deriving DecidableEq, Repr, BEq

/-! ### Bit helpers -/
def bit (s : Nat) : Nat := 1 <<< s
def has (m s : Nat) : Bool := (m >>> s) % 2 == 1
def clr (m s : Nat) : Nat := if has m s then m - bit s else m
def clearMask (m mask : Nat) : Nat := m - (m &&& mask)

section
variable (N : Nat)

/-! ### Geometry -/
def width : Nat := N / 2
def numSquares : Nat := N * N / 2
def rank (s : Nat) : Nat := s / width N
def col (s : Nat) : Nat := 2 * (s % width N) + (if rank N s % 2 == 0 then 1 else 0)

/-- Diagonal neighbour of `s`: `up` means rank + 1, `right` means column + 1. -/
def nbr (s : Nat) (up right : Bool) : Option Nat :=
  let r := rank N s
  let c := col N s
  if (up && r == N - 1) || (!up && r == 0) || (right && c == N - 1) || (!right && c == 0) then
    none
  else
    let r' := if up then r + 1 else r - 1
    let c' := if right then c + 1 else c - 1
    some (r' * width N + c' / 2)

def promoRank : Color → Nat
  | .black => N - 1
  | .white => 0

end

def allDirs : List (Bool × Bool) := [(true, false), (true, true), (false, false), (false, true)]

def forwardUp : Color → Bool
  | .black => true
  | .white => false

/-! ### Position accessors -/
def Pos.own (p : Pos) : Nat := match p.turn with | .black => p.black | .white => p.white
def Pos.foe (p : Pos) : Nat := match p.turn with | .black => p.white | .white => p.black
def Pos.occ (p : Pos) : Nat := p.black ||| p.white

def Pos.dirs (p : Pos) (isKing : Bool) : List (Bool × Bool) :=
  if isKing then allDirs else [(forwardUp p.turn, false), (forwardUp p.turn, true)]

section
variable (N : Nat)

/-! ### Move generation -/

/-- All maximal jump sequences for the piece that started on `src` and is now on `cur`,
    having captured `caps` so far. `occ` = occupancy with `src` vacated; captured pieces
    stay in `occ` until the move ends. `fuel` bounds the recursion; one capture uses one unit
    of fuel and there are at most N²/2 squares. -/
def jumpsFrom (p : Pos) (isKing : Bool) (src : Nat) (occ : Nat) :
    Nat → Nat → Nat → List Move
  | 0, _, _ => []
  | fuel + 1, cur, caps =>
    (p.dirs isKing).foldr (fun (d : Bool × Bool) acc =>
      match nbr N cur d.1 d.2 with
      | none => acc
      | some mid =>
        if has p.foe mid && !has caps mid then
          match nbr N mid d.1 d.2 with
          | none => acc
          | some land =>
            if has occ land then acc
            else
              let caps' := caps ||| bit mid
              if !isKing && rank N land == promoRank N p.turn then
                ⟨src, land, caps'⟩ :: acc
              else
                match jumpsFrom p isKing src occ fuel land caps' with
                | [] => ⟨src, land, caps'⟩ :: acc
                | more => more ++ acc
        else acc) []

def stepsFrom (p : Pos) (isKing : Bool) (src : Nat) : List Move :=
  (p.dirs isKing).filterMap fun d =>
    match nbr N src d.1 d.2 with
    | some t => if has p.occ t then none else some ⟨src, t, 0⟩
    | none => none

def dedup (l : List Move) : List Move :=
  l.foldl (fun acc m => if acc.contains m then acc else acc ++ [m]) []

def squares : List Nat := List.range (numSquares N)

def legalMoves (p : Pos) : List Move :=
  let mine := (squares N).filter (has p.own ·)
  let js := dedup <| mine.flatMap fun s =>
    jumpsFrom N p (has p.kings s) s (p.occ - bit s) (numSquares N) s 0
  if js.isEmpty then mine.flatMap fun s => stepsFrom N p (has p.kings s) s else js

def play (p : Pos) (mv : Move) : Pos :=
  let wasKing := has p.kings mv.src
  let promote := !wasKing && rank N mv.dst == promoRank N p.turn
  let own' := clr p.own mv.src ||| bit mv.dst
  let foe' := clearMask p.foe mv.caps
  let kings' := clearMask (clr p.kings mv.src) mv.caps |||
    (if wasKing || promote then bit mv.dst else 0)
  match p.turn with
  | .black => { black := own', white := foe', kings := kings', turn := .white }
  | .white => { black := foe', white := own', kings := kings', turn := .black }

def successors (p : Pos) : List Pos := (legalMoves N p).map (play N p)

/-- Starting position: (N-2)/2 full ranks of men each, Black to move. -/
def initial : Pos :=
  let k := (N - 2) / 2 * width N        -- men per side
  { black := (1 <<< k) - 1,
    white := ((1 <<< k) - 1) <<< (numSquares N - k),
    kings := 0, turn := .black }

/-- Number of leaf nodes of the move tree at the given depth. -/
def perft : Nat → Pos → Nat
  | 0, _ => 1
  | n + 1, p => (successors N p).foldl (fun acc q => acc + perft n q) 0

end

end Checkers
