import TetvolCore.Direct

/-! # A compiled copy of Chambers' net check (spec notes/lean-spec-L7-coverage.md §6)

Verbatim copies, in core Lean, of `Chambers.dirEdges`, `linkOf`, `linkSupport`, `reachPass`, `reachWithin`,
`linkCheck`, `connectedCheck`, `netCheck` (deps/chambers-b69c414/Chambers/Net.lean), so that `native_decide` runs them
compiled; `Tetvol/Cover/NetCheck.lean` proves each equal to Chambers' own. `netCheckE n F`: the labels are below
`n`, Chambers' check passes on the faces over `Fin n` with root 0, and every vertex has at most 6 link pairs
(`SixNet`). -/

namespace TetvolCore.NC
open Tetvol

variable {n : Nat}

abbrev TriC (n : Nat) := Fin n × Fin n × Fin n

def triDirEdges : TriC n → List (Fin n × Fin n)
  | (a, b, c) => [(a, b), (b, c), (c, a)]

def linkAt (v : Fin n) : TriC n → Option (Fin n × Fin n)
  | (a, b, c) =>
    if a = v then some (b, c) else if b = v then some (c, a) else if c = v then some (a, b) else none

def dirEdges (faces : List (TriC n)) : List (Fin n × Fin n) := faces.flatMap triDirEdges

def linkOf (faces : List (TriC n)) (v : Fin n) : List (Fin n × Fin n) := faces.filterMap (linkAt v)

def linkSupport (faces : List (TriC n)) (v : Fin n) : List (Fin n) := (linkOf faces v).map Prod.fst

def reachPass {α : Type} [DecidableEq α] (ps : List (α × α)) (R : List α) : List α :=
  ps.foldl (fun R p => if p.1 ∈ R ∧ p.2 ∉ R then p.2 :: R else R) R

def reachWithin {α : Type} [DecidableEq α] (ps : List (α × α)) (x : α) : Nat → List α
  | 0 => [x]
  | k + 1 => reachPass ps (reachWithin ps x k)

def linkCheck (faces : List (TriC n)) : Bool :=
  (List.finRange n).all fun v =>
    decide (3 ≤ (linkOf faces v).length) &&
      (linkSupport faces v).all fun x =>
        (linkSupport faces v).all fun y => decide (y ∈ reachWithin (linkOf faces v) x n)

def connectedCheck (faces : List (TriC n)) (r : Fin n) : Bool :=
  (List.finRange n).all fun v => decide (v ∈ reachWithin (dirEdges faces) r n)

def netCheck (faces : List (TriC n)) (r : Fin n) : Bool :=
  decide (∀ f ∈ faces, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) &&
    decide (dirEdges faces).Nodup &&
    decide (∀ e ∈ dirEdges faces, (e.2, e.1) ∈ dirEdges faces) &&
    linkCheck faces &&
    connectedCheck faces r &&
    decide ((n : Int) - (((dirEdges faces).length / 2 : Nat) : Int) + (faces.length : Int) = 2)

/-- every vertex has at most six link pairs (Chambers' `SixNet`) -/
def sixCheck (faces : List (TriC n)) : Bool := (List.finRange n).all fun v => decide ((linkOf faces v).length ≤ 6)

/-- the entry is a Chambers 6-net on `Fin n` -/
def netCheckE (n : Nat) (F : List (Nat × Nat × Nat)) : Bool :=
  if h : 0 < n then allLt n F && netCheck (finL n F) ⟨0, h⟩ && sixCheck (finL n F) else false

end TetvolCore.NC
