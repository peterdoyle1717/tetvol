import TetvolCore.Glue
import TetvolCore.LeafSearch

/-! The direct states of the capped-tube recursion (spec notes/lean-spec-L3-M5-direct.md): executable part. -/

namespace Tetvol
open TetvolCore

/-- the faces of a list over ℕ with all three labels below `n`, as faces over `Fin n` -/
def finL (n : Nat) (F : List (Nat × Nat × Nat)) : List (Tri n) :=
  F.filterMap fun t =>
    if h : t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n then some (⟨t.1, h.1⟩, ⟨t.2.1, h.2.1⟩, ⟨t.2.2, h.2.2⟩) else none

/-- every label is below `n` -/
def allLt (n : Nat) (F : List (Nat × Nat × Nat)) : Bool := F.all fun t => t.1 < n && t.2.1 < n && t.2.2 < n

/-- a direct state: caps `i`, `j`, length `T`, position `s`, and the claimed vertex count `V` and tetvol `t` -/
structure DState where
  i : Nat
  j : Nat
  T : Nat
  s : Nat
  V : Nat
  t : Nat

/-- the gluing of a state (`none` if an index is out of range) -/
def glueAt {a b : Nat} (caps : List (Cap a b)) (e : DState) : Option (Nat × List (Nat × Nat × Nat)) :=
  match caps[e.i]?, caps[e.j]? with
  | some X, some Y => glueTSN X Y e.T e.s
  | _, _ => none

/-- the face list of the gluing (`[]` if there is none) -/
def dfaces {a b : Nat} (caps : List (Cap a b)) (e : DState) : List (Nat × Nat × Nat) :=
  ((glueAt caps e).map Prod.snd).getD []

/-- the executable check: the position and length are admissible (`s < d`, `d ∣ T`), the gluing exists with `e.V`
vertices, its labels are below `e.V`, its face list over `Fin e.V` has no repeats, and `tvM` on it returns `e.t`
(leaves certified through the references `refs`) -/
def dOK {a b : Nat} (caps : List (Cap a b)) (refs : List RefData) (e : DState) : Bool :=
  decide (e.s < Nat.gcd a b) && e.T % Nat.gcd a b == 0 && (glueAt caps e).map Prod.fst == some e.V &&
    allLt e.V (dfaces caps e) && decide (finL e.V (dfaces caps e)).Nodup &&
    (tvM (cands refs) e.V (finL e.V (dfaces caps e)) ∅).1 == some e.t

end Tetvol
