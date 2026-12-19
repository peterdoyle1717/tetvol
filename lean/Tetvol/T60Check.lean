import Tetvol.T60Leaf
import TetvolCore.Caps

/-!
# The certificate check of the (6,0) plays (spec notes/lean-spec-T60.md §3, §9)

A certificate for a terminal cap `X = caps60[i]` is a ring bound `k`, the list `IL` of its inner vertices (`B`'s and
lattice points at most `M = 6k` up) and a symbolic play tree on the patch `SX ++ latUpTo H`, `H = 6(k + 1)`, the
disc of `X` with `k + 1` rows. `certOK` runs `chk` (Tetvol/PlayList.lean) from weight 0 and counter 0, so the weight
at a node is minus the number of vertices lost on its path. At a leaf `leafOK` checks: the counter is at least 0 and
a vertex was lost; the result cap `caps60[j]` is terminal; the area identity `capA6I X' = capA6I X + 6 (ΔT + w)`,
which is `Vof j _ (T − ΔT) = Vof i _ T + w`; `6 ∣ ΔT ≤ M`; the table's facts (keys distinct, `B` or lattice points
at most `ΔT` up, values distinct cap vertices of `X'`); that `ψ` carries the leaf's faces onto `X'`'s patch
`SX' ++ latUpTo (H − ΔT)` up to rotation; and that the leaf's faces each meet `IL`, have pairwise different vertex
sets, and have every `B`, and every lattice point at most `ΔT` up, among the keys.
-/

namespace Tetvol.T60
open Tetvol TetvolCore

/-- the five terminal caps of type (6,0) (caps.txt 6, 11, 16, 22, 35) -/
def terms : List ℕ := [6, 11, 16, 22, 35]

/-- a leaf: the result cap, the length lost, the position shift, the table of `ψ` -/
structure LeafD where
  j : ℕ
  dT : ℕ
  ds : ℕ
  tab : List (SV × ℕ)
deriving Repr

/-- a certificate for one cap -/
structure Cert where
  i : ℕ
  k : ℕ
  IL : List SV
  tree : STree SV LeafD

/-- a vertex of the patch: a vertex of the cap, or a reduced lattice point of level in `(0, H]` -/
def domB (n0 : ℕ) (H : ℤ) : SV → Bool
  | .B i => decide (i < n0)
  | .U _ => false
  | .L x y => decide (0 ≤ x + y ∧ x + y < 6) && decide (0 < level 6 0 (x, y) ∧ level 6 0 (x, y) ≤ H)

/-- a vertex the table must cover is a key -/
def covB (tab : List (SV × ℕ)) (dT : ℤ) : SV → Bool
  | .B i => (tab.map (·.1)).contains (.B i)
  | .U _ => true
  | .L x y => decide (dT < level 6 0 (x, y)) || (tab.map (·.1)).contains (.L x y)

/-- a key: a `B`, or a lattice point at most `ΔT` up -/
def keyB (dT : ℤ) : SV → Bool
  | .B _ => true
  | .U _ => false
  | .L x y => decide (level 6 0 (x, y) ≤ dT)

/-- the check at a leaf of the play of cap `X` with ring bound `k` and inner vertices `IL` -/
def leafOK (X : Cap 6 0) (k : ℕ) (IL : List SV) (d : LeafD) (P : List STri) (w n : ℤ) : Bool :=
  decide (0 ≤ n) && decide (w < 0) && terms.contains d.j && decide (d.dT % 6 = 0) && decide (d.dT ≤ 6 * k) &&
  decide (d.ds < 6) &&
  (match caps60[d.j]? with
   | none => false
   | some X' =>
     match capS X' with
     | none => false
     | some SX' =>
       decide (capA6I X' = capA6I X + 6 * ((d.dT : ℤ) + w)) &&
       decide ((d.tab.map (·.1)).Nodup) && decide ((d.tab.map (·.2)).Nodup) &&
       d.tab.all (fun e => decide (e.2 < X'.deg.length) && keyB d.dT e.1) &&
       cycSetEq (P.map (map3' (psi 6 0 d.tab (delta 6 0 d.dT d.ds))))
         (SX' ++ latUpTo 6 0 (6 * (k : ℤ) + ((6 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) - d.dT))) &&
  P.all (fun u => IL.any (STri.has u)) &&
  decide (P.Pairwise fun u v => sameSet u v = false) &&
  P.all (fun u => covB d.tab d.dT u.1 && covB d.tab d.dT u.2.1 && covB d.tab d.dT u.2.2)

/-- an inner vertex: a vertex of the cap, or a reduced lattice point of level in `(0, M]` -/
def innerB (n0 : ℕ) (M : ℤ) : SV → Bool
  | .B i => decide (i < n0)
  | .U _ => false
  | .L x y => decide (0 ≤ x + y ∧ x + y < 6) && decide (0 < level 6 0 (x, y) ∧ level 6 0 (x, y) ≤ M)

/-- **The certificate check.** -/
def certOK (c : Cert) : Bool :=
  terms.contains c.i &&
  match caps60[c.i]? with
  | none => false
  | some X =>
    match capS X with
    | none => false
    | some SX =>
      let H : ℤ := 6 * (c.k : ℤ) + ((6 : ℕ) : ℤ) + ((0 : ℕ) : ℤ)
      let P0 := SX ++ latUpTo 6 0 H
      c.IL.all (innerB X.deg.length (6 * c.k)) &&
      P0.all (fun u => c.IL.any (STri.has u)) &&
      decide (P0.Pairwise fun u v => sameSet u v = false) &&
      P0.all (fun u => domB X.deg.length H u.1 && domB X.deg.length H u.2.1 && domB X.deg.length H u.2.2) &&
      chk (fun x => c.IL.contains x) (domB X.deg.length H) cycN (leafOK X c.k c.IL) c.tree P0 0 0

end Tetvol.T60
