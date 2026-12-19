import Tetvol.Basic
import Taut.Theorem4

/-!
# Facts about nets: degree = number of neighbours; reversal; contraction sanity
-/

namespace Tetvol
open Taut

variable {V : Type*} [LinearOrder V]
set_option linter.unusedSectionVars false

/-- On a 6-net, the degree of a vertex (number of triangles at it) is the number of its neighbours. -/
theorem IsNet.deg_eq_card_link {N : Net V} (hN : IsNet N) {v : V} (hv : v ∈ N.verts) :
    N.deg v = (linkVerts N.σ v).card :=
  incident_faces_card_eq_linkVerts_card hN.sphere hv

/-- the net with every triangle reversed -/
def Net.rev (N : Net V) : Net V := ⟨N.faces.image fun f => (f.1, f.2.2, f.2.1)⟩

theorem Net.chain_rev (N : Net V) : N.rev.chain = - N.chain := by
  rw [Net.rev, Net.chain, Net.chain, Finset.sum_image, ← Finset.sum_neg_distrib]
  · exact Finset.sum_congr rfl fun f _ => ori_swap23 _ _ _
  · intro f _ g _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1)

/-- reversing every triangle does not change the tetrahedral volume -/
theorem tetvol_rev (N : Net V) : tetvol N.rev = tetvol N := by
  rw [tetvol, tetvol, Net.chain_rev, Zvol_neg]

/-- `contract a a` is the identity -/
theorem contract_self (a : V) (M : Chain V) : contract a a M = M := by
  rw [contract, cone_lk, sub_add_cancel]

end Tetvol
