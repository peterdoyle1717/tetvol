import Taut.Chains

/-!
# Identities among taut's chain operators used by the tetvol formalization

* `lk_bdry` : `lk x (∂ M) = - ∂ (lk x M)` (the link anticommutes with the boundary).
-/

namespace Tetvol
open Taut

variable {V : Type*} [LinearOrder V]

lemma lk_bdryGen (x : V) (s : Finset V) :
    lk x (bdryGen s) = - bdry (lkGen x s) := by
  by_cases hxs : x ∈ s
  · rw [lkGen, if_pos hxs, map_smul, bdry_single, one_smul, bdryGen, bdryGen, map_sum,
      ← Finset.add_sum_erase _ _ hxs]
    have h0 : lk x (sgn x s • Finsupp.single (s.erase x) (1 : ℤ)) = 0 := by
      rw [map_smul, lk_single, one_smul, lkGen, if_neg (Finset.notMem_erase x s), smul_zero]
    rw [h0, zero_add, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hzx : z ≠ x := Finset.ne_of_mem_erase hz
    have hzs : z ∈ s := Finset.mem_of_mem_erase hz
    have hx' : x ∈ s.erase z := Finset.mem_erase_of_ne_of_mem (Ne.symm hzx) hxs
    rw [map_smul, lk_single, one_smul, lkGen, if_pos hx', smul_smul, smul_smul,
      Finset.erase_right_comm, ← neg_smul]
    congr 1
    have := sgn_erase_cancel hxs hzs (Ne.symm hzx)
    linarith
  · rw [lkGen, if_neg hxs, map_zero, neg_zero, bdryGen, map_sum]
    refine Finset.sum_eq_zero fun z hz => ?_
    rw [map_smul, lk_single, one_smul, lkGen,
      if_neg (fun h => hxs (Finset.mem_of_mem_erase h)), smul_zero]

theorem lk_bdry (x : V) (M : Chain V) : lk x (bdry M) = - bdry (lk x M) := by
  induction M using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add, neg_add]
  | single s c => rw [bdry_single, map_smul, lk_bdryGen, lk_single, map_smul, smul_neg]

end Tetvol
