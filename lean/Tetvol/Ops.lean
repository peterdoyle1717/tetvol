import Tetvol.Contract

/-!
# Oriented triangles and tetrahedra; commutation lemmas for cone, link, neighbourhood
-/

namespace Tetvol
open Taut

variable {V : Type*} [LinearOrder V]

/-- the oriented triangle (a,b,c) = cone a (cone b {c}); alternating in its arguments, 0 unless distinct -/
noncomputable def ori (a b c : V) : Chain V := cone a (cone b (Finsupp.single {c} 1))

/-- the oriented tetrahedron (a,b,c,d) -/
noncomputable def tet (a b c d : V) : Chain V := cone a (ori b c d)

lemma bdryGen_apply (s u : Finset V) :
    bdryGen s u = ∑ z ∈ s, if s.erase z = u then sgn z s else 0 := by
  rw [bdryGen, Finset.sum_apply']
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finsupp.smul_apply, Finsupp.single_apply]
  split <;> simp

lemma exists_of_bdryGen_apply_ne_zero {s u : Finset V} (h : bdryGen s u ≠ 0) :
    ∃ z ∈ s, z ∉ u ∧ s = insert z u := by
  rw [bdryGen_apply] at h
  obtain ⟨z, hz, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have he : s.erase z = u := by by_contra hc; exact hne (if_neg hc)
  exact ⟨z, hz, he ▸ Finset.notMem_erase z s, by rw [← he, Finset.insert_erase hz]⟩

lemma nbhd_cone_of_ne {a b : V} (hab : a ≠ b) (Y : Chain V) :
    nbhd b (cone a Y) = cone a (nbhd b Y) := by
  ext u
  simp only [nbhd_apply, cone_apply, Finset.mem_erase]
  by_cases hb : b ∈ u <;> by_cases ha : a ∈ u <;> simp [hb, ha, Ne.symm hab]

lemma lk_nbhd_self (a : V) (Y : Chain V) : lk a (nbhd a Y) = lk a Y := by
  induction Y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [nbhd_add, map_add, map_add, hf, hg]
  | single s c =>
    by_cases ha : a ∈ s
    · rw [nbhd_single_of_mem ha]
    · rw [nbhd_single_of_notMem ha, map_zero, lk_single, lkGen, if_neg ha, smul_zero]

/-- Pointwise formula for the link. -/
lemma lk_apply (a : V) (Y : Chain V) (u : Finset V) :
    lk a Y u = if a ∈ u then 0 else sgn a u * Y (insert a u) := by
  induction Y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, Finsupp.add_apply, hf, hg, Finsupp.add_apply]
    split <;> ring
  | single s c =>
    rw [lk_single, Finsupp.smul_apply, lkGen, Finsupp.single_apply, smul_eq_mul]
    by_cases hau : a ∈ u
    · rw [if_pos hau]
      split
      · rw [Finsupp.smul_apply, Finsupp.single_apply, if_neg, smul_zero, mul_zero]
        rintro rfl; exact Finset.notMem_erase a s hau
      · rw [Finsupp.coe_zero, Pi.zero_apply, mul_zero]
    · rw [if_neg hau]
      by_cases has : a ∈ s
      · rw [if_pos has, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
        by_cases he : s = insert a u
        · subst he
          rw [Finset.erase_insert hau, if_pos rfl, if_pos rfl, sgn_self_insert a u hau]; ring
        · have he' : ¬ s.erase a = u := fun h => he (by rw [← h, Finset.insert_erase has])
          simp [he, he']
      · rw [if_neg has, Finsupp.coe_zero, Pi.zero_apply, if_neg]
        · ring
        · rintro rfl; exact has (Finset.mem_insert_self a u)

lemma lk_nbhd_of_ne {a b : V} (hab : a ≠ b) (Y : Chain V) :
    lk a (nbhd b Y) = nbhd b (lk a Y) := by
  ext u
  simp only [nbhd_apply, lk_apply, Finset.mem_insert]
  by_cases hb : b ∈ u <;> by_cases ha : a ∈ u <;> simp [hb, ha, Ne.symm hab]

lemma cone_cone_self (a : V) (Y : Chain V) : cone a (cone a Y) = 0 := by
  ext u; rw [cone_apply]; split
  · rw [cone_apply, if_neg (Finset.notMem_erase a u), mul_zero]; rfl
  · rfl

/-- cones anticommute -/
lemma cone_cone (a b : V) (Y : Chain V) : cone a (cone b Y) = - cone b (cone a Y) := by
  by_cases hab : a = b
  · subst hab
    rw [cone_cone_self, neg_zero]
  ext u
  rw [Finsupp.neg_apply, cone_apply a (cone b Y) u, cone_apply b (cone a Y) u]
  by_cases ha : a ∈ u <;> by_cases hb : b ∈ u
  · rw [if_pos ha, if_pos hb, cone_apply b Y, cone_apply a Y,
      if_pos (Finset.mem_erase_of_ne_of_mem (Ne.symm hab) hb),
      if_pos (Finset.mem_erase_of_ne_of_mem hab ha),
      sgn_erase_self, sgn_erase_self, sgn_erase_self, sgn_erase_self, Finset.erase_right_comm]
    have := sgn_erase_cancel ha hb hab
    linear_combination (Y ((u.erase b).erase a)) * this
  · rw [if_pos ha, if_neg hb, cone_apply b Y, if_neg (fun h => hb (Finset.mem_of_mem_erase h))]; simp
  · rw [if_neg ha, if_pos hb, cone_apply a Y, if_neg (fun h => ha (Finset.mem_of_mem_erase h))]; simp
  · rw [if_neg ha, if_neg hb, neg_zero]

/-- `lk a` inverts `cone a` on chains free of `a` -/
lemma lk_cone_of_free {a : V} {Y : Chain V} (hY : nbhd a Y = 0) : lk a (cone a Y) = Y := by
  have h1 : cone a (lk a (cone a Y) - Y) = 0 := by
    rw [map_sub, cone_lk, nbhd_cone, sub_self]
  have h2 := eq_nbhd_of_cone_eq_zero h1
  have h3 : nbhd a (lk a (cone a Y) - Y) = 0 := by
    rw [nbhd, Finsupp.filter_sub, ← nbhd, ← nbhd, nbhd_lk, hY, sub_zero]
  rw [h3] at h2
  exact sub_eq_zero.mp h2

lemma nbhd_single_singleton_of_ne {a p : V} (h : a ≠ p) : nbhd a (Finsupp.single {p} (1 : ℤ)) = 0 :=
  nbhd_single_of_notMem (by simpa using h) 1

lemma nbhd_cone_free {a b : V} (hab : a ≠ b) {Y : Chain V} (hY : nbhd a Y = 0) : nbhd a (cone b Y) = 0 := by
  rw [nbhd_cone_of_ne (Ne.symm hab), hY, map_zero]

end Tetvol
