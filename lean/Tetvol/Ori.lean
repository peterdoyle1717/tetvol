import Tetvol.Ops
import Taut.Zvol

/-!
# Algebra of oriented edges, triangles and tetrahedra
-/

namespace Tetvol
open Taut

variable {V : Type*} [LinearOrder V]
set_option linter.unusedSectionVars false

/-- the oriented edge (u,v) = cone u {v} -/
noncomputable def edg (u v : V) : Chain V := cone u (Finsupp.single {v} 1)

/-- every simplex in the support of `X` satisfies `P` -/
def SuppP (P : Finset V → Prop) (X : Chain V) : Prop := ∀ s ∈ X.support, P s

/-- a chain is pure of dimension k-1: every simplex in its support has k vertices -/
abbrev Pure (k : ℕ) (X : Chain V) : Prop := SuppP (fun s => s.card = k) X

lemma single_singleton_eq_cone (v : V) :
    (Finsupp.single {v} (1 : ℤ) : Chain V) = cone v (Finsupp.single ∅ 1) := by
  rw [cone_single, one_smul, coneGen, if_neg (Finset.notMem_empty v)]
  simp [sgn, cnt]

lemma edg_anti (u v : V) : edg u v = - (edg v u : Chain V) := by
  rw [edg, edg, single_singleton_eq_cone v, single_singleton_eq_cone u, cone_cone]

lemma ori_eq_cone_edg (a b c : V) : ori a b c = cone a (edg b c) := rfl

lemma ori_swap12 (a b c : V) : ori b a c = - (ori a b c : Chain V) := by
  rw [ori, ori, cone_cone]

lemma ori_swap23 (a b c : V) : ori a c b = - (ori a b c : Chain V) := by
  rw [ori_eq_cone_edg, ori_eq_cone_edg, edg_anti, map_neg]

lemma ori_cycle (a b c : V) : ori b c a = (ori a b c : Chain V) := by
  rw [ori_swap23 b a c, ori_swap12, neg_neg]

lemma ori_self12 (a c : V) : ori a a c = (0 : Chain V) := by rw [ori, cone_cone_self]

lemma ori_self23 (a b : V) : ori a b b = (0 : Chain V) := by
  rw [ori_eq_cone_edg, edg, single_singleton_eq_cone, cone_cone_self, map_zero]

lemma ori_self13 (a b : V) : ori a b a = (0 : Chain V) := by
  rw [← ori_cycle, ori_self23]

lemma bdry_edg (u v : V) : bdry (edg u v) = Finsupp.single {v} 1 - Finsupp.single {u} 1 := by
  rw [edg, bdry_cone, bdry_single, one_smul, bdryGen, Finset.sum_singleton, Finset.erase_singleton,
    map_smul, cone_single, one_smul, coneGen, if_neg (Finset.notMem_empty u)]
  simp [sgn, cnt, Finset.filter_singleton]

lemma bdry_ori (a b c : V) : bdry (ori a b c) = edg b c - edg a c + edg a b := by
  rw [ori_eq_cone_edg, bdry_cone, bdry_edg, map_sub]; abel

lemma bdry_tet (a b c d : V) : bdry (tet a b c d) = ori b c d - ori a c d + ori a b d - ori a b c := by
  rw [tet, bdry_cone, bdry_ori, map_add, map_sub, ← ori_eq_cone_edg, ← ori_eq_cone_edg, ← ori_eq_cone_edg]; abel

lemma nrm_cone_of_free {x : V} {Y : Chain V} (h : nbhd x Y = 0) : nrm (cone x Y) = nrm Y := by
  have := nrm_cone_add_deg x Y
  rwa [deg, h, nrm_zero, add_zero] at this

lemma nbhd_ori_of_ne {x a b c : V} (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) : nbhd x (ori a b c) = 0 :=
  nbhd_cone_free ha (nbhd_cone_free hb (nbhd_single_singleton_of_ne hc))

lemma nbhd_ori_self (x b c : V) : nbhd x (ori x b c) = ori x b c := nbhd_cone x _

lemma nbhd_ori (x a b c : V) :
    nbhd x (ori a b c) = if x = a ∨ x = b ∨ x = c then ori a b c else 0 := by
  split
  · rename_i h
    rcases h with rfl | rfl | rfl
    · exact nbhd_ori_self _ _ _
    · rw [← ori_cycle, nbhd_ori_self]
    · rw [ori_cycle, nbhd_ori_self]
  · rename_i h
    push Not at h
    exact nbhd_ori_of_ne h.1 h.2.1 h.2.2

lemma nrm_ori {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : nrm (ori a b c) = 1 := by
  rw [ori, nrm_cone_of_free (nbhd_cone_free hab (nbhd_single_singleton_of_ne hac)),
    nrm_cone_of_free (nbhd_single_singleton_of_ne hbc), nrm_single, Int.natAbs_one]

lemma nrm_ori_le (a b c : V) : nrm (ori a b c) ≤ 1 := by
  rw [ori]
  have h1 := nrm_cone_add_deg a (cone b (Finsupp.single {c} (1 : ℤ)))
  have h2 := nrm_cone_add_deg b (Finsupp.single {c} (1 : ℤ))
  rw [nrm_single, Int.natAbs_one] at h2
  omega

lemma lk_ori_self {x b c : V} (hb : x ≠ b) (hc : x ≠ c) : lk x (ori x b c) = edg b c :=
  lk_cone_of_free (Y := edg b c) (nbhd_cone_free hb (nbhd_single_singleton_of_ne hc))

lemma support_cone (x : V) (Y : Chain V) : (cone x Y).support ⊆ Y.support.image (insert x) := by
  intro u hu
  rw [Finsupp.mem_support_iff, cone_apply] at hu
  split at hu
  · rename_i hxu
    refine Finset.mem_image.mpr ⟨u.erase x, Finsupp.mem_support_iff.mpr ?_, Finset.insert_erase hxu⟩
    intro h; exact hu (by rw [h, mul_zero])
  · exact absurd rfl hu

lemma support_ori (a b c : V) : (ori a b c).support ⊆ {{a, b, c}} := by
  intro u hu
  have h1 := support_cone a _ hu
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp (support_cone b _ hw)
  have : w' = {c} := by
    by_contra h; exact (Finsupp.mem_support_iff.mp hw') (Finsupp.single_eq_of_ne h)
  rw [this]; exact Finset.mem_singleton_self _

lemma suppP_ori {P : Finset V → Prop} (a b c : V) (h : P {a, b, c}) : SuppP P (ori a b c) := by
  intro s hs
  rw [Finset.mem_singleton.mp (support_ori a b c hs)]; exact h

lemma pure_ori {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Pure 3 (ori a b c) :=
  suppP_ori a b c (Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩)

lemma SuppP.zero (P : Finset V → Prop) : SuppP P (0 : Chain V) := by intro s hs; simp at hs

lemma SuppP.add {P : Finset V → Prop} {X Y : Chain V} (hX : SuppP P X) (hY : SuppP P Y) : SuppP P (X + Y) := by
  intro s hs
  rcases Finset.mem_union.mp (Finsupp.support_add hs) with h | h
  · exact hX s h
  · exact hY s h

lemma SuppP.neg {P : Finset V → Prop} {X : Chain V} (hX : SuppP P X) : SuppP P (-X) := by
  intro s hs; rw [Finsupp.support_neg] at hs; exact hX s hs

lemma SuppP.sub {P : Finset V → Prop} {X Y : Chain V} (hX : SuppP P X) (hY : SuppP P Y) : SuppP P (X - Y) := by
  rw [sub_eq_add_neg]; exact hX.add hY.neg

lemma SuppP.filter {P : Finset V → Prop} {X : Chain V} (hX : SuppP P X) (p : Finset V → Prop) [DecidablePred p] :
    SuppP P (X.filter p) := by
  intro s hs; rw [Finsupp.support_filter] at hs; exact hX s (Finset.mem_of_mem_filter s hs)

lemma SuppP.nbhd {P : Finset V → Prop} {X : Chain V} (hX : SuppP P X) (x : V) : SuppP P (nbhd x X) :=
  hX.filter _

lemma SuppP.mono {P Q : Finset V → Prop} {X : Chain V} (hX : SuppP P X) (h : ∀ s, P s → Q s) : SuppP Q X :=
  fun s hs => h s (hX s hs)

lemma sub_nbhd_eq_filter (x : V) (X : Chain V) : X - nbhd x X = X.filter (fun s => ¬ x ∈ s) := by
  ext s; simp only [Finsupp.coe_sub, Pi.sub_apply, nbhd_apply, Finsupp.filter_apply]; split_ifs <;> simp

lemma nbhd_sub_nbhd (x : V) (X : Chain V) : nbhd x (X - nbhd x X) = 0 := by
  ext s; simp only [nbhd_apply, Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply]
  split_ifs <;> simp

lemma nbhd_nbhd_comm (a b : V) (X : Chain V) : nbhd a (nbhd b X) = nbhd b (nbhd a X) := by
  ext s; simp only [nbhd_apply]; split_ifs <;> rfl

lemma nbhd_neg (x : V) (X : Chain V) : nbhd x (-X) = - nbhd x X := by
  ext s; simp only [nbhd_apply, Finsupp.coe_neg, Pi.neg_apply]; split_ifs <;> simp

lemma nbhd_sub (x : V) (X Y : Chain V) : nbhd x (X - Y) = nbhd x X - nbhd x Y := by
  rw [sub_eq_add_neg, nbhd_add, nbhd_neg, ← sub_eq_add_neg]

lemma exists_fill {X : Chain V} (x : V) (hX : bdry X = 0) : ∃ M, bdry M = X ∧ nrm M = Zvol X := by
  obtain ⟨M, hM, hMn⟩ := exists_optimal_fill (cone x X)
  rw [bdry_cone_of_closed hX] at hM hMn
  exact ⟨M, hM, hMn⟩

lemma Zvol_pos_of_ne_zero {X : Chain V} (x : V) (hX : bdry X = 0) (h : X ≠ 0) : 1 ≤ Zvol X := by
  obtain ⟨M, hM, hMn⟩ := exists_fill x hX
  by_contra h0
  have : M = 0 := nrm_eq_zero_iff.mp (by omega)
  exact h (by rw [← hM, this, map_zero])

end Tetvol
