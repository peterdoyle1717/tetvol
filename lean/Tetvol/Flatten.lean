import Tetvol.Ori
import Tetvol.FC
import Taut.Theorem1

/-!
# Theorems F3 and F4: vertices of degree 3 and 4

For a closed pure 2-chain `X`:
* F3: if the star of `x` is the three triangles `(x,a,b), (x,b,c), (x,c,a)`, then removing `x` and adding the
  triangle `(a,b,c)` lowers the filling volume by exactly one.
* F4: if the star of `x` is the four triangles `(x,y,p), (x,p,z), (x,z,q), (x,q,y)`, then the filling volume is
  two more than the lesser of the volumes of the two flattenings (`x` removed, the square `ypzq` triangulated by
  the diagonal `yz` or by the diagonal `pq`).
-/

namespace Tetvol
open Taut

variable {V : Type*} [LinearOrder V]
set_option linter.unusedSectionVars false

lemma nrm_tet_le (a b c d : V) : nrm (tet a b c d) ≤ 1 := by
  have h1 := nrm_cone_add_deg a (ori b c d)
  have h2 := nrm_ori_le b c d
  rw [tet]; omega

lemma nrm_tet {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) : nrm (tet a b c d) = 1 := by
  rw [tet, nrm_cone_of_free (nbhd_ori_of_ne hab hac had), nrm_ori hbc hbd hcd]

lemma tet_ne_zero {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) : tet a b c d ≠ 0 := by
  intro h; have := nrm_tet hab hac had hbc hbd hcd; rw [h, nrm_zero] at this; exact zero_ne_one this

/-- the boundary of a tetrahedron has filling volume one -/
theorem Zvol_bdry_tet {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) : Zvol (bdry (tet a b c d)) = 1 := by
  apply le_antisymm
  · exact (Zvol_le rfl).trans (nrm_tet_le a b c d)
  · refine Zvol_pos_of_ne_zero a (bdry_bdry _) fun h0 => tet_ne_zero hab hac had hbc hbd hcd ?_
    have h := bdry_cone_add_cone_bdry a (tet a b c d)
    rw [h0, map_zero, add_zero, tet, cone_cone_self, map_zero] at h
    rw [tet]; exact h.symm

lemma Zvol_neg (X : Chain V) : Zvol (-X) = Zvol X := by
  unfold Zvol
  congr 1
  ext n
  constructor
  · rintro ⟨M, hM, rfl⟩; exact ⟨-M, by rw [map_neg, hM, neg_neg], nrm_neg M⟩
  · rintro ⟨M, hM, rfl⟩; exact ⟨-M, by rw [map_neg, hM], nrm_neg M⟩

/-- **F3.** -/
theorem Zvol_deg3 {x a b c : V} (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {X : Chain V} (hX : bdry X = 0) (hdim : Pure 3 X)
    (hS : nbhd x X = ori x a b + ori x b c + ori x c a) :
    Zvol X = 1 + Zvol (X - nbhd x X + ori a b c) := by
  set Y := X - nbhd x X + ori a b c with hY
  set T := nbhd x X - ori a b c with hT
  have hXTY : X = T + Y := by rw [hT, hY]; abel
  have hTb : T = - bdry (tet x a b c) := by
    rw [hT, hS, bdry_tet, ori_swap23 x c a]; abel
  have hTc : bdry T = 0 := by rw [hTb, map_neg, bdry_bdry, neg_zero]
  have hYc : bdry Y = 0 := by
    have := congrArg bdry hXTY; rw [map_add, hTc, zero_add, hX] at this; exact this.symm
  have hZT : Zvol T = 1 := by
    rw [hTb, Zvol_neg, Zvol_bdry_tet hxa hxb hxc hab hac hbc]
  have hxY : x ∉ vert Y := by
    rw [← nbhd_eq_zero_iff, hY, nbhd_add, nbhd_sub_nbhd, nbhd_ori_of_ne hxa hxb hxc, add_zero]
  have hadd := Zvol_add_of_almost_disjoint (n := 2) (A := {x, a, b, c}) (B := vert Y ∪ {a, b, c})
    (p := a) (q := b) (X := T) (Y := Y) (by norm_num) (by simp) (by simp) hab ?_ ?_ ?_ hTc hYc
  · rw [hXTY, hadd, hZT]
  · -- A ∩ B ⊆ {a, b, c}
    have hsub : ({x, a, b, c} : Finset V) ∩ (vert Y ∪ {a, b, c}) ⊆ {a, b, c} := by
      intro v hv
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with ⟨h1 | h1 | h1 | h1, h2⟩
      · subst h1
        rcases h2 with h2 | h2 | h2 | h2
        · exact absurd h2 hxY
        · exact absurd h2 hxa
        · exact absurd h2 hxb
        · exact absurd h2 hxc
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
    exact (Finset.card_le_card hsub).trans Finset.card_le_three
  · -- T lives on A, in dimension 2
    have hP : SuppP (fun s => s ⊆ ({x, a, b, c} : Finset V) ∧ s.card = 3) T := by
      rw [hT, hS]
      refine ((suppP_ori _ _ _ ⟨?_, ?_⟩).add (suppP_ori _ _ _ ⟨?_, ?_⟩) |>.add
        (suppP_ori _ _ _ ⟨?_, ?_⟩)).sub (suppP_ori _ _ _ ⟨?_, ?_⟩)
      all_goals first
        | (intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢; tauto)
        | (refine Finset.card_eq_three.mpr ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;>
            first | assumption | (apply Ne.symm; assumption))
    exact hP
  · -- Y lives on B, in dimension 2
    have hYp : Pure 3 Y := (hdim.sub (hdim.nbhd x)).add (pure_ori hab hac hbc)
    intro s hs
    refine ⟨fun v hv => Finset.mem_union_left _ (mem_vert.mpr ⟨s, hs, hv⟩), hYp s hs⟩

/-- a flat disc `D` spanning the link of `x` gives a filling: `Zvol X ≤ nrm D + Zvol (X - star + D)` -/
lemma Zvol_le_flat {x : V} {X D : Chain V} (hX : bdry X = 0) (hD : cone x (bdry D) = nbhd x X) :
    Zvol X ≤ nrm D + Zvol (X - nbhd x X + D) := by
  have hbc : bdry (cone x D) = D - nbhd x X := by rw [bdry_cone, hD]
  have hX1 : X - nbhd x X + D = X + bdry (cone x D) := by rw [hbc]; abel
  have hc : bdry (X - nbhd x X + D) = 0 := by rw [hX1, map_add, hX, bdry_bdry, add_zero]
  obtain ⟨C, hC, hCn⟩ := exists_fill x hc
  have h1 : Zvol X ≤ nrm (C - cone x D) := Zvol_le (by rw [map_sub, hC, hX1]; abel)
  have h2 := nrm_add_le C (-(cone x D))
  have h3 := nrm_cone_add_deg x D
  rw [nrm_neg, ← sub_eq_add_neg] at h2
  omega

/-- **F4.** -/
theorem Zvol_deg4 {x y p z q : V} (hxy : x ≠ y) (hxp : x ≠ p) (hxz : x ≠ z) (hxq : x ≠ q) (hyp : y ≠ p)
    (hyz : y ≠ z) (hyq : y ≠ q) (hpz : p ≠ z) (hpq : p ≠ q) (hzq : z ≠ q) {X : Chain V} (hX : bdry X = 0)
    (hdim : Pure 3 X) (hS : nbhd x X = ori x y p + ori x p z + ori x z q + ori x q y) :
    Zvol X = 2 + min (Zvol (X - nbhd x X + (ori y p z + ori y z q)))
      (Zvol (X - nbhd x X + (ori p z q + ori p q y))) := by
  apply le_antisymm
  · -- the two explicit fillings
    have hD1 : cone x (bdry (ori y p z + ori y z q)) = nbhd x X := by
      rw [hS, map_add, bdry_ori, bdry_ori]
      simp only [map_add, map_sub, ← ori_eq_cone_edg]
      rw [ori_swap23 x q y]; abel
    have hD2 : cone x (bdry (ori p z q + ori p q y)) = nbhd x X := by
      rw [hS, map_add, bdry_ori, bdry_ori]
      simp only [map_add, map_sub, ← ori_eq_cone_edg]
      rw [ori_swap23 x y p]; abel
    have n1 := (nrm_add_le (ori y p z) (ori y z q)).trans (add_le_add (nrm_ori_le y p z) (nrm_ori_le y z q))
    have n2 := (nrm_add_le (ori p z q) (ori p q y)).trans (add_le_add (nrm_ori_le p z q) (nrm_ori_le p q y))
    have u1 := Zvol_le_flat hX hD1
    have u2 := Zvol_le_flat hX hD2
    omega
  · -- flip or contract at the edge xy
    have hE : nbhd x (nbhd y X) = ori x y p + ori y x q := by
      rw [nbhd_nbhd_comm, hS, nbhd_add, nbhd_add, nbhd_add, ori_cycle y x q,
        nbhd_ori_of_ne (Ne.symm hxy) hyp hyz, nbhd_ori_of_ne (Ne.symm hxy) hyz hyq, nbhd_ori_self,
        ori_eq_cone_edg x y p, nbhd_cone_of_ne hxy, edg, nbhd_cone, ← edg, ← ori_eq_cone_edg]
      abel
    have hfc := Zvol_flip_or_contract hxy hxp hxq hyp hyq hpq hX hE
    -- the contraction is the yz flattening
    have hct : contract x y X = X - nbhd x X + (ori y p z + ori y z q) := by
      rw [contract, ← lk_nbhd_self, hS]
      simp only [map_add]
      rw [lk_ori_self hxy hxp, lk_ori_self hxp hxz, lk_ori_self hxz hxq, lk_ori_self hxq hxy]
      simp only [← ori_eq_cone_edg, ori_self12, ori_self13]
      abel
    -- after the flip, x has degree 3, and F3 gives the pq flattening
    set X' := X + bdry (tet x y p q) with hX'
    have hbt : nbhd x (bdry (tet x y p q)) = - ori x p q + ori x y q - ori x y p := by
      rw [bdry_tet, nbhd_sub, nbhd_add, nbhd_sub, nbhd_ori_of_ne hxy hxp hxq, nbhd_ori_self, nbhd_ori_self,
        nbhd_ori_self]
      abel
    have hS' : nbhd x X' = ori x p z + ori x z q + ori x q p := by
      rw [hX', nbhd_add, hS, hbt, ori_swap23 x q y, ori_swap23 x q p]; abel
    have hc' : bdry X' = 0 := by rw [hX', map_add, hX, bdry_bdry, add_zero]
    have hp' : Pure 3 X' := by
      rw [hX', bdry_tet]
      exact hdim.add ((((pure_ori hyp hyq hpq).sub (pure_ori hxp hxq hpq)).add (pure_ori hxy hxq hyq)).sub
        (pure_ori hxy hxp hyp))
    have hf3 := Zvol_deg3 hxp hxz hxq hpz hpq hzq hc' hp' hS'
    have hflat : X' - nbhd x X' + ori p z q = X - nbhd x X + (ori p z q + ori p q y) := by
      rw [hX', nbhd_add, hbt, bdry_tet, ori_cycle y p q]; abel
    rw [hflat] at hf3
    rw [hct, hf3] at hfc
    omega

/-! ## The replacement discs, and boundary preservation -/

lemma cone_bdry_deg3 (x a b c : V) : cone x (bdry (ori a b c)) = ori x a b + ori x b c + ori x c a := by
  rw [bdry_ori, map_add, map_sub, ← ori_eq_cone_edg, ← ori_eq_cone_edg, ← ori_eq_cone_edg, ori_swap23 x c a]; abel

lemma cone_bdry_deg4a (x y p z q : V) :
    cone x (bdry (ori y p z + ori y z q)) = ori x y p + ori x p z + ori x z q + ori x q y := by
  rw [map_add, bdry_ori, bdry_ori]
  simp only [map_add, map_sub, ← ori_eq_cone_edg]
  rw [ori_swap23 x q y]; abel

lemma cone_bdry_deg4b (x y p z q : V) :
    cone x (bdry (ori p z q + ori p q y)) = ori x y p + ori x p z + ori x z q + ori x q y := by
  rw [map_add, bdry_ori, bdry_ori]
  simp only [map_add, map_sub, ← ori_eq_cone_edg]
  rw [ori_swap23 x y p]; abel

/-- replacing the star of `x` by a disc `D` with `cone x (∂D)` = the star does not change the boundary -/
lemma bdry_flat {x : V} {X D : Chain V} (hD : cone x (bdry D) = nbhd x X) :
    bdry (X - nbhd x X + D) = bdry X := by
  have hbc : bdry (cone x D) = D - nbhd x X := by rw [bdry_cone, hD]
  have hX1 : X - nbhd x X + D = X + bdry (cone x D) := by rw [hbc]; abel
  rw [hX1, map_add, bdry_bdry, add_zero]

/-- the cone bound: a closed chain is filled by its cone from any vertex -/
lemma Zvol_le_nrm_cone {x : V} {X : Chain V} (hX : bdry X = 0) : Zvol X ≤ nrm (cone x X) :=
  Zvol_le (bdry_cone_of_closed hX)

end Tetvol
