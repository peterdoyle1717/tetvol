import Tetvol.Tests

/-!
# Value tests: the theorems instantiated on small nets

tetvol of the tetrahedron is 1; F3 applies to the triangular bipyramid (filling volume 2); F4 applies to the
octahedron and gives tetvol 4, shortfall -2.
-/

namespace Tetvol
open Taut

private noncomputable abbrev O (a b c : Fin 6) : Chain (Fin 6) := ori a b c

lemma closed_of_dcount {n : ℕ} (N : Net (Fin n)) (hd : ∀ f ∈ N.faces, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.1 ≠ f.2.2)
    (h : ∀ u v : Fin n, u < v → dcount N.faces u v = dcount N.faces v u) : bdry N.chain = 0 :=
  (bdry_chain_eq_zero_iff hd).mpr h

section Normal
set_option linter.unusedVariables false
variable {V : Type*} [LinearOrder V]

/-! Rewriting every oriented triangle to increasing order (with a sign), so that `abel` can compare chains. -/
lemma ori_rot1 {a b c : V} (h1 : b < a) (h2 : b < c) : ori a b c = ori b c a := (ori_cycle a b c).symm
lemma ori_rot2 {a b c : V} (h1 : c < a) (h2 : c < b) : ori a b c = ori c a b := by rw [ori_cycle]
lemma ori_sw {a b c : V} (h0 : a < b) (h1 : c < b) : ori a b c = - ori a c b := by rw [ori_swap23]
lemma edg_sw {u v : V} (h : v < u) : edg u v = - edg v u := edg_anti u v

end Normal

/-- the tetrahedron has tetvol 1 -/
theorem tetvol_tet : tetvol (⟨{(0,1,2), (0,2,3), (0,3,1), (3,2,1)}⟩ : Net (Fin 4)) = 1 := by
  have hc : Net.chain (⟨{(0,1,2), (0,2,3), (0,3,1), (3,2,1)}⟩ : Net (Fin 4)) = - bdry (tet 0 1 2 3) := by
    simp only [Net.chain]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, bdry_tet]
    simp only
    rw [ori_swap23 0 1 3, ori_cycle 1 3 2, ori_swap23 1 2 3]
    abel
  rw [tetvol, hc, Zvol_neg, Zvol_bdry_tet] <;> decide

/-- the triangular bipyramid on 1..5 (apexes 2 and 4 over the triangle 1 3 5), from the octahedron by flattening -/
private noncomputable abbrev B1 : Chain (Fin 6) := O 5 2 1 + O 5 3 2 + O 5 4 3 + O 5 1 4 + O 1 2 3 + O 1 3 4

theorem B1_closed : bdry B1 = 0 := by
  simp only [map_add, bdry_ori_cyc]
  simp (disch := decide) only [edg_sw]
  abel

theorem B1_pure : Pure 3 B1 := by
  refine (((((pure_ori ?_ ?_ ?_).add (pure_ori ?_ ?_ ?_)).add (pure_ori ?_ ?_ ?_)).add (pure_ori ?_ ?_ ?_)).add
    (pure_ori ?_ ?_ ?_)).add (pure_ori ?_ ?_ ?_) <;> decide

/-- F3 on the bipyramid: the vertex 2 has degree 3 -/
theorem Zvol_B1 : Zvol B1 = 2 := by
  have hS : nbhd 2 B1 = ori 2 1 5 + ori 2 5 3 + ori 2 3 1 := by
    simp only [nbhd_add, nbhd_ori]
    simp (disch := decide) only [ori_rot1, ori_rot2, ori_sw]
    simp
  rw [Zvol_deg3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) B1_closed B1_pure hS]
  have hY : B1 - nbhd 2 B1 + ori 1 5 3 = - bdry (tet 1 3 4 5) := by
    rw [hS, bdry_tet]
    simp only [B1, O]
    simp (disch := decide) only [ori_rot1, ori_rot2, ori_sw]
    abel
  rw [hY, Zvol_neg, Zvol_bdry_tet] <;> decide

private noncomputable abbrev B2 : Chain (Fin 6) := O 5 2 1 + O 5 3 2 + O 5 4 3 + O 5 1 4 + O 2 3 4 + O 2 4 1

theorem B2_closed : bdry B2 = 0 := by
  simp only [map_add, bdry_ori_cyc]
  simp (disch := decide) only [edg_sw]
  abel

theorem B2_pure : Pure 3 B2 := by
  refine (((((pure_ori ?_ ?_ ?_).add (pure_ori ?_ ?_ ?_)).add (pure_ori ?_ ?_ ?_)).add (pure_ori ?_ ?_ ?_)).add
    (pure_ori ?_ ?_ ?_)).add (pure_ori ?_ ?_ ?_) <;> decide

theorem Zvol_B2 : Zvol B2 = 2 := by
  have hS : nbhd 1 B2 = ori 1 5 2 + ori 1 2 4 + ori 1 4 5 := by
    simp only [nbhd_add, nbhd_ori]
    simp (disch := decide) only [ori_rot1, ori_rot2, ori_sw]
    simp
    abel
  rw [Zvol_deg3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) B2_closed B2_pure hS]
  have hY : B2 - nbhd 1 B2 + ori 5 2 4 = - bdry (tet 2 3 4 5) := by
    rw [hS, bdry_tet]
    simp only [B2, O]
    simp (disch := decide) only [ori_rot1, ori_rot2, ori_sw]
    abel
  rw [hY, Zvol_neg, Zvol_bdry_tet] <;> decide

lemma oct_chain : Net.chain (⟨octF⟩ : Net (Fin 6)) =
    O 0 1 2 + O 0 2 3 + O 0 3 4 + O 0 4 1 + O 5 2 1 + O 5 3 2 + O 5 4 3 + O 5 1 4 := by
  simp only [Net.chain, octF]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

/-- F4 on the octahedron: tetvol 4 -/
theorem tetvol_oct : tetvol (⟨octF⟩ : Net (Fin 6)) = 4 := by
  have hX := oct_isNet.closed
  have hP := Net.pure_chain oct_isNet
  rw [oct_chain] at hX hP
  have hS : nbhd 0 (O 0 1 2 + O 0 2 3 + O 0 3 4 + O 0 4 1 + O 5 2 1 + O 5 3 2 + O 5 4 3 + O 5 1 4) =
      ori 0 1 2 + ori 0 2 3 + ori 0 3 4 + ori 0 4 1 := by
    simp only [nbhd_add, nbhd_ori]
    simp
  rw [tetvol, oct_chain, Zvol_deg4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hX hP hS]
  have h1 : O 0 1 2 + O 0 2 3 + O 0 3 4 + O 0 4 1 + O 5 2 1 + O 5 3 2 + O 5 4 3 + O 5 1 4 -
      (ori 0 1 2 + ori 0 2 3 + ori 0 3 4 + ori 0 4 1) + (ori 1 2 3 + ori 1 3 4) = B1 := by
    simp only [B1, O]; abel
  have h2 : O 0 1 2 + O 0 2 3 + O 0 3 4 + O 0 4 1 + O 5 2 1 + O 5 3 2 + O 5 4 3 + O 5 1 4 -
      (ori 0 1 2 + ori 0 2 3 + ori 0 3 4 + ori 0 4 1) + (ori 2 3 4 + ori 2 4 1) = B2 := by
    simp only [B2, O]; abel
  rw [hS, h1, h2, Zvol_B1, Zvol_B2]; rfl

theorem shortfall_oct : shortfall (⟨octF⟩ : Net (Fin 6)) = -2 := by
  have hv : (Net.verts (⟨octF⟩ : Net (Fin 6))).card = 6 := by decide
  rw [shortfall, hv, tetvol_oct]; norm_num

end Tetvol

namespace Tetvol
open Taut

/-- contraction moves an edge at `a` to `b` -/
example : contract (0 : Fin 3) 1 (Finsupp.single {0, 2} 1) = Finsupp.single {1, 2} 1 := by
  rw [contract, nbhd_single_of_mem (by decide), sub_self, zero_add, lk_single, one_smul, lkGen, if_pos (by decide),
    map_smul, cone_single, one_smul, coneGen, if_neg (by decide)]
  have e : ({0, 2} : Finset (Fin 3)).erase 0 = {2} := by decide
  have s1 : sgn (0 : Fin 3) {0, 2} = 1 := by decide
  have s2 : sgn (1 : Fin 3) {2} = 1 := by decide
  have i : insert (1 : Fin 3) ({2} : Finset (Fin 3)) = {1, 2} := rfl
  rw [e, s1, s2, i, one_smul, one_smul]

/-- contraction kills a simplex containing both vertices -/
example : contract (0 : Fin 3) 1 (Finsupp.single {0, 1} 1) = 0 := by
  rw [contract, nbhd_single_of_mem (by decide), sub_self, zero_add, lk_single, one_smul, lkGen, if_pos (by decide),
    map_smul, cone_single, one_smul, coneGen, if_pos (by decide), smul_zero]

/-- a negative coefficient on a simplex without `a` is untouched -/
example : contract (0 : Fin 3) 1 (Finsupp.single {1, 2} (-3)) = Finsupp.single {1, 2} (-3) := by
  rw [contract, nbhd_single_of_notMem (by decide), sub_zero, lk_single, lkGen, if_neg (by decide), smul_zero,
    map_zero, add_zero]

/-- removing a degree-3 vertex of the tetrahedron leaves zero (so the net-level F3 needs at least five vertices) -/
example : (O 0 1 2 + O 0 2 3 + O 0 3 1 + O 3 2 1) - (O 0 1 2 + O 0 2 3 + O 0 3 1) + ori 1 2 3 = 0 := by
  simp (disch := decide) only [ori_rot2, ori_sw]
  abel

end Tetvol
