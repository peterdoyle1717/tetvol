import Tetvol.Basic
import Tetvol.Flatten
import TetvolCore.Eval

/-!
# A verified F3/F4 evaluator on face lists

`tv k F` runs the F3/F4 recursion on a list of oriented triangles; `tv_sound`: if `F` is closed and `tv k F = some m`
then the filling volume of `F` is `m`. `ub k cs F` follows the choices `cs` at F4 steps and uses the cone bound where
no step applies; `ub_sound`: the filling volume is at most `ub k cs F`. Spec: notes/lean-spec-L2a.md (audited).
-/

namespace Tetvol
open Taut

variable {n : ℕ}
set_option linter.unusedSectionVars false

/-- the chain of a face list -/
noncomputable def chainL (F : List (Tri n)) : Chain (Fin n) := (F.map fun f => ori f.1 f.2.1 f.2.2).sum

/-! ## Chain identities -/

@[simp] lemma chainL_nil : chainL ([] : List (Tri n)) = 0 := by simp [chainL]

@[simp] lemma chainL_cons (f : Tri n) (F : List (Tri n)) :
    chainL (f :: F) = ori f.1 f.2.1 f.2.2 + chainL F := by simp [chainL]

@[simp] lemma chainL_append (F G : List (Tri n)) : chainL (F ++ G) = chainL F + chainL G := by
  simp [chainL]

lemma ori_of_rot {x : Fin n} {f : Tri n} {u v : Fin n} (h : rot x f = some (u, v)) :
    ori f.1 f.2.1 f.2.2 = ori x u v := by
  obtain ⟨a, b, c⟩ := f
  unfold rot at h
  dsimp only at h ⊢
  by_cases h1 : a = x
  · rw [if_pos h1] at h; cases h; rw [h1]
  by_cases h2 : b = x
  · rw [if_neg h1, if_pos h2] at h; cases h; rw [h2]; exact (ori_cycle _ _ _).symm
  by_cases h3 : c = x
  · rw [if_neg h1, if_neg h2, if_pos h3] at h; cases h; rw [h3]; exact ori_cycle _ _ _
  rw [if_neg h1, if_neg h2, if_neg h3] at h; cases h

lemma rot_eq_none {x : Fin n} {f : Tri n} : rot x f = none ↔ ¬ HasV x f := by
  obtain ⟨a, b, c⟩ := f
  simp only [rot, HasV]
  split_ifs <;> simp_all

lemma nbhd_ori_tri (x : Fin n) (f : Tri n) :
    nbhd x (ori f.1 f.2.1 f.2.2) = if HasV x f then ori f.1 f.2.1 f.2.2 else 0 := by
  rw [nbhd_ori]; simp only [HasV, eq_comm]

lemma nbhd_chainL (x : Fin n) (F : List (Tri n)) :
    nbhd x (chainL F) = ((star x F).map fun e => ori x e.1 e.2).sum := by
  induction F with
  | nil => simp [star]
  | cons f F ih =>
    rw [chainL_cons, nbhd_add, ih, nbhd_ori_tri]
    simp only [star, List.filterMap_cons]
    rcases hr : rot x f with _ | ⟨u, v⟩
    · rw [if_neg (rot_eq_none.mp hr)]; simp
    · have hv : HasV x f := by_contra fun h => by rw [rot_eq_none.mpr h] at hr; cases hr
      rw [if_pos hv, ori_of_rot hr]; simp

lemma chainL_removeX (x : Fin n) (F : List (Tri n)) :
    chainL (removeX x F) = chainL F - nbhd x (chainL F) := by
  induction F with
  | nil => simp [removeX]
  | cons f F ih =>
    rw [chainL_cons, nbhd_add, nbhd_ori_tri]
    by_cases hv : HasV x f
    · have e : removeX x (f :: F) = removeX x F := by simp [removeX, hv]
      rw [e, ih, if_pos hv]; abel
    · have e : removeX x (f :: F) = f :: removeX x F := by simp [removeX, hv]
      rw [e, chainL_cons, ih, if_neg hv]; abel

lemma ori_of_revRot {t f : Tri n} (h : IsRevRot t f) : ori f.1 f.2.1 f.2.2 = - ori t.1 t.2.1 t.2.2 := by
  rcases h with rfl | rfl | rfl
  · exact ori_swap23 _ _ _
  · rw [ori_cycle t.1 t.2.2 t.2.1]; exact ori_swap23 _ _ _
  · exact ori_swap12 _ _ _

lemma chainL_addCancel (F : List (Tri n)) (t : Tri n) :
    chainL (addCancel F t) = chainL F + ori t.1 t.2.1 t.2.2 := by
  unfold addCancel
  split
  · rename_i f hf
    have hmem := List.mem_of_find?_eq_some hf
    have hp : IsRevRot t f := by simpa using List.find?_some hf
    have hperm := List.perm_cons_erase hmem
    have hs : chainL F = ori f.1 f.2.1 f.2.2 + chainL (F.erase f) := by
      rw [chainL, (hperm.map _).sum_eq]; simp [chainL]
    rw [hs, ori_of_revRot hp]; abel
  · simp

lemma pure_chainL (F : List (Tri n)) : Pure 3 (chainL F) := by
  induction F with
  | nil => simpa using SuppP.zero _
  | cons f F ih =>
    rw [chainL_cons]
    refine SuppP.add ?_ ih
    obtain ⟨a, b, c⟩ := f
    by_cases h1 : a = b
    · subst h1; rw [ori_self12]; exact SuppP.zero _
    by_cases h2 : b = c
    · subst h2; rw [ori_self23]; exact SuppP.zero _
    by_cases h3 : a = c
    · subst h3; rw [ori_self13]; exact SuppP.zero _
    exact pure_ori h1 h3 h2

/-! ## The steps -/

lemma step3_spec {x : Fin n} {F G : List (Tri n)} (h : step3 x F = some G) :
    ∃ a b c, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      nbhd x (chainL F) = ori x a b + ori x b c + ori x c a ∧
      chainL G = chainL F - nbhd x (chainL F) + ori a b c := by
  unfold step3 at h
  split at h
  · rename_i a b rest hS
    split at h
    · rename_i c _
      split_ifs at h with hc
      obtain ⟨h1, h2, h3, h4, h5, h6, hp⟩ := hc
      cases h
      refine ⟨a, b, c, h1, h2, h3, h4, h5, h6, ?_, ?_⟩
      · rw [nbhd_chainL, (hp.map _).sum_eq]; simp; abel
      · rw [chainL_addCancel, chainL_removeX]
    · cases h
  · cases h

lemma step4_spec {x : Fin n} {F G1 G2 : List (Tri n)} (h : step4 x F = some (G1, G2)) :
    ∃ y p z q, x ≠ y ∧ x ≠ p ∧ x ≠ z ∧ x ≠ q ∧ y ≠ p ∧ y ≠ z ∧ y ≠ q ∧ p ≠ z ∧ p ≠ q ∧ z ≠ q ∧
      nbhd x (chainL F) = ori x y p + ori x p z + ori x z q + ori x q y ∧
      chainL G1 = chainL F - nbhd x (chainL F) + (ori y p z + ori y z q) ∧
      chainL G2 = chainL F - nbhd x (chainL F) + (ori p z q + ori p q y) := by
  unfold step4 at h
  split at h
  · rename_i y p rest hS
    split at h
    · rename_i z _
      split at h
      · rename_i q _
        split_ifs at h with hc
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hp⟩ := hc
        cases h
        refine ⟨y, p, z, q, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_, ?_, ?_⟩
        · rw [nbhd_chainL, (hp.map _).sum_eq]; simp; abel
        · rw [chainL_addCancel, chainL_addCancel, chainL_removeX]; abel
        · rw [chainL_addCancel, chainL_addCancel, chainL_removeX]; abel
      · cases h
    · cases h
  · cases h

lemma Zvol_zero' : Zvol (0 : Chain (Fin n)) = 0 := Nat.le_zero.mp (Zvol_le (M := 0) (map_zero _))

/-- **Soundness of the exact evaluator.** -/
theorem tv_sound : ∀ (k : ℕ) (F : List (Tri n)) (m : ℕ), bdry (chainL F) = 0 → tv k F = some m →
    Zvol (chainL F) = m := by
  intro k
  induction k with
  | zero =>
    intro F m _ h
    cases F with
    | nil => simp [tv] at h; subst h; simp [Zvol_zero']
    | cons f F => simp [tv] at h
  | succ k ih =>
    intro F m hX h
    cases F with
    | nil => simp [tv] at h; subst h; simp [Zvol_zero']
    | cons f F' =>
      simp only [tv] at h
      split at h
      · rename_i G hG
        obtain ⟨x, -, hx⟩ := List.exists_of_findSome?_eq_some hG
        obtain ⟨a, b, c, h1, h2, h3, h4, h5, h6, hS, hGc⟩ := step3_spec hx
        have hGcl : bdry (chainL G) = 0 := by
          rw [hGc, bdry_flat (by rw [cone_bdry_deg3, hS]), hX]
        obtain ⟨m', hm', rfl⟩ := Option.map_eq_some_iff.mp h
        rw [Zvol_deg3 h1 h2 h3 h4 h5 h6 hX (pure_chainL _) hS, ← hGc, ih G m' hGcl hm']
      · split at h
        · rename_i G1 G2 hG
          obtain ⟨x, -, hx⟩ := List.exists_of_findSome?_eq_some hG
          obtain ⟨y, p, z, q, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hS, hG1, hG2⟩ := step4_spec hx
          have c1 : bdry (chainL G1) = 0 := by rw [hG1, bdry_flat (by rw [cone_bdry_deg4a, hS]), hX]
          have c2 : bdry (chainL G2) = 0 := by rw [hG2, bdry_flat (by rw [cone_bdry_deg4b, hS]), hX]
          split at h
          · rename_i a b ha hb
            cases h
            rw [Zvol_deg4 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hX (pure_chainL _) hS, ← hG1, ← hG2,
              ih G1 a c1 ha, ih G2 b c2 hb]
          · cases h
        · cases h

/-! ## The upper-bound evaluator -/

lemma nrm_chainL_le (F : List (Tri n)) : nrm (chainL F) ≤ F.length := by
  induction F with
  | nil => simp
  | cons f F ih =>
    rw [chainL_cons, List.length_cons]
    have := nrm_add_le (ori f.1 f.2.1 f.2.2) (chainL F)
    have := nrm_ori_le f.1 f.2.1 f.2.2
    omega

lemma Zvol_le_removeX {F : List (Tri n)} (hX : bdry (chainL F) = 0) (x : Fin n) :
    Zvol (chainL F) ≤ (removeX x F).length := by
  have h1 : cone x (chainL F) = cone x (chainL (removeX x F)) := by
    rw [chainL_removeX, map_sub, ← cone_lk x (chainL F), cone_cone_self, sub_zero]
  have h2 := nrm_cone_add_deg x (chainL (removeX x F))
  have h3 := nrm_chainL_le (removeX x F)
  have h4 := Zvol_le_nrm_cone (x := x) hX
  rw [h1] at h4
  omega

lemma le_foldr_min {a init : ℕ} {l : List ℕ} (h0 : a ≤ init) (h : ∀ y ∈ l, a ≤ y) : a ≤ l.foldr min init := by
  induction l with
  | nil => exact h0
  | cons y l ih =>
    simp only [List.foldr_cons]
    exact le_min (h y (List.mem_cons_self ..)) (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

lemma Zvol_le_coneBound {f : Tri n} {F : List (Tri n)} (hX : bdry (chainL (f :: F)) = 0) :
    Zvol (chainL (f :: F)) ≤ coneBound (f :: F) := by
  apply le_foldr_min
  · exact (Zvol_le_removeX hX f.1).trans (List.length_filter_le _ _)
  · intro y hy
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
    exact Zvol_le_removeX hX x

/-- **Soundness of the upper-bound evaluator.** -/
theorem ub_sound : ∀ (k : ℕ) (cs : List Bool) (F : List (Tri n)), bdry (chainL F) = 0 →
    Zvol (chainL F) ≤ ub k cs F := by
  intro k
  induction k with
  | zero =>
    intro cs F hX
    cases F with
    | nil => simp [Zvol_zero']
    | cons f F => exact Zvol_le_coneBound hX
  | succ k ih =>
    intro cs F hX
    cases F with
    | nil => simp [Zvol_zero']
    | cons f F' =>
      simp only [ub]
      split
      · rename_i G hG
        obtain ⟨x, -, hx⟩ := List.exists_of_findSome?_eq_some hG
        obtain ⟨a, b, c, h1, h2, h3, h4, h5, h6, hS, hGc⟩ := step3_spec hx
        have hGcl : bdry (chainL G) = 0 := by
          rw [hGc, bdry_flat (by rw [cone_bdry_deg3, hS]), hX]
        rw [Zvol_deg3 h1 h2 h3 h4 h5 h6 hX (pure_chainL _) hS, ← hGc]
        have := ih cs G hGcl; omega
      · split
        · rename_i G1 G2 hG
          obtain ⟨x, -, hx⟩ := List.exists_of_findSome?_eq_some hG
          obtain ⟨y, p, z, q, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hS, hG1, hG2⟩ := step4_spec hx
          have c1 : bdry (chainL G1) = 0 := by rw [hG1, bdry_flat (by rw [cone_bdry_deg4a, hS]), hX]
          have c2 : bdry (chainL G2) = 0 := by rw [hG2, bdry_flat (by rw [cone_bdry_deg4b, hS]), hX]
          rw [Zvol_deg4 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hX (pure_chainL _) hS, ← hG1, ← hG2]
          split
          · exact Nat.add_le_add_left ((min_le_right _ _).trans (ih _ G2 c2)) 2
          · exact Nat.add_le_add_left ((min_le_left _ _).trans (ih _ G1 c1)) 2
          · exact Nat.add_le_add_left ((min_le_left _ _).trans (ih _ G1 c1)) 2
        · exact Zvol_le_coneBound hX

/-! ## Nets -/

lemma Net.chain_eq_chainL (N : Net (Fin n)) : N.chain = chainL N.faces.toList := by
  rw [Net.chain, chainL, Finset.sum_map_toList]

lemma chainL_eq_chain_toFinset {F : List (Tri n)} (h : F.Nodup) : chainL F = Net.chain ⟨F.toFinset⟩ := by
  rw [Net.chain, chainL, List.sum_toFinset _ h]

/-- tetvol of a net given as a duplicate-free face list, from the exact evaluator -/
theorem tetvol_of_tv {F : List (Tri n)} (hd : F.Nodup) (hN : IsNet (⟨F.toFinset⟩ : Net (Fin n))) {k m : ℕ}
    (h : tv k F = some m) : tetvol (⟨F.toFinset⟩ : Net (Fin n)) = m := by
  rw [tetvol, ← chainL_eq_chain_toFinset hd]
  exact tv_sound k F m (by rw [chainL_eq_chain_toFinset hd]; exact hN.closed) h

/-- an upper bound for tetvol from the upper-bound evaluator -/
theorem tetvol_le_of_ub {F : List (Tri n)} (hd : F.Nodup) (hN : IsNet (⟨F.toFinset⟩ : Net (Fin n))) (k : ℕ)
    (cs : List Bool) : tetvol (⟨F.toFinset⟩ : Net (Fin n)) ≤ ub k cs F := by
  rw [tetvol, ← chainL_eq_chain_toFinset hd]
  exact ub_sound k cs F (by rw [chainL_eq_chain_toFinset hd]; exact hN.closed)

end Tetvol
