import Tetvol.Cover.CircSim

/-! # The winding along checked tree records (spec notes/lean-spec-L7-coverage.md §5)

When the records check, `qOf` gives every face its winding value minus that of face 0, for every genuine winding. -/

namespace Tetvol.Bridge
open Chambers TetvolCore.Circ TetvolCore.Cover

variable {n : ℕ}

/-- one step of `qOf` -/
def qStep (w : List ℕ) (Q : Array ℤ) (r : ℕ × ℕ × ℕ × ℕ) : Array ℤ :=
  Q.setIfInBounds r.1 (Q[r.2.1]?.getD 0 - zN w r.2.2.1 r.2.2.2)

lemma qOf_eq (T : Tabs) (w : List ℕ) : qOf T w = T.recs.foldl (qStep w) (Array.replicate T.FA.size 0) := rfl

lemma recStep_none (FA : Array Face) (R : List (ℕ × ℕ × ℕ × ℕ)) : R.foldl (recStep FA) none = none := by
  induction R with
  | nil => rfl
  | cons r R ih => simpa [recStep] using ih

section
variable (M : Net n) {F : List Face} (hF : M.faces.map triVal = F)
include hF

lemma FA_get {i : ℕ} (hi : i < M.faces.length) : (F.toArray)[i]! = triVal M.faces[i] := by
  subst hF
  simp [hi]

/-- the invariant: a face marked seen has its winding value minus that of face 0 -/
def RInv (Q : Tri n → ℤ) (h0 : 0 < M.faces.length) (s : Array Bool) (Qa : Array ℤ) : Prop :=
  ∀ i (hi : i < M.faces.length), s[i]?.getD false = true → Qa[i]?.getD 0 = Q M.faces[i] - Q M.faces[0]

theorem rinv_step {c : ℕ} {r : Fin c → Fin n} {Q : Tri n → ℤ} (hQ : M.IsWinding r Q) (h0 : 0 < M.faces.length)
    {s s' : Array Bool} {Qa : Array ℤ} (hs : s.size = M.faces.length) (hq : Qa.size = M.faces.length)
    (rec : ℕ × ℕ × ℕ × ℕ) (hst : recStep F.toArray (some s) rec = some s') (hI : RInv M Q h0 s Qa) :
    s'.size = M.faces.length ∧ (qStep ((List.ofFn r).map Fin.val) Qa rec).size = M.faces.length ∧
      RInv M Q h0 s' (qStep ((List.ofFn r).map Fin.val) Qa rec) := by
  obtain ⟨ch, p, x, y⟩ := rec
  have hlen : F.toArray.size = M.faces.length := by subst hF; simp
  simp only [recStep] at hst
  split_ifs at hst with hb hc
  obtain rfl := Option.some.inj hst
  obtain ⟨hch, hp, hcs⟩ := hb
  rw [hlen] at hch hp
  simp only [Bool.and_eq_true, List.elem_eq_mem, decide_eq_true_eq] at hc
  obtain ⟨⟨hsp, hd1⟩, hd2⟩ := hc
  rw [FA_get M hF hp] at hd1
  rw [FA_get M hF hch] at hd2
  -- the dart in Fin
  obtain ⟨⟨a, b⟩, hab, e⟩ := List.mem_map.mp (darts_triVal M.faces[p] ▸ hd1)
  simp only [pairVal, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have hba : (b, a) ∈ Tri.dirEdges M.faces[ch] := mem_darts_triVal.mp hd2
  have hfp := M.faceOf_eq_of_mem (List.getElem_mem hp) hab
  have hfc := M.faceOf_eq_of_mem (List.getElem_mem hch) hba
  have hdir : (a, b) ∈ dirEdges M.faces := List.mem_flatMap.mpr ⟨_, List.getElem_mem hp, hab⟩
  have hw := R180.winding_differences hQ hdir
  rw [hfp, hfc, walkChain_eq] at hw
  rw [← zN_map] at hw
  refine ⟨by simp [hs], by simp [qStep, hq], ?_⟩
  intro i hi hsi
  simp only [qStep]
  by_cases hic : i = ch
  · subst hic
    rw [Array.getElem?_setIfInBounds_self_of_lt (by rw [hq]; exact hi), Option.getD_some]
    have := hI p hp hsp
    linarith
  · rw [Array.getElem?_setIfInBounds_ne (Ne.symm hic)]
    simp only [Array.getElem?_set, Ne.symm hic, if_false] at hsi
    exact hI i hi hsi

theorem rinv_fold {c : ℕ} {r : Fin c → Fin n} {Q : Tri n → ℤ} (hQ : M.IsWinding r Q) (h0 : 0 < M.faces.length) :
    ∀ (R : List (ℕ × ℕ × ℕ × ℕ)) (s s' : Array Bool) (Qa : Array ℤ), s.size = M.faces.length →
      Qa.size = M.faces.length → RInv M Q h0 s Qa → R.foldl (recStep F.toArray) (some s) = some s' →
      RInv M Q h0 s' (R.foldl (qStep ((List.ofFn r).map Fin.val)) Qa) := by
  intro R
  induction R with
  | nil => intro s s' Qa _ _ hI h; obtain rfl := Option.some.inj h; exact hI
  | cons rec R ih =>
    intro s s' Qa hs hq hI h
    simp only [List.foldl_cons] at h ⊢
    cases hst : recStep F.toArray (some s) rec with
    | none => rw [hst, recStep_none] at h; exact absurd h (by simp)
    | some s1 =>
      rw [hst] at h
      obtain ⟨h1, h2, h3⟩ := rinv_step M hF hQ h0 hs hq rec hst hI
      exact ih s1 s' _ h1 h2 h3 h

/-- **The winding along checked records.** -/
theorem qOf_spec {c : ℕ} {r : Fin c → Fin n} {Q : Tri n → ℤ} (hQ : M.IsWinding r Q)
    (hok : recsOK (mkTabs n F) = true) (i : ℕ) (hi : i < M.faces.length) :
    ∃ h0 : 0 < M.faces.length,
      (qOf (mkTabs n F) ((List.ofFn r).map Fin.val))[i]?.getD 0 = Q M.faces[i] - Q M.faces[0] := by
  have hlen : F.toArray.size = M.faces.length := by subst hF; simp
  have h0 : 0 < M.faces.length := by omega
  refine ⟨h0, ?_⟩
  simp only [recsOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨-, hok⟩ := hok
  split at hok
  · rename_i s' hs'
    simp only [List.all_eq_true, List.mem_range] at hok
    have hI0 : RInv M Q h0 ((Array.replicate (mkTabs n F).FA.size false).set! 0 true)
        (Array.replicate (mkTabs n F).FA.size 0) := by
      intro j hj hsj
      by_cases hj0 : j = 0
      · subst hj0; simp [mkTabs, hlen, h0]
      · rw [Array.set!, Array.getElem?_setIfInBounds_ne (Ne.symm hj0)] at hsj
        simp [Array.getElem?_replicate, mkTabs, hlen, hj] at hsj
    have := rinv_fold M hF hQ h0 (mkTabs n F).recs _ s' _ (by simp [mkTabs, hlen]) (by simp [mkTabs, hlen])
      hI0 hs'
    exact this i hi (hok i (by simpa [mkTabs, hlen] using hi))
  · exact absurd hok (by simp)

end

end Tetvol.Bridge
