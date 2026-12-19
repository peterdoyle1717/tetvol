import Tetvol.Handoff.Defs

/-! # Moving the origin along the end line, and turning a tube round (spec notes/lean-spec-L8-handoff.md, D1 and §4) -/

namespace Tetvol.Handoff
open Chambers Chambers.Tube TetvolCore

variable {n : ℕ} {N : Chambers.Net n} {a b T : ℕ} {ε : ℤ} {τ : ℤ × ℤ}

lemma corners_add (D : Bool × (ℤ × ℤ)) (w : ℤ × ℤ) : Tube.corners (D.1, D.2 + w) =
    ((Tube.corners D).1 + w, (Tube.corners D).2.1 + w, (Tube.corners D).2.2 + w) := by
  obtain ⟨_ | _, i, j⟩ := D <;> obtain ⟨x, y⟩ := w <;> simp [Tube.corners] <;> constructor <;> ring

lemma height_add' (τ z w : ℤ × ℤ) : height τ (z + w) = height τ z + height τ w := by
  simp only [height, Prod.fst_add, Prod.snd_add]; ring

lemma extend_add (φ : ℤ × ℤ → Fin n) (w : ℤ × ℤ) (P : ℝ × ℝ) :
    extend (fun z => φ (z + w)) P = extend φ (P.1 + w.1, P.2 + w.2) := by
  obtain ⟨x, y⟩ := w
  simp only [extend, Int.floor_add_intCast, Int.cast_add, Prod.mk_add_mk]
  have e1 : P.1 + (x : ℝ) - ((⌊P.1⌋ : ℝ) + x) = P.1 - ⌊P.1⌋ := by ring
  have e2 : P.2 + (y : ℝ) - ((⌊P.2⌋ : ℝ) + y) = P.2 - ⌊P.2⌋ := by ring
  rw [e1, e2, show ⌊P.1⌋ + 1 + x = ⌊P.1⌋ + x + 1 by ring, show ⌊P.2⌋ + 1 + y = ⌊P.2⌋ + y + 1 by ring]

lemma active_add {w : ℤ × ℤ} (hw : height τ w = 0) (D : Bool × (ℤ × ℤ)) : Tube.Active τ T (D.1, D.2 + w) ↔ Tube.Active τ T D := by
  simp only [Tube.Active, corners_add, height_add', hw, add_zero]

/-- the tube with the origin moved to the point `w` of the end line of height 0 -/
def trans (Z : NetTube N τ T ε) (w : ℤ × ℤ) (hw : height τ w = 0) : NetTube N τ T ε where
  φ z := Z.φ (z + w)
  tau_ne := Z.tau_ne
  T_pos := Z.T_pos
  eps := Z.eps
  periodic z := by rw [show z + τ + w = z + w + τ by abel, Z.periodic]
  faces D hD := by
    have := Z.faces (D.1, D.2 + w) ((active_add hw D).mpr hD)
    rwa [corners_add] at this
  embedded P Q h1 h2 h3 h4 h := by
    have hR : ∀ P : ℝ × ℝ, heightR τ (P.1 + w.1, P.2 + w.2) = heightR τ P := fun P => by
      have : ((height τ w : ℤ) : ℝ) = 0 := by rw [hw]; simp
      simp only [height] at this
      push_cast at this
      simp only [heightR]; linarith
    rw [extend_add, extend_add] at h
    obtain ⟨k, hk⟩ := Z.embedded _ _ (by rwa [hR]) (by rwa [hR]) (by rwa [hR]) (by rwa [hR]) h
    refine ⟨k, ?_⟩
    rw [← hk]; ext <;> simp
  flat z h0 h1 := Z.flat _ (by rwa [height_add', hw, add_zero]) (by rwa [height_add', hw, add_zero])
  end0 := by
    obtain ⟨z, hz, hd⟩ := Z.end0
    exact ⟨z - w, by rw [sub_eq_add_neg, height_add', hz]; simp only [height, Prod.fst_neg, Prod.snd_neg] at hw ⊢; linarith,
      by rwa [sub_add_cancel]⟩
  end1 := by
    obtain ⟨z, hz, hd⟩ := Z.end1
    exact ⟨z - w, by rw [sub_eq_add_neg, height_add', hz]; simp only [height, Prod.fst_neg, Prod.snd_neg] at hw ⊢; linarith,
      by rwa [sub_add_cancel]⟩

variable {w : ℤ × ℤ} {hw : height τ w = 0}

lemma trans_inner (Z : NetTube N τ T ε) (v : Fin n) : (trans Z w hw).Inner v ↔ Z.Inner v := by
  constructor
  · rintro ⟨z, h0, h1, h⟩
    exact ⟨z + w, by rwa [height_add', hw, add_zero], by rwa [height_add', hw, add_zero], h⟩
  · rintro ⟨z, h0, h1, h⟩
    have : height τ (z - w) = height τ z := by simp only [height, Prod.fst_sub, Prod.snd_sub] at hw ⊢; linarith
    exact ⟨z - w, by rwa [this], by rwa [this], by simpa [trans] using h⟩

lemma trans_ends {Z : NetTube N τ T ε} {K₀ K₁ : Finset (Fin n)} (h : Z.Ends K₀ K₁) : (trans Z w hw).Ends K₀ K₁ where
  disjoint := h.disjoint
  cover v := by rw [trans_inner]; exact h.cover v
  near0 D hD z hz h0 hi := by
    rw [trans_inner] at hi
    refine h.near0 (D.1, D.2 + w) ((active_add hw D).mpr hD) (z + w) ?_ (by rwa [height_add', hw, add_zero]) hi
    rw [corners_add]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
    rcases hz with rfl | rfl | rfl <;> simp
  near1 D hD z hz h0 hi := by
    rw [trans_inner] at hi
    refine h.near1 (D.1, D.2 + w) ((active_add hw D).mpr hD) (z + w) ?_ (by rwa [height_add', hw, add_zero]) hi
    rw [corners_add]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
    rcases hz with rfl | rfl | rfl <;> simp
  beyond f hf hc := h.beyond f hf fun ⟨D, hD, hm⟩ => hc ⟨(D.1, D.2 + -w), by
    have hw' : height τ (-w) = 0 := by simp only [height, Prod.fst_neg, Prod.snd_neg] at hw ⊢; linarith
    exact (active_add hw' D).mpr hD, by
      rw [corners_add]
      simpa [trans] using hm⟩

/-- a match after moving the origin by `k` steps is a match before, with the shift changed by `k` -/
lemma CapAt.of_trans {Z : NetTube N (per a b) T ε} {K₀ : Finset (Fin n)} {X : Cap a b} {κ : ℕ → Fin n} {m k : ℤ}
    (h : CapAt (trans Z (k • unit a b) (height_unit a b k)) K₀ X κ m) : CapAt Z K₀ X κ (m + k) := by
  set w := k • unit a b with hwd
  have hh : ∀ z, height (per a b) (z - w) = height (per a b) z := fun z => by
    have := height_add_unit a b k (z - w)
    rwa [← hwd, sub_add_cancel, eq_comm] at this
  have key : ∀ (nK : ℕ) (z : ℤ × ℤ) (s : CV), Sees (trans Z w (height_unit a b k)) κ nK m (z - w) s → Sees Z κ nK (m + k) z s := by
    intro nK z s hs
    cases s with
    | K i =>
      obtain ⟨h1, h2, h3⟩ := hs
      exact ⟨h1, (hh z) ▸ h2, by simpa [trans] using h3⟩
    | L x y =>
      obtain ⟨z', h1, h2, h3⟩ := hs
      refine ⟨z' + w, ?_, by rwa [height_add', height_unit, add_zero], ?_⟩
      · rw [h1]; congr 1; rw [add_smul, ← hwd]; abel
      · rcases h3 with rfl | ⟨h4, h5, h6, h7⟩
        · left; abel
        · right
          rw [hh] at h4
          exact ⟨h4, by rwa [height_add', height_unit, add_zero], by rwa [height_add', height_unit, add_zero], by
            simpa [trans] using h7⟩
  have hlow : ∀ Δ, Low (per a b) Δ → Low (per a b) (Δ.1, Δ.2 + -w) := by
    intro Δ hΔ
    have e : ∀ z, height (per a b) (z + -w) = height (per a b) z := fun z => by rw [← sub_eq_add_neg, hh]
    simpa only [Low, corners_add, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, e] using hΔ
  have hlow' : ∀ Δ, Low (per a b) Δ → Low (per a b) (Δ.1, Δ.2 + w) := by
    intro Δ hΔ
    have e : ∀ z, height (per a b) (z + w) = height (per a b) z := fun z => by rw [height_add', height_unit, add_zero]
    simpa only [Low, corners_add, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, e] using hΔ
  have hrow : ∀ (nK : ℕ) Δ s, SeesRow (trans Z w (height_unit a b k)) κ nK m (Δ.1, Δ.2 + -w) s → SeesRow Z κ nK (m + k) Δ s := by
    intro nK Δ s hs
    unfold SeesRow at hs
    rw [corners_add] at hs
    simp only [← sub_eq_add_neg] at hs
    exact ⟨key _ _ _ hs.1, key _ _ _ hs.2.1, key _ _ _ hs.2.2⟩
  refine ⟨h.inj, h.image, h.deg, ?_, h.inside, ?_, ?_⟩
  · intro Δ hΔ
    obtain ⟨r, hr, s, hrs, hs⟩ := h.low _ (hlow Δ hΔ)
    exact ⟨r, hr, s, hrs, hrow _ Δ s hs⟩
  · intro r hr
    rcases h.rows r hr with ⟨Δ, hΔ, s, hrs, hs⟩ | h1
    · refine .inl ⟨(Δ.1, Δ.2 + w), hlow' Δ hΔ, s, hrs, hrow _ _ s ?_⟩
      simpa using hs
    · exact .inr h1
  · intro z hz
    obtain ⟨i, hi, hl, he⟩ := h.epts z hz
    refine ⟨i, hi, hl, ?_⟩
    rw [← he]
    simp only [trans, add_smul, ← hwd, add_assoc]

end Tetvol.Handoff
