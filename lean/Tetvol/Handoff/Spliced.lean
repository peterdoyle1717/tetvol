import Tetvol.Handoff.Final
import Tetvol.Handoff.Refs

/-! # The splice (spec notes/lean-spec-L8-handoff.md §10)

`splice_holds : Splice`, from `Chambers.splice`: a tight end is spliced with a copy of itself when `a + b ≤ 5`, and with the small
end of a reference net when `a + b = 6`. So `LargeGluingFrom 35` and the exact value need no hypothesis from the geometry. -/

namespace Tetvol.Handoff
open Chambers Chambers.Tube TetvolCore TetvolCore.Cover TetvolCore.Marks Tetvol.Bridge Census

variable {n n' : ℕ} {N : Chambers.Net n} {M : Chambers.Net n'} {a b T T' : ℕ} {ε ε' : ℤ}

/-- the end map of `Chambers.splice` is an `EndMap` in the sense of Handoff/Defs -/
lemma endMap_of {Z : NetTube N (per a b) T ε} {K₀ K₁ : Finset (Fin n)} {Z' : NetTube M (per a b) T' ε'} {L₀ L₁ : Finset (Fin n')}
    {e : Fin n → Fin n'} (hE : Z.Ends K₀ K₁) (hE' : Z'.Ends L₀ L₁) (h : Chambers.EndMap Z K₀ Z' L₀ e) : EndMap Z K₀ Z' L₀ e where
  inj v hv w hw he := h.inj hv hw he
  image v' := by rw [← h.image, Finset.mem_image]
  deg := h.deg
  piece z Δ hΔ hz h0 := by
    obtain ⟨k1, k2, -⟩ := h.corner Δ (hΔ.active Z.T_pos) z hz h0
    refine ⟨⟨fun hv => ?_, k2⟩, k1⟩
    rw [k1 hv, ← h.image]; exact Finset.mem_image_of_mem e hv
  folded z Δ hΔ hz h0 z' h1 h2 h3 := by
    obtain ⟨-, -, k3⟩ := h.corner Δ (hΔ.active Z.T_pos) z hz h0
    rw [eq_comm, k3 z' h1 h2 h3, eq_comm]
  faces x hx y hy z hz := by
    have he : ∀ v ∈ K₀, e v ∈ L₀ := fun v hv => by rw [← h.image]; exact Finset.mem_image_of_mem e hv
    exact (hE.srel_iff hx hy hz).symm.trans ((h.faces x y z hx hy hz).trans (hE'.srel_iff (he x hx) (he y hy) (he z hz)))

lemma twelve_refs : ∀ ab ∈ [(2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)],
    ab.2 ≤ ab.1 ∧ 3 ≤ ab.1 + ab.2 ∧ (ab.1 + ab.2 ≤ 5 ∧ endBound ab.1 ab.2 + (ab.1 + ab.2) ≤ markBound ab.1 ab.2 ∨
      ab ∈ [(3, 3), (4, 2), (5, 1), (6, 0)] ∧ endBound ab.1 ab.2 + 8 + 2 * (ab.1 + ab.2) ≤ 2 * markBound ab.1 ab.2) := by decide

/-- **The splice, for one type** -/
lemma splice_type (hab : (a, b) ∈ [(2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)])
    (h6 : N.SixNet) (Z : NetTube N (per a b) T ε) {K₀ K₁ : Finset (Fin n)} (hE : Z.Ends K₀ K₁) (hL : Z.LowEnd K₀) (hT : a + b ≤ T)
    (hK : 2 * K₀.card ≤ endBound a b) :
    ∃ (n' : ℕ) (M : Chambers.Net n') (ε' : ℤ) (Z' : NetTube M (per a b) (a + b + Nat.gcd a b) ε') (K₀' K₁' : Finset (Fin n'))
      (e : Fin n → Fin n'), M.SixNet ∧ Z'.Ends K₀' K₁' ∧ EndMap Z K₀ Z' K₀' e ∧ n' ≤ markBound a b := by
  obtain ⟨hba, h3, h⟩ := twelve_refs _ hab
  simp only at hba h3 h
  have hd : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b (by omega)
  have hdv : Nat.gcd a b ∣ a + b + Nat.gcd a b := ((Nat.gcd_dvd_left a b).add (Nat.gcd_dvd_right a b)).add dvd_rfl
  rcases h with ⟨-, hm⟩ | ⟨href, hm⟩
  · obtain ⟨m, M, W, L₀, L₁, e, -, hM, hW, hc, he, -⟩ :=
      Chambers.splice h6 h6 Z Z hE hE hL hL hba h3 hT hT (a + b + Nat.gcd a b) (by omega) hdv
    exact ⟨m, M, 1, W, L₀, L₁, e, hM, hW, endMap_of hE hW he, by omega⟩
  · obtain ⟨n₁, N₁, T₁, Z₁, J₀, J₁, h6', hT', hE', hL', hJ⟩ := hasRef _ href
    obtain ⟨m, M, W, L₀, L₁, e, -, hM, hW, hc, he, -⟩ :=
      Chambers.splice h6 h6' Z Z₁ hE hE' hL hL' hba h3 hT hT' (a + b + Nat.gcd a b) (by omega) hdv
    exact ⟨m, M, 1, W, L₀, L₁, e, hM, hW, endMap_of hE hW he, by omega⟩

/-- **The splice.** -/
theorem splice_holds : Splice := by
  intro D hD n N h6 T ε Z K₀ K₁ hE hL hT hK
  have hty := twelve_types D hD
  clear hD
  obtain ⟨a, b, D⟩ := D
  exact splice_type hty h6 Z hE hL hT hK

/-- **From 35 vertices a 6-net of circumference at most 6 is a gluing of two listed caps.** -/
theorem largeGluing {seeds : ℕ → List (List (ℕ × ℕ × ℕ))} (hcov : ∀ n, 4 ≤ n → n ≤ 33 → Covers (gen seeds) n)
    (hnet : ∀ n, 4 ≤ n → n ≤ 33 → ∀ F ∈ gen seeds n, NC.netCheckE n F = true) (hmark : MarkCert seeds) : LargeGluingFrom 35 :=
  largeGluing_of_splice hcov hnet hmark splice_holds

/-- **The exact value**, from the completeness of the seed lists and three finite computations. -/
theorem exact_sixNet_of_certs {seeds : ℕ → List (List (ℕ × ℕ × ℕ))} (hs : ∀ n, 12 ≤ n → n ≤ 34 → Seeds5Complete seeds n)
    (hfin : FiniteCert seeds 34) (hmark : MarkCert seeds) (hcap : CappedExact) {n : ℕ} (N : Chambers.Net n) (h6 : N.SixNet)
    (hc : Chambers.cDisc N ≤ 6) : ExactWitness (toT N) :=
  exact_sixNet hs hfin hmark hcap splice_holds N h6 hc

end Tetvol.Handoff
