import Chambers.Tube.Splice

/-! # Tubes in explicit nets, from a finite check (spec notes/lean-spec-L8-handoff.md §10)

`acts a b T` lists the lattice triangles that meet the open strip `0 < h < T`, one for each class modulo the period `(a, b)`.
`tubeOf`: a periodic vertex map with the stated properties on that list is a tube. The open strip embeds because, for two listed
triangles, the corners with a common image differ by one multiple of the period, or have heights adding to at most 0, or to at
least `2T`. -/

namespace Tetvol.Handoff
open Chambers Chambers.Tube

variable {n : ℕ} {N : Chambers.Net n} {a b T : ℕ} {ε : ℤ}

/-- the corners of a lattice triangle, as a list -/
def cor (Δ : Bool × (ℤ × ℤ)) : List (ℤ × ℤ) := [(corners Δ).1, (corners Δ).2.1, (corners Δ).2.2]

instance (τ : ℤ × ℤ) (T : ℕ) (Δ : Bool × (ℤ × ℤ)) : Decidable (Active τ T Δ) := by unfold Active; infer_instance

/-- the triangles that meet the open strip, with first coordinate in `[0, a)` -/
def acts (a b T : ℕ) : List (Bool × (ℤ × ℤ)) :=
  (([true, false] ×ˢ (List.range a ×ˢ List.range 24)).map fun p => (p.1, ((p.2.1 : ℤ), (p.2.2 : ℤ) - 16))).filter
    fun Δ => Active ((a : ℤ), (b : ℤ)) T Δ

/-- the translate of a triangle by `k` periods -/
def shift (a b : ℕ) (k : ℤ) (Δ : Bool × (ℤ × ℤ)) : Bool × (ℤ × ℤ) := (Δ.1, Δ.2 + k • ((a : ℤ), (b : ℤ)))

lemma cor_shift (k : ℤ) (Δ : Bool × (ℤ × ℤ)) : (corners (shift a b k Δ)).1 = (corners Δ).1 + k • ((a : ℤ), (b : ℤ)) ∧
    (corners (shift a b k Δ)).2.1 = (corners Δ).2.1 + k • ((a : ℤ), (b : ℤ)) ∧
    (corners (shift a b k Δ)).2.2 = (corners Δ).2.2 + k • ((a : ℤ), (b : ℤ)) := by
  obtain ⟨t, i, j⟩ := Δ
  cases t <;> refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;>
    simp only [shift, corners, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

lemma height_per (k : ℤ) (z : ℤ × ℤ) : height ((a : ℤ), (b : ℤ)) (z + k • ((a : ℤ), (b : ℤ))) = height ((a : ℤ), (b : ℤ)) z := by
  simp only [height, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma mem_cor_shift {k : ℤ} {Δ : Bool × (ℤ × ℤ)} {z : ℤ × ℤ} : z ∈ cor (shift a b k Δ) ↔ ∃ y ∈ cor Δ, z = y + k • ((a : ℤ), (b : ℤ)) := by
  obtain ⟨h1, h2, h3⟩ := cor_shift (a := a) (b := b) k Δ
  simp only [cor, h1, h2, h3, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

lemma active_iff_cor (τ : ℤ × ℤ) (T : ℕ) (Δ : Bool × (ℤ × ℤ)) :
    Active τ T Δ ↔ (∃ z ∈ cor Δ, height τ z < T) ∧ ∃ z ∈ cor Δ, 0 < height τ z := by
  simp only [Active, min_lt_iff, lt_max_iff, cor, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, or_assoc]

lemma active_of_mem {Δ : Bool × (ℤ × ℤ)} (h : Δ ∈ acts a b T) : Active ((a : ℤ), (b : ℤ)) T Δ := by
  simpa using (List.mem_filter.mp h).2

/-- **Every triangle that meets the open strip is a translate of a listed one.** -/
lemma exists_acts (ha : 0 < a) (ha6 : a ≤ 6) (hb : b ≤ 3) (hT : T ≤ 12) {Δ : Bool × (ℤ × ℤ)} (h : Active ((a : ℤ), (b : ℤ)) T Δ) :
    ∃ Δ₀ ∈ acts a b T, ∃ k : ℤ, Δ = shift a b k Δ₀ := by
  obtain ⟨t, i, j⟩ := Δ
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  have h0 := Int.emod_nonneg i ha'.ne'
  have h1 := Int.emod_lt_of_pos i ha'
  have h2 := Int.emod_add_mul_ediv i a
  set r := i % (a : ℤ)
  set k := i / (a : ℤ)
  have e : (t, (i, j)) = shift a b k (t, (r, j - k * b)) := by
    simp only [shift, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, sub_add_cancel, Prod.mk.injEq, true_and, and_true]
    rw [← h2]; ring
  have h' : Active ((a : ℤ), (b : ℤ)) T (t, (r, j - k * b)) := by
    rw [active_iff_cor] at h ⊢
    rw [e] at h
    obtain ⟨⟨z, hz, hz'⟩, w, hw, hw'⟩ := h
    obtain ⟨y, hy, rfl⟩ := mem_cor_shift.mp hz
    obtain ⟨x, hx, rfl⟩ := mem_cor_shift.mp hw
    rw [height_per] at hz' hw'
    exact ⟨⟨y, hy, hz'⟩, x, hx, hw'⟩
  set s := j - k * (b : ℤ)
  have hs : -16 ≤ s ∧ s < 8 := by
    have k1 := h'.1
    have k2 := h'.2
    have e1 : (b : ℤ) * r ≤ b * (a - 1) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    have e0 : 0 ≤ (b : ℤ) * r := by positivity
    have hT' : (T : ℤ) ≤ 12 := by exact_mod_cast hT
    have hb' : (b : ℤ) ≤ 3 := by exact_mod_cast hb
    have hb0 : (0 : ℤ) ≤ b := by positivity
    constructor
    · by_contra hc
      have e2 : (a : ℤ) * s ≤ a * (-17) := mul_le_mul_of_nonneg_left (by omega) ha'.le
      cases t <;> simp only [corners, height, min_lt_iff] at k1 <;> rcases k1 with (k | k) | k <;> nlinarith
    · by_contra hc
      have e2 : (a : ℤ) * 8 ≤ a * s := mul_le_mul_of_nonneg_left (by omega) ha'.le
      have e3 : (b : ℤ) * (a - 1) ≤ 3 * a := by nlinarith
      cases t <;> simp only [corners, height, lt_max_iff] at k2 <;> rcases k2 with (k | k) | k <;> nlinarith
  refine ⟨(t, (r, s)), List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(t, r.toNat, (s + 16).toNat), ?_, ?_⟩, by simpa using h'⟩, k, e⟩
  · simp only [List.mem_product, List.mem_cons, List.not_mem_nil, or_false, List.mem_range]
    exact ⟨by cases t <;> simp, by omega, by omega⟩
  · simp only [Prod.mk.injEq, true_and]; omega

/-! ## The open strip embeds -/

/-- every point lies in a lattice triangle, and `extend` is read there -/
lemma exists_bary (P : ℝ × ℝ) : ∃ (Δ : Bool × (ℤ × ℤ)) (u v w : ℝ), 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧
    P.1 = u * (corners Δ).1.1 + v * (corners Δ).2.1.1 + w * (corners Δ).2.2.1 ∧
    P.2 = u * (corners Δ).1.2 + v * (corners Δ).2.1.2 + w * (corners Δ).2.2.2 ∧
    ∀ φ : ℤ × ℤ → Fin n, extend φ P = Pi.single (φ (corners Δ).1) u + Pi.single (φ (corners Δ).2.1) v + Pi.single (φ (corners Δ).2.2) w := by
  obtain ⟨p, q⟩ := P
  have h1 := Int.floor_le p
  have h2 := Int.lt_floor_add_one p
  have h3 := Int.floor_le q
  have h4 := Int.lt_floor_add_one q
  by_cases h : p - ⌊p⌋ + (q - ⌊q⌋) ≤ 1
  · refine ⟨(true, (⌊p⌋, ⌊q⌋)), 1 - (p - ⌊p⌋) - (q - ⌊q⌋), p - ⌊p⌋, q - ⌊q⌋, by linarith, by linarith, by linarith, by ring, ?_, ?_, fun φ => ?_⟩
    · simp only [corners]; push_cast; ring
    · simp only [corners]; push_cast; ring
    · simp only [extend, corners]; rw [if_pos h]
  · refine ⟨(false, (⌊p⌋, ⌊q⌋)), 1 - (q - ⌊q⌋), p - ⌊p⌋ + (q - ⌊q⌋) - 1, 1 - (p - ⌊p⌋), by linarith, by linarith, by linarith, by ring, ?_, ?_,
      fun φ => ?_⟩
    · simp only [corners]; push_cast; ring
    · simp only [corners]; push_cast; ring
    · simp only [extend, corners]; rw [if_neg h]; abel

/-- **Comparing weighted sums.** Two weighted triples with one image, the first with three different vertices: if `p ≤ q` at corners
with a common image, the weighted sum of `p` over the first is at most that of `q` over the second. -/
lemma sum_le {z₁ z₂ z₃ y₁ y₂ y₃ : ℤ × ℤ} {φ ψ : ℤ × ℤ → Fin n} {u v w u' v' w' : ℝ} (hu' : 0 ≤ u') (hv' : 0 ≤ v') (hw' : 0 ≤ w')
    (he : (Pi.single (φ z₁) u + Pi.single (φ z₂) v + Pi.single (φ z₃) w : Fin n → ℝ) =
      Pi.single (ψ y₁) u' + Pi.single (ψ y₂) v' + Pi.single (ψ y₃) w')
    (d₁ : φ z₁ ≠ φ z₂) (d₂ : φ z₂ ≠ φ z₃) (d₃ : φ z₃ ≠ φ z₁) (p q : ℤ × ℤ → ℝ)
    (h : ∀ z ∈ [z₁, z₂, z₃], ∀ y ∈ [y₁, y₂, y₃], φ z = ψ y → p z ≤ q y) :
    u * p z₁ + v * p z₂ + w * p z₃ ≤ u' * q y₁ + v' * q y₂ + w' * q y₃ := by
  let m := min (min (q y₁) (q y₂)) (q y₃)
  let G : Fin n → ℝ := fun x => if x = φ z₁ then p z₁ else if x = φ z₂ then p z₂ else if x = φ z₃ then p z₃ else m
  have g1 : G (φ z₁) = p z₁ := if_pos rfl
  have g2 : G (φ z₂) = p z₂ := by simp only [G]; rw [if_neg d₁.symm, if_pos trivial]
  have g3 : G (φ z₃) = p z₃ := by simp only [G]; rw [if_neg d₃, if_neg d₂.symm, if_pos trivial]
  have g : ∀ y ∈ [y₁, y₂, y₃], G (ψ y) ≤ q y := fun y hy => by
    have hm : m ≤ q y := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · exact min_le_right _ _
    simp only [G]
    split_ifs with k1 k2 k3
    · exact h z₁ (by simp) y hy k1.symm
    · exact h z₂ (by simp) y hy k2.symm
    · exact h z₃ (by simp) y hy k3.symm
    · exact hm
  have s : ∀ (x₁ x₂ x₃ : Fin n) (α β γ : ℝ), ∑ x, G x * (Pi.single x₁ α + Pi.single x₂ β + Pi.single x₃ γ : Fin n → ℝ) x =
      α * G x₁ + β * G x₂ + γ * G x₃ := fun x₁ x₂ x₃ α β γ => by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    ring
  have e := s (φ z₁) (φ z₂) (φ z₃) u v w
  rw [he, s, g1, g2, g3] at e
  rw [← e]
  have k1 := mul_le_mul_of_nonneg_left (g y₁ (by simp)) hu'
  have k2 := mul_le_mul_of_nonneg_left (g y₂ (by simp)) hv'
  have k3 := mul_le_mul_of_nonneg_left (g y₃ (by simp)) hw'
  linarith

/-- what is checked for two triangles: the corners with a common image differ by one multiple of the period, or lie together at or below
the lower end line, or at or above the upper one -/
def Apart (a b T : ℕ) (φ : ℤ × ℤ → Fin n) (Δ Δ' : Bool × (ℤ × ℤ)) : Prop :=
  (∃ k ∈ [(-1 : ℤ), 0, 1], ∀ z ∈ cor Δ, ∀ y ∈ cor Δ', φ z = φ y → z = y + k • ((a : ℤ), (b : ℤ))) ∨
    (∀ z ∈ cor Δ, ∀ y ∈ cor Δ', φ z = φ y → height ((a : ℤ), (b : ℤ)) z + height ((a : ℤ), (b : ℤ)) y ≤ 0) ∨
    ∀ z ∈ cor Δ, ∀ y ∈ cor Δ', φ z = φ y → 2 * (T : ℤ) ≤ height ((a : ℤ), (b : ℤ)) z + height ((a : ℤ), (b : ℤ)) y

instance (φ : ℤ × ℤ → Fin n) (Δ Δ' : Bool × (ℤ × ℤ)) : Decidable (Apart a b T φ Δ Δ') := by unfold Apart; infer_instance

lemma heightR_bary {Δ : Bool × (ℤ × ℤ)} {P : ℝ × ℝ} {u v w : ℝ}
    (h1 : P.1 = u * (corners Δ).1.1 + v * (corners Δ).2.1.1 + w * (corners Δ).2.2.1)
    (h2 : P.2 = u * (corners Δ).1.2 + v * (corners Δ).2.1.2 + w * (corners Δ).2.2.2) (τ : ℤ × ℤ) :
    heightR τ P = u * height τ (corners Δ).1 + v * height τ (corners Δ).2.1 + w * height τ (corners Δ).2.2 := by
  simp only [heightR, h1, h2, height]; push_cast; ring

/-- a triangle with a point in the open strip is active -/
lemma active_of_bary {Δ : Bool × (ℤ × ℤ)} {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : u + v + w = 1) {τ : ℤ × ℤ}
    (h0 : 0 < u * height τ (corners Δ).1 + v * height τ (corners Δ).2.1 + w * height τ (corners Δ).2.2)
    (h1 : u * height τ (corners Δ).1 + v * height τ (corners Δ).2.1 + w * height τ (corners Δ).2.2 < T) : Active τ T Δ := by
  rw [active_iff_cor]
  simp only [cor, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  constructor
  · by_contra hc
    push Not at hc
    obtain ⟨k1, k2, k3⟩ := hc
    have k1 : (T : ℝ) ≤ height τ (corners Δ).1 := by exact_mod_cast k1
    have k2 : (T : ℝ) ≤ height τ (corners Δ).2.1 := by exact_mod_cast k2
    have k3 : (T : ℝ) ≤ height τ (corners Δ).2.2 := by exact_mod_cast k3
    have e1 := mul_le_mul_of_nonneg_left k1 hu
    have e2 := mul_le_mul_of_nonneg_left k2 hv
    have e3 := mul_le_mul_of_nonneg_left k3 hw
    have : u * T + v * T + w * T = (T : ℝ) := by rw [← add_mul, ← add_mul, hs, one_mul]
    linarith
  · by_contra hc
    push Not at hc
    obtain ⟨k1, k2, k3⟩ := hc
    have k1 : (height τ (corners Δ).1 : ℝ) ≤ 0 := by exact_mod_cast k1
    have k2 : (height τ (corners Δ).2.1 : ℝ) ≤ 0 := by exact_mod_cast k2
    have k3 : (height τ (corners Δ).2.2 : ℝ) ≤ 0 := by exact_mod_cast k3
    have e1 := mul_nonpos_of_nonneg_of_nonpos hu k1
    have e2 := mul_nonpos_of_nonneg_of_nonpos hv k2
    have e3 := mul_nonpos_of_nonneg_of_nonpos hw k3
    linarith

/-- `Apart` up to translation, and the open strip embeds -/
lemma embedded_of_apart (ha : 0 < a) (ha6 : a ≤ 6) (hb : b ≤ 3) (hT : T ≤ 12) {φ : ℤ × ℤ → Fin n}
    (per : ∀ z (k : ℤ), φ (z + k • ((a : ℤ), (b : ℤ))) = φ z)
    (dist : ∀ Δ ∈ acts a b T, φ (corners Δ).1 ≠ φ (corners Δ).2.1 ∧ φ (corners Δ).2.1 ≠ φ (corners Δ).2.2 ∧ φ (corners Δ).2.2 ≠ φ (corners Δ).1)
    (apart : ∀ Δ ∈ acts a b T, ∀ Δ' ∈ acts a b T, Apart a b T φ Δ Δ') (P Q : ℝ × ℝ)
    (hP0 : 0 < heightR ((a : ℤ), (b : ℤ)) P) (hP1 : heightR ((a : ℤ), (b : ℤ)) P < T) (hQ0 : 0 < heightR ((a : ℤ), (b : ℤ)) Q)
    (hQ1 : heightR ((a : ℤ), (b : ℤ)) Q < T) (he : extend φ P = extend φ Q) :
    ∃ k : ℤ, P - Q = (((k * (a : ℤ) : ℤ) : ℝ), ((k * (b : ℤ) : ℤ) : ℝ)) := by
  obtain ⟨Δ, u, v, w, hu, hv, hw, hs, p1, p2, pe⟩ := exists_bary (n := n) P
  obtain ⟨Δ', u', v', w', hu', hv', hw', hs', q1, q2, qe⟩ := exists_bary (n := n) Q
  have hp := heightR_bary p1 p2 ((a : ℤ), (b : ℤ))
  have hq := heightR_bary q1 q2 ((a : ℤ), (b : ℤ))
  rw [hp] at hP0 hP1
  rw [hq] at hQ0 hQ1
  obtain ⟨Δ₀, hΔ₀, k, rfl⟩ := exists_acts ha ha6 hb hT (active_of_bary hu hv hw hs hP0 hP1)
  obtain ⟨Δ₁, hΔ₁, l, rfl⟩ := exists_acts ha ha6 hb hT (active_of_bary hu' hv' hw' hs' hQ0 hQ1)
  obtain ⟨c1, c2, c3⟩ := cor_shift (a := a) (b := b) k Δ₀
  obtain ⟨d1, d2, d3⟩ := cor_shift (a := a) (b := b) l Δ₁
  rw [pe φ, qe φ] at he
  simp only [c1, c2, c3, d1, d2, d3, per] at he
  simp only [c1, c2, c3, height_per] at hP0 hP1
  simp only [d1, d2, d3, height_per] at hQ0 hQ1
  obtain ⟨n1, n2, n3⟩ := dist Δ₀ hΔ₀
  have key := sum_le hu' hv' hw' he n1 n2 n3
  rcases apart Δ₀ hΔ₀ Δ₁ hΔ₁ with ⟨r, -, h⟩ | h | h
  · refine ⟨r + k - l, ?_⟩
    have f1 := key (fun z => z.1) (fun y => y.1 + r * a) fun z hz y hy e => by
      rw [h z hz y hy e]; simp
    have f2 := key (fun z => -z.1) (fun y => -(y.1 + r * a)) fun z hz y hy e => by
      rw [h z hz y hy e]; simp
    have f3 := key (fun z => z.2) (fun y => y.2 + r * b) fun z hz y hy e => by
      rw [h z hz y hy e]; simp
    have f4 := key (fun z => -z.2) (fun y => -(y.2 + r * b)) fun z hz y hy e => by
      rw [h z hz y hy e]; simp
    simp only [c1, c2, c3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at p1 p2
    simp only [d1, d2, d3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at q1 q2
    have w1 : w = 1 - u - v := by linarith
    have w2 : w' = 1 - u' - v' := by linarith
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sub, p1, q1]
      push_cast
      subst w1 w2
      linarith
    · simp only [Prod.snd_sub, p2, q2]
      push_cast
      subst w1 w2
      linarith
  · exfalso
    have f := key (fun z => (height ((a : ℤ), (b : ℤ)) z : ℝ)) (fun y => -(height ((a : ℤ), (b : ℤ)) y : ℝ)) fun z hz y hy e => by
      have := h z hz y hy e
      have : (height ((a : ℤ), (b : ℤ)) z : ℝ) + height ((a : ℤ), (b : ℤ)) y ≤ 0 := by exact_mod_cast this
      linarith
    linarith
  · exfalso
    have f := key (fun z => -(height ((a : ℤ), (b : ℤ)) z : ℝ)) (fun y => height ((a : ℤ), (b : ℤ)) y - 2 * (T : ℝ)) fun z hz y hy e => by
      have := h z hz y hy e
      have : 2 * (T : ℝ) ≤ (height ((a : ℤ), (b : ℤ)) z : ℝ) + height ((a : ℤ), (b : ℤ)) y := by exact_mod_cast this
      linarith
    have : (u' + v' + w') * (2 * (T : ℝ)) = 2 * T := by rw [hs', one_mul]
    linarith

/-! ## The tube and its ends -/

/-- **The finite check** for a tube of period `(a, b)`, length `T` and sign 1, with end pieces `K₀`, `K₁`, the lower one tight -/
structure TubeCheck (N : Chambers.Net n) (a b T : ℕ) (φ : ℤ × ℤ → Fin n) (K₀ K₁ : Finset (Fin n)) : Prop where
  faces : ∀ Δ ∈ acts a b T, ∃ f ∈ N.faces, faceMatch (φ (corners Δ).1, φ (corners Δ).2.1, φ (corners Δ).2.2) f = 1
  apart : ∀ Δ ∈ acts a b T, ∀ Δ' ∈ acts a b T, Apart a b T φ Δ Δ'
  flat : ∀ Δ ∈ acts a b T, ∀ z ∈ cor Δ, 0 < height ((a : ℤ), (b : ℤ)) z → height ((a : ℤ), (b : ℤ)) z < T → (linkOf N.faces (φ z)).length = 6
  end0 : ∃ Δ ∈ acts a b T, ∃ z ∈ cor Δ, height ((a : ℤ), (b : ℤ)) z = 0 ∧ (linkOf N.faces (φ z)).length ≠ 6
  end1 : ∃ Δ ∈ acts a b T, ∃ z ∈ cor Δ, height ((a : ℤ), (b : ℤ)) z = T ∧ (linkOf N.faces (φ z)).length ≠ 6
  disjoint : Disjoint K₀ K₁
  cover : ∀ v, (v ∈ K₀ ∨ v ∈ K₁) ↔ ¬ ∃ Δ ∈ acts a b T, ∃ z ∈ cor Δ, 0 < height ((a : ℤ), (b : ℤ)) z ∧ height ((a : ℤ), (b : ℤ)) z < T ∧ φ z = v
  near0 : ∀ Δ ∈ acts a b T, ∀ z ∈ cor Δ, height ((a : ℤ), (b : ℤ)) z ≤ 0 → φ z ∉ K₁
  near1 : ∀ Δ ∈ acts a b T, ∀ z ∈ cor Δ, (T : ℤ) ≤ height ((a : ℤ), (b : ℤ)) z → φ z ∉ K₀
  beyond : ∀ f ∈ N.faces, (∃ Δ ∈ acts a b T, faceMatch (φ (corners Δ).1, φ (corners Δ).2.1, φ (corners Δ).2.2) f ≠ 0) ∨ f.verts ⊆ K₀ ∨ f.verts ⊆ K₁
  fold : ∀ Δ ∈ acts a b T, ∀ Δ' ∈ acts a b T, (∃ z ∈ cor Δ, height ((a : ℤ), (b : ℤ)) z ≤ 0) → ∀ f ∈ N.faces,
    faceMatch (φ (corners Δ).1, φ (corners Δ).2.1, φ (corners Δ).2.2) f = 1 → faceMatch (φ (corners Δ').1, φ (corners Δ').2.1, φ (corners Δ').2.2) f = 1 →
    Δ = Δ' ∨ ∀ z ∈ cor Δ, ∀ y ∈ cor Δ', φ z = φ y → height ((a : ℤ), (b : ℤ)) z + height ((a : ℤ), (b : ℤ)) y ≤ 0
  deficit : ∑ v ∈ K₀, N.deficit v = 6

lemma map_per_mul {φ : ℤ × ℤ → Fin n} {τ : ℤ × ℤ} (per : ∀ z, φ (z + τ) = φ z) (z : ℤ × ℤ) (k : ℤ) : φ (z + k • τ) = φ z := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [add_smul, one_smul, ← add_assoc, per, ih]
  | pred k ih => rw [← ih, ← per (z + (-(k : ℤ) - 1) • τ)]; congr 1; rw [sub_smul, one_smul]; abel

/-- **A checked vertex map is a tube with a tight lower end.** -/
theorem TubeCheck.exists_tube {φ : ℤ × ℤ → Fin n} {K₀ K₁ : Finset (Fin n)} (C : TubeCheck N a b T φ K₀ K₁) (ha : 0 < a) (ha6 : a ≤ 6)
    (hb : b ≤ 3) (hT0 : 0 < T) (hT : T ≤ 12) (per : ∀ z, φ (z + ((a : ℤ), (b : ℤ))) = φ z) :
    ∃ Z : NetTube N ((a : ℤ), (b : ℤ)) T 1, Z.Ends K₀ K₁ ∧ Z.LowEnd K₀ := by
  have per' := map_per_mul per
  have ex : ∀ {Δ}, Active ((a : ℤ), (b : ℤ)) T Δ → ∃ Δ₀ ∈ acts a b T, ∃ k : ℤ, Δ = shift a b k Δ₀ := fun h => exists_acts ha ha6 hb hT h
  have tri : ∀ k Δ, (φ (corners (shift a b k Δ)).1, φ (corners (shift a b k Δ)).2.1, φ (corners (shift a b k Δ)).2.2) =
      (φ (corners Δ).1, φ (corners Δ).2.1, φ (corners Δ).2.2) := fun k Δ => by
    obtain ⟨c1, c2, c3⟩ := cor_shift (a := a) (b := b) k Δ
    rw [c1, c2, c3, per', per', per']
  have corner : ∀ {Δ}, Active ((a : ℤ), (b : ℤ)) T Δ → ∀ z ∈ cor Δ, ∃ Δ₀ ∈ acts a b T, ∃ y ∈ cor Δ₀, φ z = φ y ∧
      height ((a : ℤ), (b : ℤ)) z = height ((a : ℤ), (b : ℤ)) y := fun h z hz => by
    obtain ⟨Δ₀, h₀, k, rfl⟩ := ex h
    obtain ⟨y, hy, rfl⟩ := mem_cor_shift.mp hz
    exact ⟨Δ₀, h₀, y, hy, per' _ _, height_per _ _⟩
  have inner : ∀ z, 0 < height ((a : ℤ), (b : ℤ)) z → height ((a : ℤ), (b : ℤ)) z < T → ∃ Δ₀ ∈ acts a b T, ∃ y ∈ cor Δ₀, φ z = φ y ∧
      height ((a : ℤ), (b : ℤ)) z = height ((a : ℤ), (b : ℤ)) y := fun z h0 h1 => by
    have hz : z ∈ cor (true, z) := by simp [cor, corners]
    exact corner ((active_iff_cor _ _ _).mpr ⟨⟨z, hz, h1⟩, z, hz, h0⟩) z hz
  have dist : ∀ Δ ∈ acts a b T, φ (corners Δ).1 ≠ φ (corners Δ).2.1 ∧ φ (corners Δ).2.1 ≠ φ (corners Δ).2.2 ∧ φ (corners Δ).2.2 ≠ φ (corners Δ).1 :=
    fun Δ h => by
      obtain ⟨f, hf, hm⟩ := C.faces Δ h
      obtain ⟨d1, d2, d3⟩ := N.distinct f hf
      simp only [faceMatch] at hm
      split_ifs at hm with h1 h2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h1
        rcases h1 with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;> rw [e1, e2, e3]
        · exact ⟨d1, d2, d3⟩
        · exact ⟨d2, d3, d1⟩
        · exact ⟨d3, d1, d2⟩
      all_goals exact absurd hm (by decide)
  let Z : NetTube N ((a : ℤ), (b : ℤ)) T 1 :=
    { φ := φ
      tau_ne := fun h => by have := congrArg Prod.fst h; simp at this; omega
      T_pos := hT0
      eps := .inl rfl
      periodic := per
      faces := fun Δ h => by
        obtain ⟨Δ₀, h₀, k, rfl⟩ := ex h
        rw [tri]; exact C.faces Δ₀ h₀
      embedded := fun P Q h1 h2 h3 h4 he => embedded_of_apart ha ha6 hb hT per' dist C.apart P Q h1 h2 h3 h4 he
      flat := fun z h0 h1 => by
        obtain ⟨Δ₀, h₀, y, hy, e1, e2⟩ := inner z h0 h1
        rw [e1]; exact C.flat Δ₀ h₀ y hy (e2 ▸ h0) (e2 ▸ h1)
      end0 := by obtain ⟨Δ, -, z, -, h⟩ := C.end0; exact ⟨z, h⟩
      end1 := by obtain ⟨Δ, -, z, -, h⟩ := C.end1; exact ⟨z, h⟩ }
  have hin : ∀ v, Z.Inner v ↔ ∃ Δ ∈ acts a b T, ∃ z ∈ cor Δ, 0 < height ((a : ℤ), (b : ℤ)) z ∧ height ((a : ℤ), (b : ℤ)) z < T ∧ φ z = v := fun v => by
    constructor
    · rintro ⟨z, h0, h1, rfl⟩
      obtain ⟨Δ₀, h₀, y, hy, e1, e2⟩ := inner z h0 h1
      exact ⟨Δ₀, h₀, y, hy, e2 ▸ h0, e2 ▸ h1, e1.symm⟩
    · rintro ⟨Δ, -, z, -, h0, h1, rfl⟩
      exact ⟨z, h0, h1, rfl⟩
  refine ⟨Z, ⟨C.disjoint, fun v => by rw [hin]; exact C.cover v, ?_, ?_, ?_⟩, ?_, C.deficit⟩
  · intro Δ hΔ z hz h0 hni
    obtain ⟨Δ₀, h₀, y, hy, e1, e2⟩ := corner hΔ z hz
    rw [hin, ← C.cover] at hni
    exact hni.resolve_right fun h => C.near0 Δ₀ h₀ y hy (e2 ▸ h0) (e1 ▸ h)
  · intro Δ hΔ z hz h0 hni
    obtain ⟨Δ₀, h₀, y, hy, e1, e2⟩ := corner hΔ z hz
    rw [hin, ← C.cover] at hni
    exact hni.resolve_left fun h => C.near1 Δ₀ h₀ y hy (e2 ▸ h0) (e1 ▸ h)
  · intro f hf hc
    refine (C.beyond f hf).resolve_left ?_
    rintro ⟨Δ, hΔ, h⟩
    exact hc ⟨Δ, active_of_mem hΔ, h⟩
  · rintro Δ Δ' hΔ hΔ' ⟨z, hz, hz0⟩ f hf hm hm'
    obtain ⟨Δ₀, h₀, k, rfl⟩ := ex hΔ
    obtain ⟨Δ₁, h₁, l, rfl⟩ := ex hΔ'
    change faceMatch (φ _, φ _, φ _) f = 1 at hm hm'
    rw [tri] at hm hm'
    obtain ⟨y, hy, rfl⟩ := mem_cor_shift.mp (show z ∈ cor _ from hz)
    rw [height_per] at hz0
    rcases C.fold Δ₀ h₀ Δ₁ h₁ ⟨y, hy, hz0⟩ f hf hm hm' with rfl | h
    · refine .inl ⟨rfl, k - l, ?_⟩
      simp only [shift, sub_smul]; abel
    · refine .inr fun z hz z' hz' e => ?_
      obtain ⟨x, hx, rfl⟩ := mem_cor_shift.mp (show z ∈ cor _ from hz)
      obtain ⟨x', hx', rfl⟩ := mem_cor_shift.mp (show z' ∈ cor _ from hz')
      rw [height_per, height_per]
      change φ _ = φ _ at e
      rw [per', per'] at e
      exact h x hx x' hx' e

end Tetvol.Handoff
