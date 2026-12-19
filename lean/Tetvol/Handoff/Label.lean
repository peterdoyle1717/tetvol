import Tetvol.Handoff.Accept
import Tetvol.Handoff.Listed

/-! # The numbering of the open tube in `glue` (spec notes/lean-spec-L8-handoff.md §3, S2)

`tid a b n₀ z L` numbers the reduced lattice points of height `L`, `0 < L < T`, from `n₀` on: `tid_ge`, `tid_lt`, `tid_inj`.
`mem_latFaces`: the lattice faces of `glue` are those of all lattice triangles with every corner strictly inside. -/

namespace Tetvol.Handoff
open Chambers Chambers.Tube TetvolCore TetvolCore.Marks Tetvol.Bridge

variable {a b T : ℕ}

lemma reduced_iff (hab : 0 < a + b) {z : ℤ × ℤ} (hz : reduceMod a b z = z) : 0 ≤ z.1 + z.2 ∧ z.1 + z.2 < (a : ℤ) + b := by
  obtain ⟨x, y⟩ := z
  have hc : (0 : ℤ) < (a : ℤ) + b := by exact_mod_cast hab
  have hk : (x + y) / ((a : ℤ) + b) = 0 := by
    simp only [reduceMod, Prod.mk.injEq] at hz
    have h3 : (x + y) / ((a : ℤ) + b) * ((a : ℤ) + b) = 0 := by linarith [hz.1, hz.2]
    exact (mul_eq_zero.mp h3).resolve_right hc.ne'
  show 0 ≤ x + y ∧ x + y < (a : ℤ) + b
  constructor
  · by_contra h
    have := Int.ediv_neg_of_neg_of_pos (not_le.mp h) hc
    omega
  · have := Int.lt_ediv_add_one_mul_self (x + y) hc
    rw [hk] at this
    linarith

/-- the number of a reduced point, written out: `L = d ℓ`, `c = d g` -/
lemma tid_eq (hab : 0 < a + b) {n₀ : ℕ} {z : ℤ × ℤ} (hz : reduceMod a b z = z) (h0 : 0 < level a b z) :
    ∃ ℓ q r : ℤ, level a b z = Nat.gcd a b * ℓ ∧ 1 ≤ ℓ ∧ 0 ≤ q ∧ q < Nat.gcd a b ∧ 0 ≤ r ∧ r < ((a / Nat.gcd a b : ℕ) : ℤ) + (b / Nat.gcd a b : ℕ) ∧
      z.1 + z.2 = q * (((a / Nat.gcd a b : ℕ) : ℤ) + (b / Nat.gcd a b : ℕ)) + r ∧
      (tid a b n₀ z (level a b z) : ℤ) = n₀ + (ℓ - 1) * Nat.gcd a b + q := by
  have hd : 0 < Nat.gcd a b := gcd_pos' hab
  set d := Nat.gcd a b with hdef
  have ha : ((a / d : ℕ) : ℤ) * d = a := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hb : ((b / d : ℕ) : ℤ) * d = b := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  set a' : ℤ := ((a / d : ℕ) : ℤ)
  set b' : ℤ := ((b / d : ℕ) : ℤ)
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hc : (0 : ℤ) < (a : ℤ) + b := by exact_mod_cast hab
  have hg : 0 < a' + b' := by
    by_contra h
    have : (a' + b') * d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hd'.le
    nlinarith
  obtain ⟨s0, s1⟩ := reduced_iff hab hz
  have hL : level a b z = d * (b' * z.1 - a' * z.2) := by
    simp only [level]; rw [← ha, ← hb]; ring
  have hℓ : 1 ≤ b' * z.1 - a' * z.2 := by
    rw [hL] at h0
    have := (mul_pos_iff_of_pos_left hd').mp h0
    omega
  have hcd : ((a : ℤ) + b) / d = a' + b' := by
    rw [← ha, ← hb, ← add_mul]; exact Int.mul_ediv_cancel _ hd'.ne'
  have hq0 : 0 ≤ (z.1 + z.2) / (a' + b') := Int.ediv_nonneg s0 hg.le
  refine ⟨b' * z.1 - a' * z.2, (z.1 + z.2) / (a' + b'), (z.1 + z.2) % (a' + b'), hL, hℓ, hq0, ?_, Int.emod_nonneg _ hg.ne',
    Int.emod_lt_of_pos _ hg, ?_, ?_⟩
  · rw [Int.ediv_lt_iff_lt_mul hg]
    calc z.1 + z.2 < (a : ℤ) + b := s1
      _ = d * (a' + b') := by rw [← ha, ← hb]; ring
  · have := Int.ediv_mul_add_emod (z.1 + z.2) (a' + b'); linarith
  · simp only [tid]
    rw [← hdef, hcd, hL, Int.mul_ediv_cancel_left _ hd'.ne']
    rw [add_assoc]
    refine (Int.toNat_of_nonneg ?_).trans (by ring)
    have : 0 ≤ (b' * z.1 - a' * z.2 - 1) * (d : ℤ) := mul_nonneg (by omega) hd'.le
    have : (0 : ℤ) ≤ n₀ := by positivity
    omega

lemma tid_ge (hab : 0 < a + b) {n₀ : ℕ} {z : ℤ × ℤ} (hz : reduceMod a b z = z) (h0 : 0 < level a b z) :
    n₀ ≤ tid a b n₀ z (level a b z) := by
  obtain ⟨ℓ, q, r, -, h1, h2, -, -, -, -, h3⟩ := tid_eq (n₀ := n₀) hab hz h0
  have : 0 ≤ (ℓ - 1) * (Nat.gcd a b : ℤ) := mul_nonneg (by omega) (by positivity)
  omega

lemma tid_lt (hab : 0 < a + b) {n₀ : ℕ} {z : ℤ × ℤ} (hz : reduceMod a b z = z) (h0 : 0 < level a b z) {t : ℕ}
    (hT : T = Nat.gcd a b * t) (h1 : level a b z < T) : tid a b n₀ z (level a b z) < n₀ + (t - 1) * Nat.gcd a b := by
  obtain ⟨ℓ, q, r, hL, k1, k2, k3, -, -, -, h3⟩ := tid_eq (n₀ := n₀) hab hz h0
  have hd : (0 : ℤ) < Nat.gcd a b := by exact_mod_cast gcd_pos' hab
  have hℓ : ℓ < t := by
    rw [hL, hT] at h1
    push_cast at h1
    exact lt_of_mul_lt_mul_left h1 hd.le
  have e : (((t - 1 : ℕ) : ℤ)) = t - 1 := by omega
  have h4 : (tid a b n₀ z (level a b z) : ℤ) < n₀ + ((t - 1 : ℕ) : ℤ) * Nat.gcd a b := by
    rw [h3, e]
    have : ℓ * (Nat.gcd a b : ℤ) ≤ (t - 1) * Nat.gcd a b := mul_le_mul_of_nonneg_right (by omega) hd.le
    nlinarith
  exact_mod_cast h4

lemma tid_inj (hab : 0 < a + b) {n₀ : ℕ} {z z' : ℤ × ℤ} (hz : reduceMod a b z = z) (h0 : 0 < level a b z)
    (hz' : reduceMod a b z' = z') (h0' : 0 < level a b z') (h : tid a b n₀ z (level a b z) = tid a b n₀ z' (level a b z')) :
    z = z' := by
  obtain ⟨ℓ, q, r, hL, k1, k2, k3, k4, k5, k6, h3⟩ := tid_eq (n₀ := n₀) hab hz h0
  obtain ⟨ℓ', q', r', hL', k1', k2', k3', k4', k5', k6', h3'⟩ := tid_eq (n₀ := n₀) hab hz' h0'
  have hd : 0 < Nat.gcd a b := gcd_pos' hab
  have hco := Nat.coprime_div_gcd_div_gcd hd
  have ha : ((a / Nat.gcd a b : ℕ) : ℤ) * Nat.gcd a b = a := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hb : ((b / Nat.gcd a b : ℕ) : ℤ) * Nat.gcd a b = b := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hcoz : IsCoprime ((a / Nat.gcd a b : ℕ) : ℤ) ((b / Nat.gcd a b : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hco
  have hd' : (0 : ℤ) < Nat.gcd a b := by exact_mod_cast hd
  rw [h] at h3
  set d : ℤ := (Nat.gcd a b : ℤ)
  set a' : ℤ := ((a / Nat.gcd a b : ℕ) : ℤ)
  set b' : ℤ := ((b / Nat.gcd a b : ℕ) : ℤ)
  -- the quotients agree
  have e1 : (ℓ - 1) * d + q = (ℓ' - 1) * d + q' := by omega
  have e2 : ℓ = ℓ' := by
    have h1 : ((ℓ - 1) * d + q) / d = ℓ - 1 := by
      rw [add_comm, Int.add_mul_ediv_right _ _ hd'.ne', Int.ediv_eq_zero_of_lt k2 k3, zero_add]
    have h2 : ((ℓ' - 1) * d + q') / d = ℓ' - 1 := by
      rw [add_comm, Int.add_mul_ediv_right _ _ hd'.ne', Int.ediv_eq_zero_of_lt k2' k3', zero_add]
    rw [e1, h2] at h1
    omega
  subst e2
  have e3 : q = q' := by omega
  subst e3
  -- so do the remainders
  have l1 : b' * z.1 - a' * z.2 = ℓ := by
    have : d * (b' * z.1 - a' * z.2) = d * ℓ := by rw [← hL]; simp only [level]; rw [← ha, ← hb]; ring
    exact mul_left_cancel₀ hd'.ne' this
  have l2 : b' * z'.1 - a' * z'.2 = ℓ := by
    have : d * (b' * z'.1 - a' * z'.2) = d * ℓ := by rw [← hL']; simp only [level]; rw [← ha, ← hb]; ring
    exact mul_left_cancel₀ hd'.ne' this
  have hg : 0 < a' + b' := by omega
  have hdvd : a' + b' ∣ r - r' := by
    have hco2 : IsCoprime (a' + b') b' := by
      obtain ⟨u, v, huv⟩ := hcoz
      exact ⟨u, v - u, by linear_combination huv⟩
    refine hco2.dvd_of_dvd_mul_left ⟨z.2 - z'.2, ?_⟩
    have : r - r' = (z.1 + z.2) - (z'.1 + z'.2) := by rw [k6, k6']; ring
    rw [this]; linear_combination l1 - l2
  have e4 : r = r' := by
    obtain ⟨k, hk⟩ := hdvd
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have : (a' + b') * k ≤ (a' + b') * (-1) := mul_le_mul_of_nonneg_left (by omega) hg.le
        omega
      · have : (a' + b') * 1 ≤ (a' + b') * k := mul_le_mul_of_nonneg_left (by omega) hg.le
        omega
    rw [hk0] at hk; omega
  have s : z.1 + z.2 = z'.1 + z'.2 := by rw [k6, k6', e4]
  have y : (a' + b') * (z.2 - z'.2) = 0 := by linear_combination b' * s - l1 + l2
  have y' := (mul_eq_zero.mp y).resolve_left hg.ne'
  exact Prod.ext (by omega) (by omega)

/-! ## The lattice faces -/

lemma mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, ∃ y, f x = some y) →
    ∃ l', l.mapM f = some l' ∧ ∀ y, y ∈ l' ↔ ∃ x ∈ l, f x = some y
  | [], _ => ⟨[], rfl, by simp⟩
  | x :: l, h => by
    obtain ⟨y, hy⟩ := h x (by simp)
    obtain ⟨l', h1, h2⟩ := mapM_some fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨y :: l', by simp [List.mapM_cons, hy, h1], fun t => ?_⟩
    simp only [List.mem_cons, h2, exists_eq_or_imp, hy, Option.some.injEq]
    exact or_congr eq_comm Iff.rfl

variable {X Y : Cap a b} {w : ℤ × ℤ}

/-- **The lattice faces of `glue`**: the labels of the lattice triangles with every corner strictly inside. -/
lemma mem_latFaces (hab : 0 < a + b) {t : ℕ × ℕ × ℕ} : t ∈ latFaces X Y w T ↔ ∃ Δ : Bool × (ℤ × ℤ),
    (∀ z ∈ [(Tube.corners Δ).1, (Tube.corners Δ).2.1, (Tube.corners Δ).2.2], 0 < level a b z ∧ level a b z < T) ∧
    ∃ i j k, atv X Y w T (Tube.corners Δ).1 = some i ∧ atv X Y w T (Tube.corners Δ).2.1 = some j ∧
      atv X Y w T (Tube.corners Δ).2.2 = some k ∧ t = TetvolCore.rot (i, j, k) := by
  have hd : 0 < Nat.gcd a b := gcd_pos' hab
  simp only [latFaces, List.mem_flatMap, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨k, -, ⟨x, y⟩, -, tr, htr, h⟩
    have key : ∀ u1 u2 u3 : ℤ × ℤ, (if [u1, u2, u3].all (fun u => decide (0 < level a b u ∧ level a b u < (T : ℤ))) = true then
        (match [u1, u2, u3].map (atv X Y w T) with
          | [some a, some b, some c] => some (TetvolCore.rot (a, b, c))
          | _ => none) else none) = some t →
        (∀ z ∈ [u1, u2, u3], 0 < level a b z ∧ level a b z < T) ∧ ∃ i j k, atv X Y w T u1 = some i ∧ atv X Y w T u2 = some j ∧
          atv X Y w T u3 = some k ∧ t = TetvolCore.rot (i, j, k) := by
      intro u1 u2 u3 h
      split_ifs at h with hall
      refine ⟨fun z hz => by simpa using List.all_eq_true.mp hall z hz, ?_⟩
      simp only [List.map_cons, List.map_nil] at h
      cases h1 : atv X Y w T u1 <;> cases h2 : atv X Y w T u2 <;> cases h3 : atv X Y w T u3 <;> simp [h1, h2, h3] at h
      exact ⟨_, _, _, rfl, rfl, rfl, h.symm⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at htr
    rcases htr with rfl | rfl
    · exact ⟨(true, (x, y)), key _ _ _ h⟩
    · exact ⟨(false, (x, y)), key _ _ _ h⟩
  · rintro ⟨⟨o, x, y⟩, hin, i, j, k, hi, hj, hk, rfl⟩
    obtain ⟨m, hm⟩ := reduceMod_eq (a := a) (b := b) (x, y)
    have hdl : ((Nat.gcd a b : ℕ) : ℤ) ∣ level a b (x, y) := by
      simp only [level]
      exact dvd_sub (Dvd.dvd.mul_right (by exact_mod_cast Nat.gcd_dvd_right a b) _) (Dvd.dvd.mul_right (by exact_mod_cast Nat.gcd_dvd_left a b) _)
    have hdc : ((Nat.gcd a b : ℕ) : ℤ) ∣ (a : ℤ) + b :=
      dvd_add (by exact_mod_cast Nat.gcd_dvd_left a b) (by exact_mod_cast Nat.gcd_dvd_right a b)
    obtain ⟨K, hK⟩ := dvd_add hdl hdc
    have hbd : 0 ≤ level a b (x, y) + ((a : ℤ) + b) ∧ level a b (x, y) + ((a : ℤ) + b) ≤ T + 2 * ((a : ℤ) + b) := by
      have hb0 : (0 : ℤ) ≤ b := by positivity
      have ha0 : (0 : ℤ) ≤ a := by positivity
      cases o
      · have h1 := hin (x + 1, y) (by simp [Tube.corners])
        simp only [level] at h1 ⊢
        constructor <;> nlinarith
      · have h1 := hin (x, y) (by simp [Tube.corners])
        constructor <;> omega
    have hd' : (0 : ℤ) < Nat.gcd a b := by exact_mod_cast hd
    have hK0 : 0 ≤ K := by
      by_contra h
      have : ((Nat.gcd a b : ℕ) : ℤ) * K ≤ (Nat.gcd a b : ℕ) * (-1) := mul_le_mul_of_nonneg_left (by omega) hd'.le
      omega
    have hKn : ((K.toNat : ℕ) : ℤ) = K := Int.toNat_of_nonneg hK0
    refine ⟨K.toNat, ?_, reduceMod a b (x, y), ?_, if o then [(reduceMod a b (x, y)), ((reduceMod a b (x, y)).1 + 1, (reduceMod a b (x, y)).2),
      ((reduceMod a b (x, y)).1, (reduceMod a b (x, y)).2 + 1)] else [((reduceMod a b (x, y)).1 + 1, (reduceMod a b (x, y)).2),
      ((reduceMod a b (x, y)).1 + 1, (reduceMod a b (x, y)).2 + 1), ((reduceMod a b (x, y)).1, (reduceMod a b (x, y)).2 + 1)], ?_, ?_⟩
    · rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hd]
      zify
      rw [Int.toNat_of_nonneg (by omega)]
      calc _ = level a b (x, y) + ((a : ℤ) + b) := by rw [hK, mul_comm]
        _ ≤ _ := hbd.2
    · have h1 := mem_levelPoints hab (reduceMod_idem hab (x, y))
      rw [Handoff.level_reduceMod] at h1
      convert h1 using 2
      rw [hKn]; linarith
    · cases o <;> simp
    · have sh : ∀ u v : ℤ, atv X Y w T (u + m * a, v + m * b) = atv X Y w T (u, v) := fun u v => atv_shift_z hab X Y w T (u, v) m
      have lv : ∀ u v : ℤ, level a b (u + m * a, v + m * b) = level a b (u, v) := fun u v => level_shift (u, v) m
      have c1 : x + m * a + 1 = x + 1 + m * a := by ring
      have c2 : y + m * b + 1 = y + 1 + m * b := by ring
      rw [hm]
      cases o
      · simp only [Tube.corners] at hin hi hj hk
        simp only [Bool.false_eq_true, if_false, c1, c2, List.all_cons, List.all_nil, List.map_cons, List.map_nil, sh, lv, hi, hj, hk]
        have h1 := hin (x + 1, y) (by simp)
        have h2 := hin (x + 1, y + 1) (by simp)
        have h3 := hin (x, y + 1) (by simp)
        simp [h1, h2, h3]
      · simp only [Tube.corners] at hin hi hj hk
        simp only [if_true, c1, c2, List.all_cons, List.all_nil, List.map_cons, List.map_nil, sh, lv, hi, hj, hk]
        have h1 := hin (x, y) (by simp)
        have h2 := hin (x + 1, y) (by simp)
        have h3 := hin (x, y + 1) (by simp)
        simp [h1, h2, h3]

end Tetvol.Handoff
