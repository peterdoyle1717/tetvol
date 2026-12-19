import Tetvol.Fam.Pot
import Tetvol.Tube.T50

/-!
# The terminal family of type (5,0): shortfall `⌊(V − 17)/10⌋` (spec notes/lean-spec-families.md)

The tube of `t` rings has rings `0, …, t` of five vertices, labels `30, …, 5t + 34`, and two poles, labels 25 and
`5t + 39`. The potential is periodic on the rings, with tables for the triples through one pole.
-/

namespace Tetvol.Fam
open Taut TetvolCore Tetvol

def ty50 : Ty where
  d := 5
  A := 1
  B := 0
  lx := 1
  ly := -2
  K := [31, 30, 32, 33, 34, 25]
  x0 := 0
  y0 := -1

def X50 : Cap 5 0 := (caps50[2]?).getD default

lemma ok50 : ty50.OK X50 where
  hd := by decide
  h30 := by decide
  hp := by decide
  hq := by decide
  hg := by decide
  hc := by decide
  hb := by decide
  hl := by decide
  hu := by decide
  hF2 := F2.of (by decide +kernel)
  hKlen := by decide
  hKnd := by decide
  hKlt := by decide
  hRnd := by decide
  hRlt := by decide
  hept := by decide
  hrot := by decide +kernel

lemma nums50 : ty50.Nums X50 where
  hd := by decide
  hpw := by decide +kernel
  hlow := by decide +kernel
  hhi := by decide +kernel
  h60 := by decide
  hB0 := by decide +kernel

def arr50 : Array ℤ := decode pot50
def arrB : Array ℤ := decode bot50
def arrT : Array ℤ := decode top50

def P50 : Pot where
  d := 5
  W := pot50W
  M := 2
  look := fun i x y => arr50.getD (i * 35 * 35 + x * 35 + y) 0

/-- the value at the bottom pole, on ring labels less 30 -/
def botV (x y : ℕ) : ℤ := if x < 30 ∧ y < 30 then arrB.getD (30 * x + y) 0 else 0
/-- the value at the top pole, on ring labels, the last six rings being `0, …, 29` -/
def topV (x y : ℕ) : ℤ := if x < 30 ∧ y < 30 then arrT.getD (30 * x + y) 0 else 0
/-- the same at a label `o` higher, zero below -/
def topO (o x y : ℕ) : ℤ := if o ≤ x ∧ o ≤ y then topV (x - o) (y - o) else 0

/-- the potential on the tube of `t` rings -/
def r50 (t a b c : ℕ) : ℤ :=
  if a = 25 then (if c = 5 * t + 39 then 0 else botV (b - 30) (c - 30))
  else if c = 5 * t + 39 then topO (5 * t + 5) a b else P50.r a b c

/-- the values on the bottom cap and the bands, and on the top cap -/
def rBot (a b c : ℕ) : ℤ := if a = 25 then botV (b - 30) (c - 30) else P50.r a b c
def rTop (a b c : ℕ) : ℤ := if c = 39 then topO 5 a b else P50.r a b c

lemma P50_ok : P50.ok = true := by native_decide

lemma bot_ok : ((List.range 900).all fun i => decide ((botV (i / 30) (i % 30)).natAbs ≤ 2)) = true ∧
    ((List.range 30).all fun x => (List.range 65).all fun y => (List.range 65).all fun z => !(x < y && y < z) ||
      decide ((P50.r (x + 30) (y + 30) (z + 30) - botV y z + botV x z - botV x y).natAbs ≤ 2)) = true := by native_decide

lemma top_ok : ((List.range 900).all fun i => decide ((topV (i / 30) (i % 30)).natAbs ≤ 2)) = true ∧
    ((List.range 65).all fun x => (List.range 65).all fun y => (List.range 65).all fun z => !(x < y && y < z) ||
      decide ((topO 35 y z - topO 35 x z + topO 35 x y - P50.r x y z).natAbs ≤ 2)) = true := by native_decide

lemma both_ok : ((List.range 11).all fun t => (List.range 60).all fun x => (List.range 60).all fun y =>
    decide (t < 2) || decide (x < 30) || decide ((topO (5 * t + 5) x y - botV (x - 30) (y - 30)).natAbs ≤ 2)) = true := by
  native_decide

lemma abs_botV (x y : ℕ) : |botV x y| ≤ 2 := by
  by_cases h : x < 30 ∧ y < 30
  · have := List.all_eq_true.1 bot_ok.1 (30 * x + y) (List.mem_range.2 (by omega))
    rw [decide_eq_true_eq, show (30 * x + y) / 30 = x by omega, show (30 * x + y) % 30 = y by omega] at this
    rw [Int.abs_eq_natAbs]; exact_mod_cast this
  · rw [botV, if_neg h]; norm_num

lemma abs_topO (o x y : ℕ) : |topO o x y| ≤ 2 := by
  unfold topO
  split_ifs with ho
  · generalize x - o = x
    generalize y - o = y
    by_cases h : x < 30 ∧ y < 30
    · have := List.all_eq_true.1 top_ok.1 (30 * x + y) (List.mem_range.2 (by omega))
      rw [decide_eq_true_eq, show (30 * x + y) / 30 = x by omega, show (30 * x + y) % 30 = y by omega] at this
      rw [Int.abs_eq_natAbs]; exact_mod_cast this
    · rw [topV, if_neg h]; norm_num
  · norm_num

lemma hW : P50.W = 34 := rfl

lemma r_shift50 (k a b c : ℕ) : P50.r (a + 5 * k) (b + 5 * k) (c + 5 * k) = P50.r a b c := P50.r_shift k a b c

lemma topO_shift (k o x y : ℕ) : topO (o + k) (x + k) (y + k) = topO o x y := by
  simp only [topO, Nat.add_sub_add_right, add_le_add_iff_right]

/-- quadruples through the bottom pole -/
lemma good_bot {b c e : ℕ} (hb : 30 ≤ b) (hbc : b < c) (hce : c < e) :
    |P50.r b c e - botV (c - 30) (e - 30) + botV (b - 30) (e - 30) - botV (b - 30) (c - 30)| ≤ 2 := by
  obtain ⟨x, rfl⟩ : ∃ x, b = x + 30 := ⟨b - 30, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, c = y + 30 := ⟨c - 30, by omega⟩
  obtain ⟨z, rfl⟩ : ∃ z, e = z + 30 := ⟨e - 30, by omega⟩
  simp only [Nat.add_sub_cancel]
  by_cases hx : x < 30
  · by_cases hz : z < 65
    · have h := bot_ok.2
      simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_true_eq, decide_eq_false_iff_not] at h
      have := (h x hx y (by omega) z hz).resolve_left (by omega)
      rw [Int.abs_eq_natAbs]; exact_mod_cast this
    · have e1 : P50.r (x + 30) (y + 30) (z + 30) = 0 := if_neg (by rw [hW]; omega)
      have e2 : botV y z = 0 := if_neg (by omega)
      have e3 : botV x z = 0 := if_neg (by omega)
      rw [e1, e2, e3]; simpa using abs_botV x y
  · have e1 : botV x y = 0 := if_neg (by omega)
    have e2 : botV y z = 0 := if_neg (by omega)
    have e3 : botV x z = 0 := if_neg (by omega)
    rw [e1, e2, e3]
    simpa using Pot.abs_r (P := P50) (by decide) P50_ok (x + 30) (y + 30) (z + 30) (by omega)

/-- quadruples through the top pole -/
lemma good_top {t a b c : ℕ} (hab : a < b) (hbc : b < c) (hc : c ≤ 5 * t + 34) :
    |topO (5 * t + 5) b c - topO (5 * t + 5) a c + topO (5 * t + 5) a b - P50.r a b c| ≤ 2 := by
  have key : ∀ x y z, x < y → y < z → z < 65 → |topO 35 y z - topO 35 x z + topO 35 x y - P50.r x y z| ≤ 2 := by
    intro x y z hxy hyz hz
    have h := top_ok.2
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not] at h
    have := (h x (by omega) y (by omega) z hz).resolve_left (by omega)
    rw [Int.abs_eq_natAbs]; exact_mod_cast this
  rcases Nat.lt_or_ge t 6 with ht | ht
  · have h := key (a + 5 * (6 - t)) (b + 5 * (6 - t)) (c + 5 * (6 - t)) (by omega) (by omega) (by omega)
    rw [show (35 : ℕ) = 5 * t + 5 + 5 * (6 - t) by omega] at h
    rwa [r_shift50, topO_shift, topO_shift, topO_shift] at h
  · by_cases ha : 5 * (t - 6) ≤ a
    · have h := key (a - 5 * (t - 6)) (b - 5 * (t - 6)) (c - 5 * (t - 6)) (by omega) (by omega) (by omega)
      rw [← r_shift50 (t - 6), ← topO_shift (5 * (t - 6)), ← topO_shift (5 * (t - 6)) 35 (a - _) (c - _),
        ← topO_shift (5 * (t - 6)) 35 (a - _)] at h
      rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel (show 5 * (t - 6) ≤ b by omega),
        Nat.sub_add_cancel (show 5 * (t - 6) ≤ c by omega), show 35 + 5 * (t - 6) = 5 * t + 5 by omega] at h
      exact h
    · have e1 : topO (5 * t + 5) a c = 0 := if_neg (by omega)
      have e2 : topO (5 * t + 5) a b = 0 := if_neg (by omega)
      rw [e1, e2]
      by_cases hc' : 5 * t + 5 ≤ c
      · have e3 : P50.r a b c = 0 := if_neg (by rw [hW]; omega)
        rw [e3]; simpa using abs_topO (5 * t + 5) b c
      · have e3 : topO (5 * t + 5) b c = 0 := if_neg (by omega)
        rw [e3]
        simpa using Pot.abs_r (P := P50) (by decide) P50_ok a b c (by omega)

/-- quadruples through both poles -/
lemma good_both {t b c : ℕ} (ht : 2 ≤ t) (hb : 30 ≤ b) (hbc : b < c) :
    |topO (5 * t + 5) b c - botV (b - 30) (c - 30)| ≤ 2 := by
  by_cases h : t < 11 ∧ c < 60
  · have hk := both_ok
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hk
    have := (hk t h.1 b (by omega) c h.2).resolve_left (by omega)
    rw [Int.abs_eq_natAbs]; exact_mod_cast this
  · by_cases hc : c < 60
    · have e1 : topO (5 * t + 5) b c = 0 := if_neg (by omega)
      rw [e1]; simpa using abs_botV (b - 30) (c - 30)
    · have e1 : botV (b - 30) (c - 30) = 0 := if_neg (by omega)
      rw [e1]; simpa using abs_topO (5 * t + 5) b c

/-- a label of the tube -/
def Lab (t a : ℕ) : Prop := a = 25 ∨ (30 ≤ a ∧ a ≤ 5 * t + 34) ∨ a = 5 * t + 39

theorem good50 {t a b c e : ℕ} (ht : 2 ≤ t) (hab : a < b) (hbc : b < c) (hce : c < e) (ha : Lab t a) (hb : Lab t b)
    (hc : Lab t c) (he : Lab t e) :
    |r50 t b c e - r50 t a c e + r50 t a b e - r50 t a b c| ≤ 2 := by
  unfold Lab at ha hb hc he
  have hb25 : b ≠ 25 := by omega
  have hcp : c ≠ 5 * t + 39 := by omega
  have hb3 : 30 ≤ b := by omega
  simp only [r50, if_neg hb25, if_neg hcp]
  by_cases h1 : a = 25 <;> by_cases h2 : e = 5 * t + 39 <;> simp only [h1, h2, if_true, if_false]
  · simpa using good_both ht hb3 hbc
  · exact good_bot hb3 hbc hce
  · exact good_top hab hbc (by omega)
  · exact P50.good (by decide) P50_ok hab hbc hce

lemma vals50 : pv rBot (ty50.BC X50) + pv rTop ((ty50.BC X50).map (map3' (ty50.refl 0))) = 48 ∧
    pv rBot (ty50.band 0) = 19 := by native_decide

lemma Yb50 : bdry (lc (ty50.Yb X50 2)) = 0 ∧ Zvol (lc (ty50.Yb X50 2)) ≤ 19 := by
  have h : bdry (lc (ty50.Yb X50 2)) = 0 := closedB_spec (by decide +kernel)
  exact ⟨h, Zvol_le_ubL (n := 60) (k := 60) (cs := []) (by decide) (by decide +kernel) h (by native_decide)⟩

lemma base50 (t : ℕ) (h2 : 2 ≤ t) (h3 : t ≤ 3) (hX : bdry (lc (ty50.ML X50 t)) = 0) :
    Zvol (lc (ty50.ML X50 t)) ≤ 10 * t + 4 - (t - 2) / 2 := by
  have key : ∀ t < 4, 2 ≤ t → allLt 60 (ty50.ML X50 t) = true ∧ ub 60 [] (redL 60 (ty50.ML X50 t)) ≤ 10 * t + 4 := by
    native_decide
  obtain ⟨h1, h2⟩ := key t (by omega) h2
  have := Zvol_le_ubL (by decide) h1 hX h2
  omega

/-- the labels of the tube's faces -/
lemma labels50 {t : ℕ} (ht : 2 ≤ t) {u : ℕ × ℕ × ℕ} (hu : u ∈ ty50.ML X50 t) {a : ℕ} (ha : a ∈ tri u) : Lab t a := by
  have hBC : ∀ u ∈ ty50.BC X50, ∀ a ∈ tri u, a = 25 ∨ (30 ≤ a ∧ a < 40) := by decide +kernel
  unfold Ty.ML at hu
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at hu
  rcases hu with (hu | ⟨m, hm, hu⟩) | ⟨v, hv, rfl⟩
  · have := hBC u hu a ha
    unfold Lab; omega
  · have h := (ty50.band_labels (by decide) hu).1 a ha
    have e1 : ty50.s0 = 1 := rfl
    have e2 : ty50.d = 5 := rfl
    rw [e1, e2] at h
    rw [e1] at hm
    unfold Lab; omega
  · rw [tri_map3'] at ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    have := hBC v hv b hb
    have e2 : ty50.d = 5 := rfl
    simp only [Ty.refl, e2, Lab]; omega

theorem tetvol50 {t s : ℕ} (ht : 2 ≤ t) {R : Faces} (hR : rawTS X50 X50 (5 * t) s = some R) (hN : IsNet (netOf R)) :
    tetvol (netOf R) = 10 * t + 4 - (t - 2) / 2 := by
  obtain ⟨hcl, hT⟩ := ok50.tetvol_eq (t := t) (by have : ty50.s0 = 1 := rfl; omega) hR hN
  obtain ⟨v1, v2⟩ := vals50
  have hc := nums50.cF_ML (t := t) (by have : ty50.s0 = 1 := rfl; omega)
  rw [hc] at hT hcl
  have h1 := lower_lc (r := r50 t) (M := 2) (by norm_num) hcl fun a b c e hab hbc hce ⟨u, hu, ha⟩ ⟨u', hu', hb⟩
    ⟨u'', hu'', hc⟩ ⟨u''', hu''', he⟩ => good50 ht hab hbc hce (labels50 ht hu ha) (labels50 ht hu' hb)
      (labels50 ht hu'' hc) (labels50 ht hu''' he)
  have hBC : ∀ u ∈ ty50.BC X50, ∀ a ∈ tri u, a < 40 := by decide +kernel
  have hB0 : ∀ u ∈ ty50.band 0, ∀ a ∈ tri u, 30 ≤ a ∧ a < 40 := by decide +kernel
  have hTop : ∀ u ∈ (ty50.BC X50).map (map3' (ty50.refl 0)), ∀ a ∈ tri u, 25 ≤ a := by decide +kernel
  have e1 : ty50.s0 = 1 := rfl
  have e2 : ty50.d = 5 := rfl
  rw [nums50.pv_ML (r := r50 t) (r₀ := rBot) (r₁ := rTop) (t := t) ?_ ?_ ?_, v2, e1] at h1
  · have h2 := nums50.upper (k := 2) (y := 19) (W := fun t => 10 * t + 4 - (t - 2) / 2) (by norm_num) Yb50.1 Yb50.2
      (fun t _ => by simp only; omega) (fun t h h' hX => base50 t h h' hX) t (by omega) hcl
    simp only at h2
    push_cast at h1
    omega
  · intro f hf a ha b hb c hc _ _
    have := hBC f hf c hc
    simp only [r50, rBot, if_neg (show c ≠ 5 * t + 39 by omega)]
  · intro m hm f hf a ha b hb c hc _ _
    have h3 := hB0 f hf a ha
    have h4 := hB0 f hf c hc
    rw [e1] at hm
    simp only [e2, r50, rBot, if_neg (show c + 5 * (m + 1) ≠ 5 * t + 39 by omega),
      if_neg (show a + 5 * (m + 1) ≠ 25 by omega), if_neg (show a ≠ 25 by omega), r_shift50]
  · intro f hf a ha b hb c hc _ _
    have h3 := hTop f hf a ha
    simp only [e2, r50, rTop, if_neg (show a + 5 * t ≠ 25 by omega), r_shift50]
    by_cases h39 : c = 39
    · rw [if_pos (by omega), if_pos h39, show 5 * t + 5 = 5 + 5 * t by ring, topO_shift]
    · rw [if_neg (by omega), if_neg h39]

/-- **The terminal family of type (5,0).** -/
theorem terminal50 : Tube.D50.TerminalProp := by
  refine terminal_of (X := X50) (i₀ := 2) (f := ⟨5, 17, 10⟩) (v := 7) rfl (by decide) rfl (fun T => ?_) ?_
  · have hcap : Tube.D50.caps[2]? = some X50 := rfl
    simp only [TubeData.Vof, hcap]
    have : capA6I X50 = 15 := by decide
    rw [this]; norm_num; ring
  · intro T s R hT hd h0 hR hN hV
    obtain ⟨t, rfl⟩ : ∃ t, T = 5 * t := ⟨T / 5, by have : T % 5 = 0 := hd; omega⟩
    simp only at hT h0 ⊢
    have := tetvol50 (by omega) hR hN
    rw [shortfall, this]
    omega

end Tetvol.Fam
