import Tetvol.Fam.Pot
import Tetvol.Tube.T42

/-!
# The terminal family of type (4,2): shortfall `⌊(V − 14)/16⌋` (spec notes/lean-spec-families.md)
-/

namespace Tetvol.Fam
open Taut TetvolCore Tetvol

def ty42 : Ty where
  d := 2
  A := 2
  B := 1
  lx := 0
  ly := 1
  K := [30, 29, 27, 31, 28, 26]
  x0 := 1
  y0 := 0

def X42 : Cap 4 2 := (caps42[6]?).getD default

lemma ok42 : ty42.OK X42 where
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

lemma nums42 : ty42.Nums X42 where
  hd := by decide
  hpw := by decide +kernel
  hlow := by decide +kernel
  hhi := by decide +kernel
  h60 := by decide
  hB0 := by decide +kernel

def arr42 : Array ℤ := decode pot42

def P42 : Pot where
  d := 2
  W := pot42W
  M := 8
  look := fun i x y => arr42.getD (i * 50 * 50 + x * 50 + y) 0

lemma P42_ok : P42.ok = true := by native_decide

/-- the tube of 3 rings, each face once -/
def L42 : Faces := ((ty42.ML X42 3).map TetvolCore.rot).dedup

lemma vals42 : pv P42.r (ty42.BC X42) + pv P42.r ((ty42.BC X42).map (map3' (ty42.refl 0))) = 206 ∧
    pv P42.r (ty42.band 0) = 31 ∧ pv P42.r L42 = 175 := by native_decide

lemma Yb42 : bdry (lc (ty42.Yb X42 8)) = 0 ∧ Zvol (lc (ty42.Yb X42 8)) ≤ 31 := by
  have h : bdry (lc (ty42.Yb X42 8)) = 0 := closedB_spec (by decide +kernel)
  exact ⟨h, Zvol_le_ubL (n := 60) (k := 60) (cs := [false, true, false, true, false]) (by decide) (by decide +kernel) h
    (by native_decide)⟩

lemma base42 (t : ℕ) (h4 : 4 ≤ t) (h11 : t ≤ 11) (hX : bdry (lc (ty42.ML X42 t)) = 0) :
    Zvol (lc (ty42.ML X42 t)) ≤ 4 * t + 10 - (t - 2) / 8 := by
  have key : ∀ t < 10, 4 ≤ t → allLt 60 (ty42.ML X42 t) = true ∧ ub 60 [] (redL 60 (ty42.ML X42 t)) ≤ 4 * t + 10 := by
    native_decide
  have key' : ∀ t < 12, 10 ≤ t → allLt 60 (ty42.ML X42 t ++ revL (ty42.Yb X42 8)) = true ∧
      ub 60 [] (redL 60 (ty42.ML X42 t ++ revL (ty42.Yb X42 8))) ≤ 4 * t - 22 := by native_decide
  by_cases ht : t < 10
  · obtain ⟨h1, h2⟩ := key t ht h4
    have := Zvol_le_ubL (by decide) h1 hX h2
    omega
  · obtain ⟨h1, h2⟩ := key' t (by omega) (by omega)
    have := Ty.Zvol_le_split Yb42.1 Yb42.2 hX (by decide) h1 h2
    omega

theorem tetvol42 {t s : ℕ} (ht : 3 ≤ t) {R : Faces} (hR : rawTS X42 X42 (2 * t) s = some R) (hN : IsNet (netOf R))
    (hV : (netOf R).verts.card = 2 * t + 10) : tetvol (netOf R) = 4 * t + 10 - (t - 2) / 8 := by
  obtain ⟨hcl, hT⟩ := ok42.tetvol_eq (t := t) ht hR hN
  obtain ⟨v1, v2, v3⟩ := vals42
  rcases Nat.lt_or_ge 3 t with h | h
  · have h1 := nums42.pot_lower (P := P42) rfl P42_ok (by decide) (t := t) h hcl
    have e2 : ty42.s0 = 3 := rfl
    have e3 : P42.M = 8 := rfl
    rw [v2, e2, e3] at h1
    have hc := nums42.cF_ML (t := t) h
    rw [hc] at hT hcl h1
    have h2 := nums42.upper (k := 8) (y := 31) (W := fun t => 4 * t + 10 - (t - 2) / 8) (by norm_num) Yb42.1 Yb42.2
      (fun t _ => by simp only; omega) (fun t h h' hX => base42 t h h' hX) t h hcl
    simp only at h2
    push_cast at h1
    omega
  · obtain rfl : t = 3 := by omega
    have hc : cF (ty42.ML X42 3) = lc L42 := Ty.cF_dedup rfl
    rw [hc] at hT hcl
    have h1 := lower_lc (r := P42.r) (M := 8) (by norm_num) hcl fun a b c e hab hbc hce _ _ _ _ =>
      P42.good (by decide) P42_ok hab hbc hce
    have hup := T60.tetvol_le_net hN (by omega)
    rw [v3] at h1
    omega

/-- **The terminal family of type (4,2).** -/
theorem terminal42 : Tube.D42.TerminalProp := by
  refine terminal_of (X := X42) (i₀ := 6) (f := ⟨6, 14, 16⟩) (v := 10) rfl (by decide) rfl (fun T => ?_) ?_
  · have hcap : Tube.D42.caps[6]? = some X42 := rfl
    simp only [TubeData.Vof, hcap]
    have : capA6I X42 = 24 := by decide
    rw [this]; norm_num; ring
  · intro T s R hT hd h0 hR hN hV
    obtain ⟨t, rfl⟩ : ∃ t, T = 2 * t := ⟨T / 2, by have : T % 2 = 0 := hd; omega⟩
    simp only at hT h0 ⊢
    have := tetvol42 (by omega) hR hN (by omega)
    rw [shortfall, this]
    omega

end Tetvol.Fam
