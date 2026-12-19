import Tetvol.Fam.Pot
import Tetvol.Tube.T33

/-!
# The terminal family of type (3,3): shortfall `⌊(V − 15)/12⌋` (spec notes/lean-spec-families.md)
-/

namespace Tetvol.Fam
open Taut TetvolCore Tetvol

def ty33 : Ty where
  d := 3
  A := 1
  B := 1
  lx := 0
  ly := 1
  K := [30, 31, 28, 32, 29, 27]
  x0 := 1
  y0 := 0

def X33 : Cap 3 3 := (caps33[4]?).getD default

lemma ok33 : ty33.OK X33 where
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

lemma nums33 : ty33.Nums X33 where
  hd := by decide
  hpw := by decide +kernel
  hlow := by decide +kernel
  hhi := by decide +kernel
  h60 := by decide
  hB0 := by decide +kernel

def arr33 : Array ℤ := decode pot33

def P33 : Pot where
  d := 3
  W := pot33W
  M := 4
  look := fun i x y => arr33.getD (i * 39 * 39 + x * 39 + y) 0

lemma P33_ok : P33.ok = true := by native_decide

/-- the tube of 2 rings, each face once -/
def L33 : Faces := ((ty33.ML X33 2).map TetvolCore.rot).dedup

lemma vals33 : pv P33.r (ty33.BC X33) + pv P33.r ((ty33.BC X33).map (map3' (ty33.refl 0))) = 103 ∧
    pv P33.r (ty33.band 0) = 23 ∧ pv P33.r L33 = 80 := by native_decide

lemma Yb33 : bdry (lc (ty33.Yb X33 4)) = 0 ∧ Zvol (lc (ty33.Yb X33 4)) ≤ 23 := by
  have h : bdry (lc (ty33.Yb X33 4)) = 0 := closedB_spec (by decide +kernel)
  exact ⟨h, Zvol_le_ubL (n := 60) (k := 60) (cs := []) (by decide) (by decide +kernel) h
    (by native_decide)⟩

lemma base33 (t : ℕ) (h4 : 3 ≤ t) (h11 : t ≤ 6) (hX : bdry (lc (ty33.ML X33 t)) = 0) :
    Zvol (lc (ty33.ML X33 t)) ≤ 6 * t + 8 - (t - 2) / 4 := by
  have key : ∀ t < 6, 3 ≤ t → allLt 60 (ty33.ML X33 t) = true ∧ ub 60 [] (redL 60 (ty33.ML X33 t)) ≤ 6 * t + 8 := by
    native_decide
  have key' : ∀ t < 7, 6 ≤ t → allLt 60 (ty33.ML X33 t ++ revL (ty33.Yb X33 4)) = true ∧
      ub 60 [] (redL 60 (ty33.ML X33 t ++ revL (ty33.Yb X33 4))) ≤ 6 * t - 16 := by native_decide
  by_cases ht : t < 6
  · obtain ⟨h1, h2⟩ := key t ht h4
    have := Zvol_le_ubL (by decide) h1 hX h2
    omega
  · obtain ⟨h1, h2⟩ := key' t (by omega) (by omega)
    have := Ty.Zvol_le_split Yb33.1 Yb33.2 hX (by decide) h1 h2
    omega

theorem tetvol33 {t s : ℕ} (ht : 2 ≤ t) {R : Faces} (hR : rawTS X33 X33 (3 * t) s = some R) (hN : IsNet (netOf R))
    (hV : (netOf R).verts.card = 3 * t + 9) : tetvol (netOf R) = 6 * t + 8 - (t - 2) / 4 := by
  obtain ⟨hcl, hT⟩ := ok33.tetvol_eq (t := t) ht hR hN
  obtain ⟨v1, v2, v3⟩ := vals33
  rcases Nat.lt_or_ge 2 t with h | h
  · have h1 := nums33.pot_lower (P := P33) rfl P33_ok (by decide) (t := t) h hcl
    have e2 : ty33.s0 = 2 := rfl
    have e3 : P33.M = 4 := rfl
    rw [v2, e2, e3] at h1
    have hc := nums33.cF_ML (t := t) h
    rw [hc] at hT hcl h1
    have h2 := nums33.upper (k := 4) (y := 23) (W := fun t => 6 * t + 8 - (t - 2) / 4) (by norm_num) Yb33.1 Yb33.2
      (fun t _ => by simp only; omega) (fun t h h' hX => base33 t h h' hX) t h hcl
    simp only at h2
    push_cast at h1
    omega
  · obtain rfl : t = 2 := by omega
    have hc : cF (ty33.ML X33 2) = lc L33 := Ty.cF_dedup rfl
    rw [hc] at hT hcl
    have h1 := lower_lc (r := P33.r) (M := 4) (by norm_num) hcl fun a b c e hab hbc hce _ _ _ _ =>
      P33.good (by decide) P33_ok hab hbc hce
    have hup := T60.tetvol_le_net hN (by omega)
    rw [v3] at h1
    omega

/-- **The terminal family of type (3,3).** -/
theorem terminal33 : Tube.D33.TerminalProp := by
  refine terminal_of (X := X33) (i₀ := 4) (f := ⟨6, 15, 12⟩) (v := 9) rfl (by decide) rfl (fun T => ?_) ?_
  · have hcap : Tube.D33.caps[4]? = some X33 := rfl
    simp only [TubeData.Vof, hcap]
    have : capA6I X33 = 21 := by decide
    rw [this]; norm_num; ring
  · intro T s R hT hd h0 hR hN hV
    obtain ⟨t, rfl⟩ : ∃ t, T = 3 * t := ⟨T / 3, by have : T % 3 = 0 := hd; omega⟩
    simp only at hT h0 ⊢
    have := tetvol33 (by omega) hR hN (by omega)
    rw [shortfall, this]
    omega

end Tetvol.Fam
