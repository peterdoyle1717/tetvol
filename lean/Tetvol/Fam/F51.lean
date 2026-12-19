import Tetvol.Fam.Term
import Tetvol.Tube.T51

/-!
# The terminal family of type (5,1): shortfall 0 (spec notes/lean-spec-families.md)

The tubes are `T_{V+2}` of bill (§"The triangulations T_v") with its two vertices of degree 4 flattened. bill's potential
is good on all of `ℕ`, and its value on the tube is `2V − 10`.
-/

namespace Tetvol.Fam
open Taut TetvolCore Tetvol

def ty51 : Ty where
  d := 1
  A := 5
  B := 1
  lx := 0
  ly := 0
  K := [30, 26, 25, 27, 28, 29, 23]
  x0 := 1
  y0 := 0

def X51 : Cap 5 1 := (caps51[8]?).getD default

/-- bill's function of the two gaps, negated (the orientation of the tube) -/
def f51 (x y : ℕ) : ℤ :=
  if x = 1 ∨ (x = 2 ∧ y = 1) then -1 else if 3 ≤ x ∧ x ≤ 5 ∧ 6 ≤ x + y then 1 else 0

def r51 (a b c : ℕ) : ℤ := f51 (b - a) (c - b)

lemma ok51 : ty51.OK X51 where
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

lemma nums51 : ty51.Nums X51 where
  hd := by decide
  hpw := by decide +kernel
  hlow := by decide +kernel
  hhi := by decide +kernel
  h60 := by decide
  hB0 := by decide +kernel

lemma f51_min (x y : ℕ) : f51 x y = f51 (min x 6) (min y 6) := by
  unfold f51
  split_ifs <;> first | rfl | omega

lemma good51 (a b c e : ℕ) (hab : a < b) (hbc : b < c) (hce : c < e) :
    |r51 b c e - r51 a c e + r51 a b e - r51 a b c| ≤ 1 := by
  have key : ∀ x < 6, ∀ y < 6, ∀ z < 6,
      |f51 (y + 1) (z + 1) - f51 (min (x + y + 2) 6) (z + 1) + f51 (x + 1) (min (y + z + 2) 6) - f51 (x + 1) (y + 1)| ≤ 1 := by
    decide +kernel
  have h := key (min (b - a) 6 - 1) (by omega) (min (c - b) 6 - 1) (by omega) (min (e - c) 6 - 1) (by omega)
  simp only [r51]
  rw [f51_min (c - b) (e - c), f51_min (c - a) (e - c), f51_min (b - a) (e - b), f51_min (b - a) (c - b)]
  rw [show min (b - a) 6 - 1 + 1 = min (b - a) 6 by omega, show min (c - b) 6 - 1 + 1 = min (c - b) 6 by omega,
    show min (e - c) 6 - 1 + 1 = min (e - c) 6 by omega,
    show min (min (b - a) 6 - 1 + (min (c - b) 6 - 1) + 2) 6 = min (c - a) 6 by omega,
    show min (min (c - b) 6 - 1 + (min (e - c) 6 - 1) + 2) 6 = min (e - b) 6 by omega] at h
  exact h

/-- the tube of 6 rings, each face once -/
def L51 : Faces := ((ty51.ML X51 6).map TetvolCore.rot).dedup

lemma lower51 {t : ℕ} (ht : 6 ≤ t) (hX : bdry (cF (ty51.ML X51 t)) = 0) :
    2 * t + 16 ≤ Zvol (cF (ty51.ML X51 t)) := by
  rcases Nat.lt_or_ge 6 t with h | h
  · have hc := nums51.cF_ML (t := t) (by exact h)
    rw [hc] at hX ⊢
    have h1 := lower_lc (r := r51) (M := 1) one_pos hX fun a b c e hab hbc hce _ _ _ _ => good51 a b c e hab hbc hce
    have hs : ∀ k a b c : ℕ, r51 (a + k) (b + k) (c + k) = r51 a b c := fun k a b c => by
      simp only [r51, Nat.add_sub_add_right]
    rw [nums51.pv_ML (r₀ := r51) (r₁ := r51) (fun _ _ _ _ _ _ _ _ _ _ => rfl) (fun m _ f _ a _ b _ c _ _ _ => hs _ a b c)
      (fun f _ a _ b _ c _ _ _ => hs _ a b c)] at h1
    have e0 : pv r51 (ty51.BC X51) + pv r51 ((ty51.BC X51).map (map3' (ty51.refl 0))) = 30 := by decide +kernel
    have e1 : pv r51 (ty51.band 0) = 2 := by decide +kernel
    have e2 : ty51.s0 = 6 := rfl
    rw [e1, e2] at h1
    omega
  · obtain rfl : t = 6 := by omega
    have hc : cF (ty51.ML X51 6) = lc L51 := Ty.cF_dedup rfl
    rw [hc] at hX ⊢
    have h1 := lower_lc (r := r51) (M := 1) one_pos hX fun a b c e hab hbc hce _ _ _ _ => good51 a b c e hab hbc hce
    have e0 : pv r51 L51 = 28 := by decide +kernel
    omega

/-- **The terminal family of type (5,1).** -/
theorem terminal51 : Tube.D51.TerminalProp := by
  intro i j T s X Y R v hA hf hX hY hR hN hV
  have hfam : Tube.D51.fam = some ⟨6, 0, 0⟩ := rfl
  simp only [TubeData.famAt, hfam, Bool.and_eq_true, decide_eq_true_eq] at hf
  split_ifs at hf with hc
  obtain ⟨⟨hti, htj⟩, hT⟩ := hc
  have hterm : ∀ i, Tube.D51.term i = true → i = 8 := by
    have h : (List.range Tube.D51.mv.length).all (fun i => !Tube.D51.term i || i == 8) = true := by decide
    intro i hi
    have hlt : i < Tube.D51.mv.length := by
      by_contra hge
      simp [TubeData.term, List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi
    simpa [hi] using List.all_eq_true.1 h i (List.mem_range.2 hlt)
  obtain rfl := hterm i hti
  obtain rfl := hterm j htj
  have hcap : Tube.D51.caps[8]? = some X51 := rfl
  obtain rfl : X51 = X := Option.some.inj (hcap.symm.trans hX)
  obtain rfl : X51 = Y := Option.some.inj (hcap.symm.trans hY)
  have hVof : Tube.D51.Vof 8 8 T = 2 + T + 11 := by
    simp only [TubeData.Vof, hcap]
    have : capA6I X51 = 33 := by decide
    rw [this]; norm_num
  rw [hVof] at hV hf
  simp only [Fam.val] at hf
  split_ifs at hf
  obtain rfl := (Option.some.inj hf).symm
  obtain ⟨hcl, ht⟩ := ok51.tetvol_eq (t := T) hT (by simpa [ty51] using hR) hN
  have hlow := lower51 hT hcl
  have hup := T60.tetvol_le_net hN (by omega)
  rw [shortfall]
  simp
  omega

end Tetvol.Fam
