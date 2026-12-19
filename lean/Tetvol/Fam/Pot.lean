import Tetvol.Fam.Term
import Tetvol.Fam.Data

/-!
# Periodic potentials of bounded span (spec notes/lean-spec-families.md, Lemma 2)

A potential given by a table on `(a mod d, b − a, c − a)`, zero when `c − a > W`. If no value exceeds `M` and the
quadruples of span at most `2W` starting in one period pass, all quadruples pass (`good`): in a wider one at most one of
the four triples has span at most `W`. `terminal_of`: the terminal family of a type with one terminal cap, from its value
on every length.
-/

namespace Tetvol.Fam
open Taut TetvolCore Tetvol

/-- a string of values, `'m'` plus the value each -/
def decode (s : String) : Array ℤ := ((s.toList.filter (· ≠ '\n')).map fun c => (c.toNat : ℤ) - 109).toArray

structure Pot where
  d : ℕ
  W : ℕ
  M : ℕ
  look : ℕ → ℕ → ℕ → ℤ

namespace Pot
variable (P : Pot)

def r (a b c : ℕ) : ℤ := if c - a ≤ P.W then P.look (a % P.d) (b - a) (c - a) else 0

/-- the finite check -/
def ok : Bool :=
  ((List.range P.d).all fun i => (List.range (P.W + 1)).all fun x => (List.range (P.W + 1)).all fun y =>
    decide ((P.look i x y).natAbs ≤ P.M)) &&
  ((List.range P.d).all fun i => (List.range (2 * P.W + 1)).all fun s => (List.range s).all fun q => (List.range q).all fun k =>
    decide (k = 0) || decide ((P.r (i + k) (i + q) (i + s) - P.r i (i + q) (i + s) + P.r i (i + k) (i + s) -
      P.r i (i + k) (i + q)).natAbs ≤ P.M))

variable {P}

lemma r_shift (k a b c : ℕ) : P.r (a + P.d * k) (b + P.d * k) (c + P.d * k) = P.r a b c := by
  simp only [r, Nat.add_sub_add_right, Nat.add_mul_mod_self_left]

lemma abs_r (hd : 0 < P.d) (h : P.ok = true) (a b c : ℕ) (hb : b ≤ c) : |P.r a b c| ≤ (P.M : ℤ) := by
  simp only [ok, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  unfold r
  split_ifs with hc
  · have := h.1 (a % P.d) (Nat.mod_lt _ hd) (b - a) (by omega) (c - a) (by omega)
    rw [Int.abs_eq_natAbs]; exact_mod_cast this
  · simp

theorem good (hd : 0 < P.d) (h : P.ok = true) {a b c e : ℕ} (hab : a < b) (hbc : b < c) (hce : c < e) :
    |P.r b c e - P.r a c e + P.r a b e - P.r a b c| ≤ (P.M : ℤ) := by
  by_cases hs : e - a ≤ 2 * P.W
  · have h' := h
    simp only [ok, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, Bool.or_eq_true] at h'
    have := h'.2 (a % P.d) (Nat.mod_lt _ hd) (e - a) (by omega) (c - a) (by omega) (b - a) (by omega)
    have h2 := this.resolve_left (by omega)
    have ea : a = a % P.d + P.d * (a / P.d) := (Nat.mod_add_div a P.d).symm
    set k := a / P.d
    set i := a % P.d
    have s1 := P.r_shift k (i + (b - a)) (i + (c - a)) (i + (e - a))
    have s2 := P.r_shift k i (i + (c - a)) (i + (e - a))
    have s3 := P.r_shift k i (i + (b - a)) (i + (e - a))
    have s4 := P.r_shift k i (i + (b - a)) (i + (c - a))
    rw [← s1, ← s2, ← s3, ← s4, show i + (b - a) + P.d * k = b by omega, show i + (c - a) + P.d * k = c by omega,
      show i + (e - a) + P.d * k = e by omega, ← ea] at h2
    rw [Int.abs_eq_natAbs]; exact_mod_cast h2
  · have z1 : P.r a c e = 0 := if_neg (by omega)
    have z2 : P.r a b e = 0 := if_neg (by omega)
    have b1 := abs_r hd h b c e (by omega)
    have b2 := abs_r hd h a b c (by omega)
    rw [z1, z2]
    by_cases hc : c - a ≤ P.W
    · have z3 : P.r b c e = 0 := if_neg (by omega)
      rw [z3]; simpa using b2
    · have z3 : P.r a b c = 0 := if_neg hc
      rw [z3]; simpa using b1

end Pot

namespace Ty
variable {D : Ty} {p q : ℕ} {X : Cap p q}

/-- the lower bound from a periodic potential -/
lemma Nums.pot_lower (N : D.Nums X) {P : Pot} (hPd : P.d = D.d) (hok : P.ok = true) (hM : 0 < P.M) {t : ℕ}
    (ht : D.s0 + 1 ≤ t) (hX : bdry (cF (D.ML X t)) = 0) :
    pv P.r (D.BC X) + (t - D.s0 - 1 : ℕ) * pv P.r (D.band 0) + pv P.r ((D.BC X).map (map3' (D.refl 0))) ≤
      P.M * Zvol (cF (D.ML X t)) := by
  have hc := N.cF_ML ht
  rw [hc] at hX ⊢
  have hd : 0 < P.d := hPd ▸ N.hd
  have hs : ∀ k a b c, P.r (a + D.d * k) (b + D.d * k) (c + D.d * k) = P.r a b c := fun k a b c => by
    rw [← hPd]; exact P.r_shift k a b c
  rw [← N.pv_ML (r := P.r) (t := t) (fun _ _ _ _ _ _ _ _ _ _ => rfl) (fun m _ f _ a _ b _ c _ _ _ => hs _ a b c)
    (fun f _ a _ b _ c _ _ _ => hs _ a b c)]
  exact lower_lc hM hX fun a b c e hab hbc hce _ _ _ _ => P.good hd hok hab hbc hce

/-- an upper bound through the block of `k` rings -/
lemma Zvol_le_split {t k y z n j : ℕ} (hYc : bdry (lc (D.Yb X k)) = 0) (hY : Zvol (lc (D.Yb X k)) ≤ y)
    (hX : bdry (lc (D.ML X t)) = 0) (hn : 0 < n) (hlt : allLt n (D.ML X t ++ revL (D.Yb X k)) = true)
    (h : ub j [] (redL n (D.ML X t ++ revL (D.Yb X k))) ≤ z) : Zvol (lc (D.ML X t)) ≤ y + z := by
  have hb : bdry (lc (D.ML X t ++ revL (D.Yb X k))) = 0 := by
    rw [lc_append, lc_revL, map_add, map_neg, hX, hYc, neg_zero, add_zero]
  have h1 := Zvol_le_ubL hn hlt hb h
  have h2 := Zvol_add_le hYc hb
  rw [lc_append, lc_revL, add_neg_cancel_comm_assoc] at h2
  rw [lc_append, lc_revL] at h1
  omega

end Ty

/-- **A type with one terminal cap.** -/
theorem terminal_of {p q : ℕ} {E : TubeData p q} {X : Cap p q} {i₀ : ℕ} {f : Fam} {v : ℤ} (hfam : E.fam = some f)
    (hterm : (List.range E.mv.length).all (fun i => !E.term i || i == i₀) = true) (hcap : E.caps[i₀]? = some X)
    (hVof : ∀ T, E.Vof i₀ i₀ T = v + T)
    (hmain : ∀ (T s : ℕ) (R : Faces), f.Tfam ≤ T → T % E.d = 0 → f.v0 ≤ v + T → rawTS X X T s = some R →
      IsNet (netOf R) → ((netOf R).verts.card : ℤ) = v + T → shortfall (netOf R) = (v + T - f.v0) / (f.D : ℤ)) :
    E.TerminalProp := by
  intro i j T s X' Y' R w hA hf hX hY hR hN hV
  simp only [TubeData.famAt, hfam, Bool.and_eq_true, decide_eq_true_eq] at hf
  split_ifs at hf with hc
  obtain ⟨⟨hti, htj⟩, hT⟩ := hc
  have ht : ∀ i, E.term i = true → i = i₀ := by
    intro i hi
    have hlt : i < E.mv.length := by
      by_contra hge
      simp [TubeData.term, List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi
    simpa [hi] using List.all_eq_true.1 hterm i (List.mem_range.2 hlt)
  obtain rfl := ht i hti
  obtain rfl := ht j htj
  obtain rfl : X = X' := Option.some.inj (hcap.symm.trans hX)
  obtain rfl : X = Y' := Option.some.inj (hcap.symm.trans hY)
  rw [hVof] at hV hf
  simp only [Fam.val] at hf
  split_ifs at hf with h0
  obtain rfl := (Option.some.inj hf).symm
  exact hmain T s R hT hA.hT h0 hR hN hV

end Tetvol.Fam
