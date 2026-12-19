import Tetvol.Handoff.Iso
import Tetvol.Handoff.Finite
import Tetvol.Cover.Exact
import Chambers.Tube.Low

/-! # Every end piece of the size bound is a listed cap (spec notes/lean-spec-L8-handoff.md §3, S3)

Two named inputs: `Splice` (Chambers' side: the tight end (`LowEnd`) of a tube of length at least `c` reappears, by an `EndMap`, at the end of a
tube of length `c + d` in a 6-net of bounded size) and `MarkCert seeds` (the finite check over all marks of the generated nets).
With the coverage of the generated lists they give `listed`: the end matches a listed cap. -/

namespace Tetvol.Handoff
open Chambers Chambers.Tube TetvolCore TetvolCore.Cover TetvolCore.Marks Tetvol.Bridge

/-- **Splice** (a target, Chambers' side) -/
def Splice : Prop :=
  ∀ D ∈ twelve, ∀ (n : ℕ) (N : Chambers.Net n), N.SixNet → ∀ (T : ℕ) (ε : ℤ) (Z : NetTube N (per D.1 D.2.1) T ε)
    (K₀ K₁ : Finset (Fin n)), Z.Ends K₀ K₁ → Z.LowEnd K₀ → D.1 + D.2.1 ≤ T →
    2 * K₀.card ≤ endBound D.1 D.2.1 →
    ∃ (n' : ℕ) (M : Chambers.Net n') (ε' : ℤ) (Z' : NetTube M (per D.1 D.2.1) (D.1 + D.2.1 + Nat.gcd D.1 D.2.1) ε')
      (K₀' K₁' : Finset (Fin n')) (e : Fin n → Fin n'),
      M.SixNet ∧ Z'.Ends K₀' K₁' ∧ EndMap Z K₀ Z' K₀' e ∧ n' ≤ markBound D.1 D.2.1

/-- **The finite check over marks** (a target, to be run on doob) -/
def MarkCert (seeds : ℕ → List (List (ℕ × ℕ × ℕ))) : Prop :=
  ∀ D ∈ twelve, ∀ n, 4 ≤ n → n ≤ markBound D.1 D.2.1 → ∀ F ∈ gen seeds n,
    marksOK D.2.2.caps (D.1 + D.2.1 + Nat.gcd D.1 D.2.1) n F = true

lemma twelve_types : ∀ D ∈ twelve, (D.1, D.2.1) ∈ [(2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0),
    (5, 1), (6, 0)] := by
  intro D hD
  simp only [twelve, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma markBound_le : ∀ ab ∈ [(2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)],
    markBound ab.1 ab.2 ≤ 33 ∧ 0 < ab.1 ∧ ab.2 ≤ ab.1 := by decide

lemma twelve_capLists : twelve.map (fun D => (⟨D.1, D.2.1, D.2.2.caps⟩ : Σ a b : ℕ, List (Cap a b))) = capLists := rfl

/-- the certificate from one compiled check for each size -/
theorem markCert_of_sizes {seeds : ℕ → List (List (ℕ × ℕ × ℕ))}
    (h : ∀ n, 4 ≤ n → n ≤ 33 → marksAt n (gen seeds n) = true) : MarkCert seeds := by
  intro D hD n h4 hn F hF
  have h1 := h n h4 (hn.trans (markBound_le _ (twelve_types D hD)).1)
  have h2 : (⟨D.1, D.2.1, D.2.2.caps⟩ : Σ a b : ℕ, List (Cap a b)) ∈ capLists := by
    rw [← twelve_capLists]; exact List.mem_map_of_mem hD
  have h3 := List.all_eq_true.mp h1 _ h2
  dsimp only at h3
  rw [if_neg (not_lt.mpr hn)] at h3
  have h4 := List.all_eq_true.mp h3 F hF
  simp only [Bool.and_eq_true] at h4
  simp only [marksOK, marks, List.all_append, Bool.and_eq_true]
  exact h4

/-- the lattice points of height 0 are the multiples of the first one -/
lemma exists_unit {a b : ℕ} (ha : 0 < a) {z : ℤ × ℤ} (hz : height (per a b) z = 0) : ∃ k : ℤ, z = k • unit a b := by
  obtain ⟨x, y⟩ := z
  have hd : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hco := Nat.coprime_div_gcd_div_gcd hd
  set a' := a / Nat.gcd a b with ha'
  set b' := b / Nat.gcd a b with hb'
  have h1 : a' * Nat.gcd a b = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have h2 : b' * Nat.gcd a b = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have ha0 : (0 : ℤ) < a' := by
    have : 0 < a' := Nat.div_pos (Nat.gcd_le_left b ha) hd
    exact_mod_cast this
  have e : (b' : ℤ) * x = a' * y := by
    simp only [height] at hz
    have hz' : (Nat.gcd a b : ℤ) * ((b' : ℤ) * x - a' * y) = 0 := by
      have e1 : (a : ℤ) = a' * Nat.gcd a b := by exact_mod_cast h1.symm
      have e2 : (b : ℤ) = b' * Nat.gcd a b := by exact_mod_cast h2.symm
      calc (Nat.gcd a b : ℤ) * ((b' : ℤ) * x - a' * y) = (b' * Nat.gcd a b : ℤ) * x - (a' * Nat.gcd a b : ℤ) * y := by ring
        _ = 0 := by rw [← e1, ← e2]; exact hz
    have hd' : (Nat.gcd a b : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    linarith [(mul_eq_zero.mp hz').resolve_left hd']
  have hdvd : (a' : ℤ) ∣ x := by
    have : (a' : ℤ) ∣ b' * x := ⟨y, e⟩
    exact IsCoprime.dvd_of_dvd_mul_left (Nat.isCoprime_iff_coprime.mpr hco) this
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨k, ?_⟩
  have hy : y = k * b' := by
    rw [hk] at e
    have : (a' : ℤ) * (y - k * b') = 0 := by linarith
    linarith [(mul_eq_zero.mp this).resolve_left ha0.ne']
  simp only [unit, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  exact ⟨by rw [hk, mul_comm], hy⟩

/-- **The end of a tube is a listed cap**: `N` a 6-net, `Z` a tube of one of the twelve types of length at least `a + b`, the
end at height 0 tight and its closed piece within the size bound. -/
theorem listed {seeds : ℕ → List (List (ℕ × ℕ × ℕ))} (hcov : ∀ n, 4 ≤ n → n ≤ 33 → Covers (gen seeds) n)
    (hnet : ∀ n, 4 ≤ n → n ≤ 33 → ∀ F ∈ gen seeds n, NC.netCheckE n F = true) (hmark : MarkCert seeds) (hsp : Splice)
    {D : Σ a b, TubeData a b} (hD : D ∈ twelve) {n : ℕ} {N : Chambers.Net n} (h6 : N.SixNet) {T : ℕ} {ε : ℤ}
    (Z : NetTube N (per D.1 D.2.1) T ε) {K₀ K₁ : Finset (Fin n)} (hE : Z.Ends K₀ K₁) (hL : Z.LowEnd K₀) (hT : D.1 + D.2.1 ≤ T)
    (hK : 2 * K₀.card ≤ endBound D.1 D.2.1) :
    ∃ (i : ℕ) (X : Cap D.1 D.2.1) (κ : ℕ → Fin n) (m : ℤ), D.2.2.caps[i]? = some X ∧ CapAt Z K₀ X κ m := by
  obtain ⟨n', M, ε', Z', K₀', K₁', e, hM6, hE', he, hn'⟩ := hsp D hD n N h6 T ε Z K₀ K₁ hE hL hT hK
  have hty := twelve_types D hD
  obtain ⟨hb, ha, hba⟩ := markBound_le _ hty
  have hab : 0 < D.1 + D.2.1 := by simp only at ha; omega
  -- the auxiliary net is listed
  have hMt := isNet_toT M hM6
  have h4 : 4 ≤ n' := card_verts_toT M ▸ hMt.four_le_card
  have h33 : n' ≤ 33 := hn'.trans hb
  obtain ⟨F, hF, hiso⟩ := hcov n' h4 h33 (Fin n') (toT M) hMt (card_verts_toT M)
  obtain ⟨M', hMF, hM6', hMiso⟩ := netCheckE_sound (hnet n' h4 h33 F hF)
  haveI : Nonempty (Fin n') := ⟨Z'.φ 0⟩
  obtain ⟨g, s, hg⟩ := exists_carry hM6 hM6' (hiso.trans hMiso.symm)
  -- move the origin to a vertex of degree other than 6
  obtain ⟨z, hz, hdz⟩ := (hg.tube Z').end0
  obtain ⟨k, rfl⟩ := exists_unit ha hz
  obtain ⟨hS, htop⟩ := steps_ok _ hty
  obtain ⟨i, X, κ, m, hX, hC⟩ := capAt_of_marks hab (caps := D.2.2.caps) hMF hS htop (hmark D hD n' h4 hn' F hF)
    (trans (hg.tube Z') (k • unit D.1 D.2.1) (height_unit _ _ k)) (by
      change (Chambers.linkOf M'.faces ((hg.tube Z').φ ((0, 0) + k • unit D.1 D.2.1))).length ≠ 6
      rwa [show ((0 : ℤ), (0 : ℤ)) + k • unit D.1 D.2.1 = k • unit D.1 D.2.1 from zero_add _]) (trans_ends (hg.ends hE'))
  obtain ⟨κ', hC'⟩ := CapAt.pull hab hT (he.carry hg) hC.of_trans
  exact ⟨i, X, κ', m + k, hX, hC'⟩

end Tetvol.Handoff
