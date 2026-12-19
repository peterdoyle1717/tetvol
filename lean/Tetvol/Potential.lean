import Tetvol.Basic

/-!
# Weak duality for tetvol (spec L3, M4)

A volume potential is a function `φ` from sets of vertices to `ℚ`, read on triangles; its coboundary on a set `t` is
`δφ t = Σ_{x ∈ t} sgn x t · φ (t \ {x})`, on `a < b < c < d` the familiar `φ(bcd) − φ(acd) + φ(abd) − φ(abc)` (taut's
boundary convention). The pairing of a chain `X` with `φ` is `Σ_s X s · φ s`. If `|δφ t| ≤ 1` for every four
vertices of a closed pure 2-chain `X`, then `pair φ X ≤ Zvol X` (Doyle, Ellison and Wang, Lemma 8): pair `φ` with an
optimal filling `M`, `pair φ (bdry M) = Σ_t M t · δφ t ≤ Σ_t |M t| = nrm M`. For a net, `pair φ N.chain ≤ tetvol N`,
and since tetvol is an integer, `⌈pair φ N.chain⌉ ≤ tetvol N`.
-/

namespace Tetvol
open Taut

variable {V : Type*} [LinearOrder V]

/-- the pairing of chains with a potential `φ`, a `ℤ`-linear map to `ℚ` -/
noncomputable def pair (φ : Finset V → ℚ) : Chain V →ₗ[ℤ] ℚ := Finsupp.linearCombination ℤ φ

/-- the coboundary of a potential on a set of vertices -/
def cobdry (φ : Finset V → ℚ) (t : Finset V) : ℚ := ∑ x ∈ t, (sgn x t : ℚ) * φ (t.erase x)

lemma pair_apply (φ : Finset V → ℚ) (X : Chain V) : pair φ X = ∑ s ∈ X.support, (X s : ℚ) * φ s := by
  simp [pair, Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul]

lemma pair_single (φ : Finset V → ℚ) (s : Finset V) (c : ℤ) : pair φ (Finsupp.single s c) = c * φ s := by
  simp [pair, zsmul_eq_mul]

lemma pair_bdryGen (φ : Finset V → ℚ) (t : Finset V) : pair φ (bdryGen t) = cobdry φ t := by
  simp only [bdryGen, map_sum, map_zsmul, pair_single, cobdry, zsmul_eq_mul, Int.cast_one, one_mul]

lemma pair_bdry (φ : Finset V → ℚ) (M : Chain V) :
    pair φ (bdry M) = ∑ t ∈ M.support, (M t : ℚ) * cobdry φ t := by
  conv_lhs => rw [← Finsupp.sum_single M]
  rw [Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [bdry_single, map_zsmul, pair_bdryGen, zsmul_eq_mul]

/-- **Weak duality on a filling.** -/
theorem pair_bdry_le_nrm (φ : Finset V → ℚ) (M : Chain V) (h : ∀ t ∈ M.support, |cobdry φ t| ≤ 1) :
    pair φ (bdry M) ≤ nrm M := by
  rw [pair_bdry, nrm, Nat.cast_sum]
  refine Finset.sum_le_sum fun t ht => ?_
  calc (M t : ℚ) * cobdry φ t ≤ |(M t : ℚ) * cobdry φ t| := le_abs_self _
    _ = |(M t : ℚ)| * |cobdry φ t| := abs_mul _ _
    _ ≤ |(M t : ℚ)| * 1 := mul_le_mul_of_nonneg_left (h t ht) (abs_nonneg _)
    _ = ((M t).natAbs : ℚ) := by rw [mul_one, Nat.cast_natAbs, Int.cast_abs]

/-- **Weak duality.** A potential whose coboundary is at most 1 in absolute value on every four vertices of a
closed pure 2-chain `X` bounds `Zvol X` below. -/
theorem pair_le_Zvol (φ : Finset V → ℚ) {X : Chain V} (x : V) (hX : bdry X = 0) (hP : Pure 3 X)
    (hφ : ∀ t ⊆ vert X, t.card = 4 → |cobdry φ t| ≤ 1) : pair φ X ≤ Zvol X := by
  obtain ⟨M, hM, hMn, h4, hv⟩ := exists_optimal_tet_fill x hX hP
  rw [← hMn, ← hM]
  refine pair_bdry_le_nrm φ M fun t ht => hφ t (fun v hv' => hv (mem_vert.mpr ⟨t, ht, hv'⟩)) (h4 t ht)

/-- **Weak duality for a net.** -/
theorem pair_le_tetvol (φ : Finset V → ℚ) {N : Net V} (hN : IsNet N)
    (hφ : ∀ t ⊆ N.verts, t.card = 4 → |cobdry φ t| ≤ 1) : pair φ N.chain ≤ tetvol N := by
  obtain ⟨x, -⟩ := hN.verts_nonempty
  exact pair_le_Zvol φ x hN.closed (Net.pure_chain hN) (by rwa [Net.vert_chain hN.distinct hN.inj])

/-- the integer form: `⌈pair φ N.chain⌉ ≤ tetvol N` -/
theorem ceil_pair_le_tetvol (φ : Finset V → ℚ) {N : Net V} (hN : IsNet N)
    (hφ : ∀ t ⊆ N.verts, t.card = 4 → |cobdry φ t| ≤ 1) : ⌈pair φ N.chain⌉ ≤ (tetvol N : ℤ) :=
  Int.ceil_le.mpr (by exact_mod_cast pair_le_tetvol φ hN hφ)

/-- the potential may be used with either sign: `|pair φ N.chain| ≤ tetvol N` -/
theorem abs_pair_le_tetvol (φ : Finset V → ℚ) {N : Net V} (hN : IsNet N)
    (hφ : ∀ t ⊆ N.verts, t.card = 4 → |cobdry φ t| ≤ 1) : |pair φ N.chain| ≤ tetvol N := by
  refine abs_le.mpr ⟨?_, pair_le_tetvol φ hN hφ⟩
  have h := pair_le_tetvol (fun s => -φ s) hN (fun t ht h4 => by
    simpa [cobdry, Finset.sum_neg_distrib, abs_neg] using hφ t ht h4)
  have : pair (fun s => -φ s) N.chain = -pair φ N.chain := by
    rw [pair_apply, pair_apply, ← Finset.sum_neg_distrib]; simp
  linarith

end Tetvol
