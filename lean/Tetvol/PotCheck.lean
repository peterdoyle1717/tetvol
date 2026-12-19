import Tetvol.Potential
import Tetvol.Glue
import TetvolCore.Eval

/-!
# The leaf checker (spec L3, M4): an integer potential certifies a lower bound for tetvol

The certificate of `check_pot.py`: integers `r a b c` on triples `a < b < c` of vertices below `n`, and `M > 0`, with
`|r b c d − r a c d + r a b d − r a b c| ≤ M` for all `a < b < c < d < n` (`potOK`, decided by running through the
quadruples). Then `ρ = r / M`, extended to sets of three by sorting, is a good potential, and for a net whose
vertices lie below `n`, `|S| / M ≤ tetvol`, where `S = Σ_faces sign(face) · r(sorted face)` (`potValue`): weak
duality (`Tetvol/Potential.lean`). Faces are taken as given; `tsign` is the sign of the permutation sorting a face.
-/

namespace Tetvol
open Taut TetvolCore


/-- `r` read on a set of three numbers, through its sorted list (`0` on other sets) -/
def R3 (r : ℕ → ℕ → ℕ → ℤ) (s : Finset ℕ) : ℤ :=
  match s.sort (· ≤ ·) with
  | [a, b, c] => r a b c
  | _ => 0

/-- every quadruple `a < b < c < d < n` has `|r b c d − r a c d + r a b d − r a b c| ≤ M` -/
def potOK (n M : ℕ) (r : ℕ → ℕ → ℕ → ℤ) : Bool :=
  (List.range n).all fun d => (List.range d).all fun c => (List.range c).all fun b => (List.range b).all fun a =>
    decide (|r b c d - r a c d + r a b d - r a b c| ≤ (M : ℤ))

/-- the value of the integer potential on the net -/
def potValue (r : ℕ → ℕ → ℕ → ℤ) (F : List (ℕ × ℕ × ℕ)) : ℤ :=
  ∑ f ∈ F.toFinset, tsign f.1 f.2.1 f.2.2 * R3 r {f.1, f.2.1, f.2.2}

/-! ## Orientation of a sorted triple -/

lemma ori_of_lt {V : Type*} [LinearOrder V] {a b c : V} (hab : a < b) (hbc : b < c) :
    ori a b c = Finsupp.single {a, b, c} 1 := by
  have hb : b ∉ ({c} : Finset V) := by simp [hbc.ne]
  have ha : a ∉ ({b, c} : Finset V) := by simp [hab.ne, (hab.trans hbc).ne]
  have h1 : sgn b ({c} : Finset V) = 1 := by
    simp only [sgn, cnt]
    rw [Finset.filter_singleton, if_neg (not_lt.mpr hbc.le)]; simp
  have h2 : sgn a ({b, c} : Finset V) = 1 := by
    simp only [sgn, cnt]
    have : ({b, c} : Finset V).filter (· < a) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and, not_lt]
      rintro (rfl | rfl) <;> [exact hab.le; exact (hab.trans hbc).le]
    rw [this]; simp
  simp only [ori, cone_single, coneGen, if_neg hb, h1, one_smul, if_neg ha, h2]

lemma ori_eq_tsign {a b c : ℕ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ori a b c = tsign a b c • (Finsupp.single {a, b, c} 1 : Chain ℕ) := by
  have e1 : ({a, c, b} : Finset ℕ) = {a, b, c} := by ext; simp; tauto
  have e2 : ({c, a, b} : Finset ℕ) = {a, b, c} := by ext; simp; tauto
  have e3 : ({b, a, c} : Finset ℕ) = {a, b, c} := by ext; simp; tauto
  have e4 : ({b, c, a} : Finset ℕ) = {a, b, c} := by ext; simp; tauto
  have e5 : ({c, b, a} : Finset ℕ) = {a, b, c} := by ext; simp; tauto
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
    rcases lt_or_gt_of_ne hac with h3 | h3
  · rw [ori_of_lt h1 h2, tsign, if_pos (by omega), one_smul]
  · omega
  · -- a < c < b
    rw [ori_swap23 a c b, ori_of_lt h3 h2, e1, tsign, if_neg (by omega)]; simp
  · -- c < a < b
    rw [ori_cycle c a b, ori_of_lt h3 h1, e2, tsign, if_pos (by omega), one_smul]
  · -- b < a < c
    rw [ori_swap12 b a c, ori_of_lt h1 h3, e3, tsign, if_neg (by omega)]; simp
  · -- b < c < a
    rw [← ori_cycle a b c, ori_of_lt h2 h3, e4, tsign, if_pos (by omega), one_smul]
  · omega
  · -- c < b < a
    have : ori a b c = -ori c b a := by rw [ori_swap12 b c a, ori_cycle a b c, neg_neg]
    rw [this, ori_of_lt h2 h1, e5, tsign, if_neg (by omega)]; simp

lemma tet_of_lt {V : Type*} [LinearOrder V] {a b c d : V} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    tet a b c d = Finsupp.single {a, b, c, d} 1 := by
  have ha : a ∉ ({b, c, d} : Finset V) := by
    simp [hab.ne, (hab.trans hbc).ne, (hab.trans (hbc.trans hcd)).ne]
  have h2 : sgn a ({b, c, d} : Finset V) = 1 := by
    simp only [sgn, cnt]
    have : ({b, c, d} : Finset V).filter (· < a) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and, not_lt]
      rintro (rfl | rfl | rfl) <;> [exact hab.le; exact (hab.trans hbc).le; exact (hab.trans (hbc.trans hcd)).le]
    rw [this]; simp
  rw [tet, ori_of_lt hbc hcd, cone_single, coneGen, if_neg ha, h2]; simp

lemma cobdry_of_lt {V : Type*} [LinearOrder V] (φ : Finset V → ℚ) {a b c d : V} (hab : a < b) (hbc : b < c)
    (hcd : c < d) : cobdry φ {a, b, c, d} = φ {b, c, d} - φ {a, c, d} + φ {a, b, d} - φ {a, b, c} := by
  rw [← pair_bdryGen, ← one_smul ℤ (bdryGen _), ← bdry_single, ← tet_of_lt hab hbc hcd, bdry_tet]
  simp only [map_sub, map_add, ori_of_lt hbc hcd, ori_of_lt (hab.trans hbc) hcd, ori_of_lt hab (hbc.trans hcd),
    ori_of_lt hab hbc, pair_single, Int.cast_one, one_mul]

lemma R3_of_lt (r : ℕ → ℕ → ℕ → ℤ) {a b c : ℕ} (hab : a < b) (hbc : b < c) : R3 r {a, b, c} = r a b c := by
  have : ({a, b, c} : Finset ℕ).sort (· ≤ ·) = [a, b, c] := by
    rw [Finset.sort_insert (fun x y : ℕ => x ≤ y) (fun x hx => by simp at hx; omega) (by simp; omega),
      Finset.sort_insert (fun x y : ℕ => x ≤ y) (fun x hx => by simp at hx; omega) (by simp; omega),
      Finset.sort_singleton]
  simp [R3, this]

/-- a set of four numbers, sorted -/
lemma exists_sorted4 {t : Finset ℕ} (ht : t.card = 4) :
    ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ t = {a, b, c, d} := by
  have hl : (t.sort (· ≤ ·)).length = 4 := by rw [Finset.length_sort, ht]
  have hs : List.Pairwise (· < ·) (t.sort (· ≤ ·)) :=
    ((Finset.pairwise_sort t (· ≤ ·)).and (Finset.sort_nodup t (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2
  have he := Finset.sort_toFinset (· ≤ ·) (s := t)
  match h : t.sort (· ≤ ·), hl with
  | [a, b, c, d], _ =>
    rw [h] at hs he
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hs
    refine ⟨a, b, c, d, hs.1.1, hs.2.1.1, hs.2.2.1, ?_⟩
    rw [← he]; simp

lemma potOK_spec {n M : ℕ} {r : ℕ → ℕ → ℕ → ℤ} (h : potOK n M r = true) {a b c d : ℕ} (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hd : d < n) : |r b c d - r a c d + r a b d - r a b c| ≤ (M : ℤ) := by
  simp only [potOK, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h d hd c hcd b hbc a hab

/-- **The leaf checker.** If an integer potential passes `potOK n M r` with `M > 0` and the net's vertices lie
below `n`, then `|S| / M ≤ tetvol`, `S = potValue r F`. -/
theorem abs_potValue_le_tetvol {n M : ℕ} (hM : 0 < M) {r : ℕ → ℕ → ℕ → ℤ} {F : List (ℕ × ℕ × ℕ)}
    (hN : IsNet (netOf F)) (hn : ∀ f ∈ F, f.1 < n ∧ f.2.1 < n ∧ f.2.2 < n) (hok : potOK n M r = true) :
    |(potValue r F : ℚ)| / M ≤ tetvol (netOf F) := by
  set φ : Finset ℕ → ℚ := fun s => (R3 r s : ℚ) / M with hφdef
  have hMq : (0 : ℚ) < M := by exact_mod_cast hM
  have hpair : pair φ (netOf F).chain = (potValue r F : ℚ) / M := by
    simp only [Net.chain, netOf, map_sum, potValue, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun f hf => ?_
    obtain ⟨h1, h2, h3⟩ := hN.distinct f (by simpa [netOf] using hf)
    rw [ori_eq_tsign h1 h2 h3, map_zsmul, pair_single, zsmul_eq_mul]
    simp [hφdef, mul_div_assoc]
  have hgood : ∀ t ⊆ (netOf F).verts, t.card = 4 → |cobdry φ t| ≤ 1 := by
    intro t ht h4
    obtain ⟨a, b, c, d, hab, hbc, hcd, rfl⟩ := exists_sorted4 h4
    have hd : d < n := by
      obtain ⟨f, hf, hdf⟩ := mem_verts_netOf.mp (ht (show d ∈ ({a, b, c, d} : Finset ℕ) by simp))
      have := hn f hf
      simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hdf
      rcases hdf with h | h | h <;> omega
    rw [cobdry_of_lt φ hab hbc hcd]
    simp only [hφdef, R3_of_lt r hbc hcd, R3_of_lt r (hab.trans hbc) hcd, R3_of_lt r hab (hbc.trans hcd),
      R3_of_lt r hab hbc]
    rw [show (r b c d : ℚ) / M - r a c d / M + r a b d / M - r a b c / M
        = ((r b c d - r a c d + r a b d - r a b c : ℤ) : ℚ) / M by push_cast; ring, abs_div,
      abs_of_pos hMq, div_le_one hMq]
    exact_mod_cast potOK_spec hok hab hbc hcd hd
  have := abs_pair_le_tetvol φ hN hgood
  rwa [hpair, abs_div, abs_of_pos hMq] at this

/-- the integer form used for the leaves: `⌈|S| / M⌉ ≤ tetvol` -/
theorem ceil_potValue_le_tetvol {n M : ℕ} (hM : 0 < M) {r : ℕ → ℕ → ℕ → ℤ} {F : List (ℕ × ℕ × ℕ)}
    (hN : IsNet (netOf F)) (hn : ∀ f ∈ F, f.1 < n ∧ f.2.1 < n ∧ f.2.2 < n) (hok : potOK n M r = true) :
    ⌈(|(potValue r F : ℚ)| / M)⌉ ≤ (tetvol (netOf F) : ℤ) :=
  Int.ceil_le.mpr (by exact_mod_cast abs_potValue_le_tetvol hM hN hn hok)

end Tetvol
