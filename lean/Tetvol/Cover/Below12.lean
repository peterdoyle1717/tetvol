import Tetvol.Cover.Assembly

/-! # Below 12 vertices, with every input discharged (spec notes/lean-spec-L7-coverage.md §6, first slice;
G1: notes/codex-consults/2026-12-16-l7-g1i-below12-output.md)

With no seeds, `Seeds5Complete` is vacuous below 12 (a 6-net of minimum degree 5 has at least 12 vertices), so
coverage at the bound 11 needs only the finite `wfE` check of the generated lists at 4–10. One `native_decide`
(`check12_ok`) checks, for every entry of `gen noSeeds n`, 4 ≤ n ≤ 11: `wfE`, the compiled net check, and a census net
with the same checked key (`censusWit`). Hence `below12` (no hypotheses) and `below12_exact`: every 6-net with at most
11 vertices has a census shortfall (this one needs no circumference bound). -/

namespace Tetvol.Bridge
open Taut Chambers TetvolCore TetvolCore.Cover Tetvol.Census

/-- no seeds -/
def noSeeds : ℕ → List (List (ℕ × ℕ × ℕ)) := fun _ => []

/-- a census net has the same checked key as `F` -/
def censusWit (n : ℕ) (F : List (ℕ × ℕ × ℕ)) : Bool :=
  match key n F with
  | some K => census.any fun e => key e.V (e.faces.map val3) == some K
  | none => false

lemma census_nonempty {e : Entry} (he : e ∈ census) : Nonempty (Fin e.V) := by
  obtain ⟨h1, h2, -⟩ := census_sound e he
  have := h1.four_le_card
  rw [h2] at this
  exact ⟨⟨0, by omega⟩⟩

/-- **The census witness of a key match.** -/
theorem census_of_censusWit {n : ℕ} {F : List (ℕ × ℕ × ℕ)} (h : censusWit n F = true) :
    ∃ e ∈ census, NetIso (netOf F) e.net := by
  unfold censusWit at h
  split at h
  · rename_i K hK
    obtain ⟨e, he, hk⟩ := List.any_eq_true.mp h
    have hk' : key e.V (e.faces.map val3) = some K := by simpa using hk
    haveI := census_nonempty he
    exact ⟨e, he, (netIso_of_key_eq hK hk').trans (netIso_map_val3 e.faces).symm⟩
  · simp at h

/-- the finite check at 4–11 vertices -/
def check12 : Bool :=
  (List.range' 4 8).all fun n => (gen noSeeds n).all fun F => wfE n F && NC.netCheckE n F && censusWit n F

theorem check12_ok : check12 = true := by native_decide

lemma check12_spec {n : ℕ} (h4 : 4 ≤ n) (hn : n ≤ 11) {F : List (ℕ × ℕ × ℕ)} (hF : F ∈ gen noSeeds n) :
    wfE n F = true ∧ NC.netCheckE n F = true ∧ censusWit n F = true := by
  have h1 := List.all_eq_true.mp check12_ok n (List.mem_range'_1.mpr ⟨h4, by omega⟩)
  have h2 := List.all_eq_true.mp h1 F hF
  simp only [Bool.and_eq_true] at h2
  exact ⟨h2.1.1, h2.1.2, h2.2⟩

theorem covers12 : ∀ n, 4 ≤ n → n ≤ 11 → Covers (gen noSeeds) n :=
  covers_gen noSeeds 11 (fun _ h1 h2 => (by omega : False).elim)
    (fun _ h1 h2 _ hF => (check12_spec h1 (by omega) hF).1)

theorem entries12 : ∀ n, 4 ≤ n → n ≤ 11 → ∀ F ∈ gen noSeeds n, EntryCert n F := fun _ h1 h2 _ hF =>
  ⟨(check12_spec h1 h2 hF).2.1, fun _ => Or.inl (census_of_censusWit (check12_spec h1 h2 hF).2.2)⟩

/-- **Below 12 vertices, with no hypotheses**: a 6-net of circumference at most 6 is witnessed. -/
theorem below12 {n : ℕ} (N : Chambers.Net n) (h6 : N.SixNet) (hn : n ≤ 11) (hc : N.balLen ≤ 6) :
    Witnessed (toT N) :=
  belowB 11 (gen noSeeds) covers12 entries12 N h6 hn hc

/-- **Every 6-net with at most 11 vertices has a census shortfall.** -/
theorem below12_exact {n : ℕ} (N : Chambers.Net n) (h6 : N.SixNet) (hn : n ≤ 11) :
    ∃ e ∈ census, shortfall (toT N) = 2 * (e.V : ℤ) - 10 - e.t := by
  have hNt := isNet_toT N h6
  have h4 : 4 ≤ n := card_verts_toT N ▸ hNt.four_le_card
  obtain ⟨F, hF, hiso⟩ := covers12 n h4 hn (Fin n) (toT N) hNt (card_verts_toT N)
  obtain ⟨e, he, he'⟩ := census_of_censusWit (check12_spec h4 hn hF).2.2
  obtain ⟨he1, he2, he3⟩ := census_sound e he
  exact ⟨e, he, by rw [NetIso.shortfall_eq hNt he1 (hiso.trans he'), shortfall, he2, he3]⟩

end Tetvol.Bridge
