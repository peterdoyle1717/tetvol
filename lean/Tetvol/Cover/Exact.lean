import Tetvol.Cover.Assembly
import Chambers.SixNet.Theorem

/-! # The exact value at a net's own witness (spec notes/lean-spec-L7-coverage.md §6a)

`ExactWitness N`: `N` is isomorphic to a census net, a sporadic net or a capped gluing, and its shortfall is the value
certified for that same entry or state. Two forms: `exact41` (at most 41 vertices, no large-net premise) and
`exact_all` (every size, with Chambers' `LargeGluing`). -/

namespace Tetvol.Bridge
open Taut Chambers TetvolCore TetvolCore.Cover Tetvol.Census

/-- `N` has a witness, and the witness's certified value is the shortfall of `N` -/
def ExactWitness {V : Type} [LinearOrder V] (N : Net V) : Prop :=
  (∃ e ∈ census, NetIso N e.net ∧ shortfall N = 2 * (e.V : ℤ) - 10 - e.t) ∨
  (∃ p ∈ Sporadic.allEntries, NetIso N p.1.net ∧ shortfall N = p.2) ∨
  ∃ D ∈ twelve, ∃ (i j T s : ℕ) (X Y : Cap D.1 D.2.1) (W : ℕ) (F : List (ℕ × ℕ × ℕ)),
    D.2.2.Adm i j T s ∧ D.2.2.c ≤ T ∧ D.2.2.caps[i]? = some X ∧ D.2.2.caps[j]? = some Y ∧
    glueTSN X Y T s = some (W, F) ∧ IsNet (netOf F) ∧ NetIso N (netOf F) ∧
    D.2.2.Gcert i j T s = some (shortfall N)

theorem exactWitness_of_witnessed (hcap : CappedExact) {V : Type} [LinearOrder V] {N : Net V} (hN : IsNet N)
    (hw : Witnessed N) : ExactWitness N := by
  rcases hw with ⟨e, he, hi⟩ | ⟨p, hp, hi⟩ | ⟨D, hD, i, j, T, s, X, Y, W', F, h1, h2, h3, h4, h5, h6, hi⟩
  · obtain ⟨he1, he2, he3⟩ := census_sound e he
    exact Or.inl ⟨e, he, hi, by rw [NetIso.shortfall_eq hN he1 hi, shortfall, he2, he3]⟩
  · obtain ⟨hp1, -, -, hp4⟩ := Sporadic.sporadic_sound p hp
    exact Or.inr (Or.inl ⟨p, hp, hi, by rw [NetIso.shortfall_eq hN hp1 hi, hp4]⟩)
  · refine Or.inr (Or.inr ⟨D, hD, i, j, T, s, X, Y, W', F, h1, h2, h3, h4, h5, h6, hi, ?_⟩)
    rw [NetIso.shortfall_eq hN h6 hi]
    exact hcap D hD W' i j T s X Y F h1 h2 h3 h4 h5 h6

/-- every generated entry at 4 to `B` vertices is well formed and certified (the finite certificate) -/
def FiniteCert (seeds : ℕ → List (List (ℕ × ℕ × ℕ))) (B : ℕ) : Prop :=
  ∀ n, 4 ≤ n → n ≤ B → ∀ F ∈ gen seeds n, wfE n F = true ∧ EntryCert n F

/-- from `m` vertices, a 6-net of circumference at most 6 is a capped gluing (Chambers' side; `LargeGluing` at 42) -/
def LargeGluingFrom (m : ℕ) : Prop :=
  ∀ n, m ≤ n → ∀ N : Chambers.Net n, N.SixNet → N.balLen ≤ 6 → CappedGluing (toT N)

lemma largeGluing_iff : LargeGluing ↔ LargeGluingFrom 42 := Iff.rfl

/-- **At most `B` vertices**: the exact shortfall of a 6-net of discrete circumference at most 6, from seed
completeness to `B`, the finite certificate to `B`, and the capped tubes. No large-net premise. (`cDisc = balLen` on
6-nets is Chambers' `Net.sixNet`.) -/
theorem exact_upto {seeds : ℕ → List (List (ℕ × ℕ × ℕ))} {B : ℕ}
    (hs : ∀ n, 12 ≤ n → n ≤ B → Seeds5Complete seeds n) (hfin : FiniteCert seeds B) (hcap : CappedExact)
    {n : ℕ} (N : Chambers.Net n) (h6 : N.SixNet) (hn : n ≤ B) (hc : cDisc N ≤ 6) : ExactWitness (toT N) :=
  exactWitness_of_witnessed hcap (isNet_toT N h6) (belowB B (gen seeds)
    (covers_gen seeds B hs fun m h1 h2 F hF => (hfin m h1 (by omega) F hF).1)
    (fun m h1 h2 F hF => (hfin m h1 h2 F hF).2) N h6 hn ((N.sixNet h6).2.symm.le.trans hc))

/-- **Every size**, with Chambers' side from `B + 1` vertices. -/
theorem exact_all {seeds : ℕ → List (List (ℕ × ℕ × ℕ))} {B : ℕ}
    (hs : ∀ n, 12 ≤ n → n ≤ B → Seeds5Complete seeds n) (hfin : FiniteCert seeds B) (hcap : CappedExact)
    (hlarge : LargeGluingFrom (B + 1)) {n : ℕ} (N : Chambers.Net n) (h6 : N.SixNet) (hc : cDisc N ≤ 6) :
    ExactWitness (toT N) := by
  rcases Nat.lt_or_ge n (B + 1) with h | h
  · exact exact_upto hs hfin hcap N h6 (by omega) hc
  · exact exactWitness_of_witnessed hcap (isNet_toT N h6)
      (Or.inr (Or.inr (hlarge n h N h6 ((N.sixNet h6).2.symm.le.trans hc))))

end Tetvol.Bridge
