import Tetvol.Cover.Lift
import Tetvol.Cover.Base

/-! # Coverage (spec notes/lean-spec-L7-coverage.md §1, §4)

Every 6-net with `n` vertices, `4 ≤ n ≤ B`, is isomorphic to an entry of `gen seeds n`, given that the seeds of each
size `12 ≤ n ≤ B` cover the 6-nets of minimum degree 5 (`Seeds5Complete`, the one named proposition) and that the
entries below `n` are well formed (`wfE`, a finite check). -/

namespace Tetvol
open Taut Census TetvolCore.Cover

/-- the seeds of size `n` cover the 6-nets with `n` vertices and minimum degree 5 -/
def Seeds5Complete (seeds : ℕ → List (List Face)) (n : ℕ) : Prop :=
  ∀ (V : Type) [LinearOrder V] (N : Net V), IsNet N → N.verts.card = n → (∀ v ∈ N.verts, 5 ≤ N.deg v) →
    ∃ k ∈ seeds n, NetIso N (netOf k)

/-- vacuous below 12 -/
theorem seeds5Complete_lt12 (seeds : ℕ → List (List Face)) {n : ℕ} (hn : n < 12) : Seeds5Complete seeds n := by
  intro V _ N hN hc h5
  have := hN.twelve_le_card h5
  omega

lemma gen_four (seeds : ℕ → List (List Face)) : gen seeds 4 = [TetvolCore.Cover.tet] := rfl

lemma gen_succ (seeds : ℕ → List (List Face)) {n : ℕ} (hn : 4 ≤ n) :
    gen seeds (n + 1) = dedup (n + 1) ((gen seeds n).flatMap (children n) ++ seeds (n + 1)) := by
  rw [gen, if_neg (by omega)]

/-- **Coverage.** -/
theorem coverage (seeds : ℕ → List (List Face)) (B : ℕ)
    (hs : ∀ n, 12 ≤ n → n ≤ B → Seeds5Complete seeds n) :
    ∀ n, 4 ≤ n → n ≤ B → (∀ m, 4 ≤ m → m < n → ∀ F ∈ gen seeds m, wfE m F = true) →
      ∀ (V : Type) [LinearOrder V] (N : Net V), IsNet N → N.verts.card = n →
        ∃ F ∈ gen seeds n, NetIso N (netOf F) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro _ _ V _ N hN hc
    exact ⟨TetvolCore.Cover.tet, by rw [gen_four]; exact List.mem_singleton_self _, hN.iso_tet hc⟩
  | succ n hn ih =>
    intro hB hwf V _ N hN hc
    rw [gen_succ seeds hn]
    have lift : ∀ G, G ∈ (gen seeds n).flatMap (children n) ++ seeds (n + 1) → NetIso N (netOf G) →
        ∃ F ∈ dedup (n + 1) ((gen seeds n).flatMap (children n) ++ seeds (n + 1)), NetIso N (netOf F) := by
      intro G hG hiso
      obtain ⟨F, hF, hGF⟩ := dedup_cover (V := n + 1) hG
      exact ⟨F, hF, hiso.trans hGF⟩
    have ih' := ih (by omega) (fun m h1 h2 => hwf m h1 (by omega))
    have child : ∀ F' ∈ gen seeds n, ∀ G ∈ children n F', NetIso N (netOf G) →
        ∃ F ∈ dedup (n + 1) ((gen seeds n).flatMap (children n) ++ seeds (n + 1)), NetIso N (netOf F) :=
      fun F' hF' G hG hiso => lift G (List.mem_append_left _ (List.mem_flatMap.mpr ⟨F', hF', hG⟩)) hiso
    rcases hN.structural (by omega) with ⟨x, a, b, c, hs3, habc, hN', hc'⟩ | ⟨x, y, p, z, q, hs4, hyz, hN', hc'⟩ | h5
    · obtain ⟨F', hF', hiso'⟩ := ih' V _ hN' (by omega)
      obtain ⟨G, hG, hiso⟩ := lift3 hN hs3 habc (wf_of_wfE (hwf n hn (by omega) F' hF')) hiso'
      exact child F' hF' G hG hiso
    · obtain ⟨F', hF', hiso'⟩ := ih' V _ hN' (by omega)
      obtain ⟨G, hG, hiso⟩ := lift4 hN hs4 hyz (wf_of_wfE (hwf n hn (by omega) F' hF')) hiso'
      exact child F' hF' G hG hiso
    · have h12 := hN.twelve_le_card h5
      obtain ⟨k, hk, hiso⟩ := hs (n + 1) (by omega) hB V N hN hc h5
      exact lift k (List.mem_append_right _ hk) hiso

end Tetvol
