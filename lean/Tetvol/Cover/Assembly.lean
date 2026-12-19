import Tetvol.Cover.Transfer
import Tetvol.Cover.EntryCert
import Tetvol.Cover.Coverage
import Tetvol.Sporadic
import Tetvol.Census11
import Tetvol.Tube.T21
import Tetvol.Tube.T22
import Tetvol.Tube.T30
import Tetvol.Tube.T31
import Tetvol.Tube.T32
import Tetvol.Tube.T33
import Tetvol.Tube.T40
import Tetvol.Tube.T41
import Tetvol.Tube.T42
import Tetvol.Tube.T50
import Tetvol.Tube.T51
import Tetvol.Tube.T60

/-! # The exact shortfall of every 6-net of circumference at most 6, assembled from named inputs
(spec notes/lean-spec-L7-coverage.md, the goal and §6; G1: notes/codex-consults/2026-12-16-l7-g1h-assembly-output.md)

Inputs, each a named proposition, none asserting the conclusion:
- `Covers L n` (set coverage): every 6-net with `n` vertices is isomorphic to an entry of the list `L n`. For the
  generated lists `gen seeds` it is `Tetvol.coverage` under `Seeds5Complete` (buckygen) and the finite `wfE` check.
- `EntryCert n F` (one entry): `F` passes the compiled net check, and if the circumference search accepts it, it is
  isomorphic to a census net, a sporadic net or a capped gluing (`Witnessed`). Its finite form is the chunk check of
  §6 (key lookup in a witness table), to be run on doob.
- `LargeGluing`: at 42 or more vertices, a 6-net of circumference at most 6 is a capped gluing (Chambers' side).
- `CappedExact`: the twelve statements `Capped.capped21 … capped60`, proved with no hypothesis in Capped.lean but
  built only on doob.

`below42`: under coverage and the entry certificates, every Chambers 6-net with at most 41 vertices and circumference
at most 6 is `Witnessed`. `witnessed_all` adds `LargeGluing`; `shortfall_exact` adds `CappedExact` and gives the
exact shortfall. -/

namespace Tetvol.Bridge
open Taut Chambers TetvolCore TetvolCore.Cover Tetvol.Census

/-- the twelve tube types -/
def twelve : List (Σ a b, TubeData a b) :=
  [⟨2, 1, Tube.D21⟩, ⟨2, 2, Tube.D22⟩, ⟨3, 0, Tube.D30⟩, ⟨3, 1, Tube.D31⟩, ⟨3, 2, Tube.D32⟩, ⟨4, 0, Tube.D40⟩,
    ⟨4, 1, Tube.D41⟩, ⟨3, 3, Tube.D33⟩, ⟨4, 2, Tube.D42⟩, ⟨5, 0, Tube.D50⟩, ⟨5, 1, Tube.D51⟩, ⟨6, 0, Tube.D60⟩]

section defs
variable {V : Type} [LinearOrder V]

/-- `N` is a capped tube: a gluing of two listed caps of one of the twelve types at an admissible state (the
hypotheses of `Capped.capped21 … capped60`), a 6-net isomorphic to `N` -/
def CappedGluing (N : Net V) : Prop :=
  ∃ D ∈ twelve, ∃ (i j T s : ℕ) (X Y : Cap D.1 D.2.1) (W : ℕ) (F : List (ℕ × ℕ × ℕ)),
    D.2.2.Adm i j T s ∧ D.2.2.c ≤ T ∧ D.2.2.caps[i]? = some X ∧ D.2.2.caps[j]? = some Y ∧
    glueTSN X Y T s = some (W, F) ∧ IsNet (netOf F) ∧ NetIso N (netOf F)

/-- `N` is a census net, a sporadic net or a capped tube, up to isomorphism -/
def Witnessed (N : Net V) : Prop :=
  (∃ e ∈ census, NetIso N e.net) ∨ (∃ p ∈ Sporadic.allEntries, NetIso N p.1.net) ∨ CappedGluing N

/-- the shortfall of `N` is a listed or certified value -/
def ExactValue (N : Net V) : Prop :=
  (∃ e ∈ census, shortfall N = 2 * (e.V : ℤ) - 10 - e.t) ∨ (∃ p ∈ Sporadic.allEntries, shortfall N = p.2) ∨
    (∃ D ∈ twelve, ∃ i j T s : ℕ, D.2.2.Gcert i j T s = some (shortfall N))

end defs

/-- **Set coverage**: every 6-net with `n` vertices is isomorphic to an entry of `L n` -/
def Covers (L : ℕ → List (List (ℕ × ℕ × ℕ))) (n : ℕ) : Prop :=
  ∀ (V : Type) [LinearOrder V] (N : Net V), IsNet N → N.verts.card = n → ∃ F ∈ L n, NetIso N (netOf F)

/-- **The certificate of one entry** -/
def EntryCert (n : ℕ) (F : List (ℕ × ℕ × ℕ)) : Prop :=
  NC.netCheckE n F = true ∧ (TetvolCore.Circ.circExec n F = true → Witnessed (netOf F))

/-- **Chambers' side**: from 42 vertices, a 6-net of circumference at most 6 is a capped tube -/
def LargeGluing : Prop :=
  ∀ n, 42 ≤ n → ∀ N : Chambers.Net n, N.SixNet → N.balLen ≤ 6 → CappedGluing (toT N)

/-- **The twelve capped-tube theorems** (`Capped.capped21 … capped60`) -/
def CappedExact : Prop :=
  ∀ D ∈ twelve, ∀ (W i j T s : ℕ) (X Y : Cap D.1 D.2.1) (F : List (ℕ × ℕ × ℕ)), D.2.2.Adm i j T s → D.2.2.c ≤ T →
    D.2.2.caps[i]? = some X → D.2.2.caps[j]? = some Y → glueTSN X Y T s = some (W, F) → IsNet (netOf F) →
    D.2.2.Gcert i j T s = some (shortfall (netOf F))

/-! ## Face lists over `Fin n` read through `Fin.val` -/

lemma finL_map_val3 {n : ℕ} (G : List (Chambers.Tri n)) : finL n (G.map val3) = G := by
  induction G with
  | nil => rfl
  | cons x G ih =>
    obtain ⟨a, b, c⟩ := x
    simp only [List.map_cons, finL, List.filterMap_cons, val3, Fin.is_lt, and_self, dif_pos] at ih ⊢
    exact congrArg _ ih

lemma allLt_map_val3 {n : ℕ} (G : List (Chambers.Tri n)) : allLt n (G.map val3) = true := by
  simp [allLt, val3]

/-- the net of a face list over `Fin n` is isomorphic to its reading over ℕ -/
lemma netIso_map_val3 {n : ℕ} (G : List (Chambers.Tri n)) :
    NetIso (⟨G.toFinset⟩ : Net (Fin n)) (netOf (G.map val3)) := by
  have h := netIso_finL (allLt_map_val3 G)
  rwa [finL_map_val3] at h

/-! ## Transport along isomorphisms -/

lemma Witnessed.of_iso {V W : Type} [LinearOrder V] [LinearOrder W] {N : Net V} {M : Net W} (h : NetIso N M)
    (hw : Witnessed M) : Witnessed N := by
  rcases hw with ⟨e, he, hi⟩ | ⟨p, hp, hi⟩ | ⟨D, hD, i, j, T, s, X, Y, W', F, h1, h2, h3, h4, h5, h6, hi⟩
  · exact Or.inl ⟨e, he, h.trans hi⟩
  · exact Or.inr (Or.inl ⟨p, hp, h.trans hi⟩)
  · exact Or.inr (Or.inr ⟨D, hD, i, j, T, s, X, Y, W', F, h1, h2, h3, h4, h5, h6, h.trans hi⟩)

/-- **The exact value of a witnessed 6-net.** -/
theorem exactValue_of_witnessed (hcap : CappedExact) {V : Type} [LinearOrder V] {N : Net V} (hN : IsNet N)
    (hw : Witnessed N) : ExactValue N := by
  rcases hw with ⟨e, he, hi⟩ | ⟨p, hp, hi⟩ | ⟨D, hD, i, j, T, s, X, Y, W', F, h1, h2, h3, h4, h5, h6, hi⟩
  · obtain ⟨he1, he2, he3⟩ := census_sound e he
    refine Or.inl ⟨e, he, ?_⟩
    rw [NetIso.shortfall_eq hN he1 hi, shortfall, he2, he3]
  · obtain ⟨hp1, -, -, hp4⟩ := Sporadic.sporadic_sound p hp
    exact Or.inr (Or.inl ⟨p, hp, by rw [NetIso.shortfall_eq hN hp1 hi, hp4]⟩)
  · refine Or.inr (Or.inr ⟨D, hD, i, j, T, s, ?_⟩)
    rw [NetIso.shortfall_eq hN h6 hi]
    exact hcap D hD W' i j T s X Y F h1 h2 h3 h4 h5 h6

/-! ## Assembly -/

/-- **Below a bound `B`**, from coverage and the entry certificates. -/
theorem belowB (B : ℕ) (L : ℕ → List (List (ℕ × ℕ × ℕ))) (hcov : ∀ n, 4 ≤ n → n ≤ B → Covers L n)
    (hent : ∀ n, 4 ≤ n → n ≤ B → ∀ F ∈ L n, EntryCert n F) {n : ℕ} (N : Chambers.Net n) (h6 : N.SixNet)
    (hn : n ≤ B) (hc : N.balLen ≤ 6) : Witnessed (toT N) := by
  have hNt := isNet_toT N h6
  have h4 : 4 ≤ n := card_verts_toT N ▸ hNt.four_le_card
  obtain ⟨F, hF, hiso⟩ := hcov n h4 hn (Fin n) (toT N) hNt (card_verts_toT N)
  obtain ⟨hnc, hw⟩ := hent n h4 hn F hF
  obtain ⟨M, hMF, hM6, hMiso⟩ := netCheckE_sound hnc
  haveI : Nonempty (Fin n) := M.connected.nonempty
  have hNM : NetIso (toT N) (toT M) := hiso.trans hMiso.symm
  have hMc : M.balLen ≤ 6 := balLen_eq_of_netIso N M h6 hM6 hNM ▸ hc
  exact (hw (circExec_complete M hMF hM6 hMc)).of_iso hiso

/-- coverage of the generated lists below `B`, under `Seeds5Complete` and the finite `wfE` check below `B` -/
theorem covers_gen (seeds : ℕ → List (List (ℕ × ℕ × ℕ))) (B : ℕ)
    (hs : ∀ n, 12 ≤ n → n ≤ B → Seeds5Complete seeds n)
    (hwf : ∀ m, 4 ≤ m → m < B → ∀ F ∈ gen seeds m, wfE m F = true) :
    ∀ n, 4 ≤ n → n ≤ B → Covers (gen seeds) n := fun n h4 hn V _ N' hN' hc' =>
  coverage seeds B hs n h4 hn (fun m h1 h2 => hwf m h1 (by omega)) V N' hN' hc'

/-- **Below 42 vertices**, from coverage and the entry certificates. -/
theorem below42 (L : ℕ → List (List (ℕ × ℕ × ℕ))) (hcov : ∀ n, 4 ≤ n → n ≤ 41 → Covers L n)
    (hent : ∀ n, 4 ≤ n → n ≤ 41 → ∀ F ∈ L n, EntryCert n F) {n : ℕ} (N : Chambers.Net n) (h6 : N.SixNet)
    (hn : n ≤ 41) (hc : N.balLen ≤ 6) : Witnessed (toT N) :=
  belowB 41 L hcov hent N h6 hn hc

/-- `below42` for the generated lists, under `Seeds5Complete` and the finite `wfE` check (needed to 40). -/
theorem below42_gen (seeds : ℕ → List (List (ℕ × ℕ × ℕ)))
    (hs : ∀ n, 12 ≤ n → n ≤ 41 → Seeds5Complete seeds n)
    (hwf : ∀ m, 4 ≤ m → m ≤ 40 → ∀ F ∈ gen seeds m, wfE m F = true)
    (hent : ∀ n, 4 ≤ n → n ≤ 41 → ∀ F ∈ gen seeds n, EntryCert n F) {n : ℕ} (N : Chambers.Net n)
    (h6 : N.SixNet) (hn : n ≤ 41) (hc : N.balLen ≤ 6) : Witnessed (toT N) :=
  below42 (gen seeds) (covers_gen seeds 41 hs (fun m h1 h2 => hwf m h1 (by omega))) hent N h6 hn hc

/-- **Every size**, with Chambers' `LargeGluing` from 42 vertices. -/
theorem witnessed_all (L : ℕ → List (List (ℕ × ℕ × ℕ))) (hcov : ∀ n, 4 ≤ n → n ≤ 41 → Covers L n)
    (hent : ∀ n, 4 ≤ n → n ≤ 41 → ∀ F ∈ L n, EntryCert n F) (hlarge : LargeGluing) {n : ℕ} (N : Chambers.Net n)
    (h6 : N.SixNet) (hc : N.balLen ≤ 6) : Witnessed (toT N) := by
  rcases Nat.lt_or_ge n 42 with h | h
  · exact below42 L hcov hent N h6 (by omega) hc
  · exact Or.inr (Or.inr (hlarge n h N h6 hc))

/-- **The exact shortfall of every 6-net of circumference at most 6**, from the named inputs. -/
theorem shortfall_exact (L : ℕ → List (List (ℕ × ℕ × ℕ))) (hcov : ∀ n, 4 ≤ n → n ≤ 41 → Covers L n)
    (hent : ∀ n, 4 ≤ n → n ≤ 41 → ∀ F ∈ L n, EntryCert n F) (hlarge : LargeGluing) (hcap : CappedExact)
    {n : ℕ} (N : Chambers.Net n) (h6 : N.SixNet) (hc : N.balLen ≤ 6) : ExactValue (toT N) :=
  exactValue_of_witnessed hcap (isNet_toT N h6) (witnessed_all L hcov hent hlarge N h6 hc)

end Tetvol.Bridge
