import TetvolFinal

/-!
# Tetmaximal 6-nets of sweepgirth at most six

The classification uses the exact census and sporadic values and the capped-tube tables.
A long tube contributes precisely when its type is (5,1) or (6,0) and its cap pair, shift
and length residue give a zero table value and zero period increment.
-/

namespace Tetvol
open Taut TetvolCore Census Bridge

variable {V W : Type*} [LinearOrder V] [LinearOrder W]

/-- The maximum degree among the vertices of a net. -/
def Net.maxDegree (N : Net V) : ℕ := N.verts.sup N.deg

/-- Coning from a maximum-degree vertex attains the tetrahedral volume. -/
def IsTetmaximal (N : Net V) : Prop :=
  tetvol N = 2 * N.verts.card - 4 - N.maxDegree

private theorem IsNet.cone_norm_add {N : Net V} (hN : IsNet N) (x : V) :
    nrm (cone x N.chain) + N.deg x + 4 = 2 * N.verts.card := by
  rw [← Net.deg_chain hN x, nrm_cone_add_deg, Net.nrm_chain hN]
  exact (two_mul_card_verts hN.sphere).symm

/-- Coning at a vertex of maximum degree attains the coning bound. -/
theorem IsNet.best_cone {N : Net V} (hN : IsNet N) :
    ∃ x ∈ N.verts, N.deg x = N.maxDegree ∧
      nrm (cone x N.chain) = 2 * N.verts.card - 4 - N.maxDegree := by
  obtain ⟨x, hx, hdeg⟩ := Finset.exists_mem_eq_sup N.verts hN.verts_nonempty N.deg
  have hc := hN.cone_norm_add x
  change N.maxDegree = N.deg x at hdeg
  rw [← hdeg] at hc
  exact ⟨x, hx, hdeg.symm, by omega⟩

theorem IsNet.tetvol_le_best_cone {N : Net V} (hN : IsNet N) :
    tetvol N ≤ 2 * N.verts.card - 4 - N.maxDegree := by
  obtain ⟨x, -, -, hx⟩ := hN.best_cone
  rw [← hx]
  exact Zvol_le_nrm_cone hN.closed

theorem IsNet.isTetmaximal_iff_shortfall {N : Net V} (hN : IsNet N) :
    IsTetmaximal N ↔ shortfall N = (N.maxDegree : ℤ) - 6 := by
  obtain ⟨x, -, hd, hx⟩ := hN.best_cone
  have hc := hN.cone_norm_add x
  rw [hd] at hc
  rw [IsTetmaximal, ← hx, shortfall]
  omega

private theorem IsNet.maxDegree_eq_six {N : Net V} (hN : IsNet N)
    (hn : 12 < N.verts.card) : N.maxDegree = 6 := by
  obtain ⟨x, hx, hd, -⟩ := hN.exists_deg6_notMem (T := ∅) (S := ∅)
    (Finset.empty_subset _) (by simpa using hn)
  exact le_antisymm (Finset.sup_le fun v _ => hN.maxdeg v) (hd ▸ Finset.le_sup (f := N.deg) hx)

private theorem Census.NetIso.maxDegree_le {N : Net V} {M : Net W} (h : NetIso N M) :
    N.maxDegree ≤ M.maxDegree := by
  apply Finset.sup_le
  intro v hv
  obtain ⟨f, -, hverts, -, hd⟩ := h.deg hv
  rw [← hd]
  exact Finset.le_sup (f := M.deg) (hverts ▸ Finset.mem_image_of_mem f hv)

private theorem Census.NetIso.isTetmaximal_iff {N : Net V} {M : Net W} (h : NetIso N M)
    (hN : IsNet N) (hM : IsNet M) : IsTetmaximal N ↔ IsTetmaximal M := by
  obtain ⟨x, -⟩ := hN.verts_nonempty
  haveI : Nonempty V := ⟨x⟩
  have hd := le_antisymm h.maxDegree_le h.symm.maxDegree_le
  rw [hN.isTetmaximal_iff_shortfall, hM.isTetmaximal_iff_shortfall, NetIso.shortfall_eq hN hM h, hd]

/-- The census entries where coning is optimal. -/
def tetmaximalCensus : List Entry :=
  census.filter fun e => e.t == 2 * e.V - 4 - e.net.maxDegree

/-- The sporadic entries where coning is optimal. -/
def tetmaximalSporadics : List (Entry × ℤ) :=
  Sporadic.allEntries.filter fun p => p.2 == (p.1.net.maxDegree : ℤ) - 6

namespace TubeData

variable {a b : ℕ} (D : TubeData a b)

/-- The first-period length in the same residue class as the given length. -/
def baseLength (T : ℕ) : ℕ := D.T1 + (T - D.T1) % D.P

/-- Beyond the first period and the small-degree cases, coning is optimal
exactly in the zero rows that stay zero when another period is added. -/
def tetmaximalState (i j T s Δ : ℕ) : Prop :=
  if T < max 13 (D.T1 + D.P) then
    D.Gcert i j T s = some ((Δ : ℤ) - 6)
  else
    ((a, b) = (5, 1) ∨ (a, b) = (6, 0)) ∧
      D.tab[(i, j, D.baseLength T, s)]? = some 0 ∧ D.slope.getD (i, j, s) 0 = 0

private def periodicTableOK : Bool :=
  D.allStates D.T1 (D.T1 + D.P) fun i j T s =>
    match D.tab[(i, j, T, s)]? with
    | none => true
    | some g =>
      let k := D.slope.getD (i, j, s) 0
      decide (0 ≤ g ∧ 0 ≤ k ∧ (g = 0 → k = 0 → (a, b) = (5, 1) ∨ (a, b) = (6, 0)))

private def tetmaximalCheck : Bool :=
  (D.caps.all fun X => decide (0 ≤ capA6I X)) && D.periodicTableOK

private theorem periodic_zero_iff (hR : D.Range) (hcheck : D.periodicTableOK = true)
    {i j T s : ℕ} (hA : D.Adm i j T s) (hT : D.T1 + D.P ≤ T) :
    D.Gcert i j T s = some 0 ↔
      ((a, b) = (5, 1) ∨ (a, b) = (6, 0)) ∧
        D.tab[(i, j, D.baseLength T, s)]? = some 0 ∧ D.slope.getD (i, j, s) 0 = 0 := by
  let m := (T - D.T1) / D.P
  let r := D.baseLength T
  have hm : 0 < m := Nat.div_pos (by omega) hR.P_pos
  have hrmod : (T - D.T1) % D.P < D.P := Nat.mod_lt _ hR.P_pos
  have hdiv := Nat.mod_add_div (T - D.T1) D.P
  rw [Nat.mul_comm D.P] at hdiv
  have hr : T - m * D.P = r := by unfold r baseLength m; omega
  have hrlo : D.T1 ≤ r := by unfold r baseLength; omega
  have hrhi : r < D.T1 + D.P := by unfold r baseLength; omega
  have hdvd : D.d ∣ r := by
    rw [← hr]
    exact Nat.dvd_sub (Nat.dvd_of_mod_eq_zero hA.hT)
      (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hR.P_dvd) _)
  have hAr : D.Adm i j r s := ⟨hA.hi, hA.hj, Nat.mod_eq_zero_of_dvd hdvd, hA.hs⟩
  unfold periodicTableOK at hcheck
  have hc := D.allStates_spec hcheck hAr hrlo hrhi
  have hge : ¬ T < D.T1 := by omega
  change D.Gcert i j T s = some 0 ↔
    ((a, b) = (5, 1) ∨ (a, b) = (6, 0)) ∧
      D.tab[(i, j, r, s)]? = some 0 ∧ D.slope.getD (i, j, s) 0 = 0
  simp only [Gcert, if_neg hge, ← show m = (T - D.T1) / D.P from rfl, hr]
  cases hg : D.tab[(i, j, r, s)]? with
  | none => simp
  | some g =>
    rw [hg] at hc
    simp only [decide_eq_true_eq] at hc
    simp only [Option.map_some, Option.some.injEq]
    obtain ⟨hg0, hk0, htype⟩ := hc
    have hmZ : 0 < (m : ℤ) := by exact_mod_cast hm
    constructor
    · intro he
      have hk : D.slope.getD (i, j, s) 0 = 0 := by
        by_contra h
        have hpos := mul_pos hmZ (lt_of_le_of_ne hk0 (Ne.symm h))
        omega
      rw [hk, mul_zero, add_zero] at he
      exact ⟨htype he hk, he, hk⟩
    · rintro ⟨-, rfl, hk⟩
      simp [hk]

end TubeData

private theorem tubeCheck_of_mem {D : Σ a b, TubeData a b} (hD : D ∈ twelve) :
    D.2.2.tetmaximalCheck = true := by
  have h : twelve.all (fun E => E.2.2.tetmaximalCheck) = true := by native_decide
  exact List.all_eq_true.mp h D hD

private theorem tubeCert_of_mem {D : Σ a b, TubeData a b} (hD : D ∈ twelve) :
    D.2.2.certOK = true ∧ capsOK D.2.2.caps = true := by
  simp only [twelve, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨Tube.cert21, by decide⟩, ⟨Tube.cert22, by decide⟩, ⟨Tube.cert30, by decide⟩,
    ⟨Tube.cert31, by decide⟩, ⟨Tube.cert32, by decide⟩, ⟨Tube.cert40, by decide⟩,
    ⟨Tube.cert41, by decide⟩, ⟨Tube.cert33, by decide⟩, ⟨Tube.cert42, by decide⟩,
    ⟨Tube.cert50, by decide⟩, ⟨Tube.cert51, by decide⟩, ⟨Tube.cert60, by decide⟩]

private theorem tetmaximalState_iff {N : Net V} (hN : IsNet N)
    {D : Σ a b, TubeData a b} (hD : D ∈ twelve) {i j T s : ℕ} (hA : D.2.2.Adm i j T s)
    {X Y : Cap D.1 D.2.1} (hX : D.2.2.caps[i]? = some X) (hY : D.2.2.caps[j]? = some Y)
    {W : ℕ} {F : List (ℕ × ℕ × ℕ)} (hg : glueTSN X Y T s = some (W, F))
    (hi : NetIso N (netOf F)) :
    D.2.2.tetmaximalState i j T s N.maxDegree ↔ D.2.2.Gcert i j T s = some ((N.maxDegree : ℤ) - 6) := by
  unfold TubeData.tetmaximalState
  split_ifs with hshort
  · rfl
  obtain ⟨hcert, hcaps⟩ := tubeCert_of_mem hD
  let E := D.2.2
  have hR := E.range_of (E.certOK_parts hcert).2.1
  obtain ⟨hu, -, -⟩ := E.locOK_parts (E.locOK_of hcert)
  have hXl := List.mem_of_getElem? hX
  have hYl := List.mem_of_getElem? hY
  obtain ⟨hverts, hW⟩ := glue_verts (E.c_pos hR) X Y _ (capsOK_mem hcaps hXl).1
    (capsOK_mem hcaps hYl).1 (capsOK_mem hcaps hXl).2 hg
  rw [level_wposN hu T (Nat.dvd_of_mod_eq_zero hA.hT) s, ← capA6I_eq, ← capA6I_eq] at hW
  have hcheck := tubeCheck_of_mem hD
  simp only [TubeData.tetmaximalCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcheck
  have harea : 0 ≤ (capA6I X + capA6I Y) / 6 :=
    Int.ediv_nonneg (add_nonneg (hcheck.1 X hXl) (hcheck.1 Y hYl)) (by decide)
  have hcard := hi.card_verts
  rw [hverts, Finset.card_range] at hcard
  have hT₀ : 13 ≤ T := le_trans (le_max_left _ _) (Nat.le_of_not_gt hshort)
  have hT₁ : E.T1 + E.P ≤ T := le_trans (le_max_right _ _) (Nat.le_of_not_gt hshort)
  have hd := hN.maxDegree_eq_six (by omega : 12 < N.verts.card)
  simpa [hd] using (E.periodic_zero_iff hR hcheck.2 hA hT₁).symm

/-- A net in one of the finite catalogues or a capped tube with a qualifying state. -/
def TetmaximalListed (N : Net V) : Prop :=
  (∃ e ∈ tetmaximalCensus, NetIso N e.net) ∨
  (∃ p ∈ tetmaximalSporadics, NetIso N p.1.net) ∨
  ∃ D ∈ twelve, ∃ (i j T s : ℕ) (X Y : Cap D.1 D.2.1) (W : ℕ) (F : List (ℕ × ℕ × ℕ)),
    D.2.2.Adm i j T s ∧ D.2.2.c ≤ T ∧ D.2.2.caps[i]? = some X ∧ D.2.2.caps[j]? = some Y ∧
    glueTSN X Y T s = some (W, F) ∧ IsNet (netOf F) ∧ NetIso N (netOf F) ∧
    D.2.2.tetmaximalState i j T s N.maxDegree

/-- Exactly the tetmaximal 6-nets of sweepgirth at most six, assuming completeness of the enumerated seeds. -/
theorem tetmaximal_sixNet_iff (hs : ∀ n, 12 ≤ n → n ≤ 34 → Seeds5Complete seeds n)
    {n : ℕ} (N : Chambers.Net n) (h6 : N.SixNet) (hc : Chambers.cDisc N ≤ 6) :
    IsTetmaximal (toT N) ↔ TetmaximalListed (toT N) := by
  have hN := isNet_toT N h6
  constructor
  · intro h
    rcases exact_sixNet hs N h6 hc with ⟨e, he, hi, -⟩ | ⟨p, hp, hi, -⟩ |
      ⟨D, hD, i, j, T, s, X, Y, W, F, hA, hT, hX, hY, hg, hF, hi, hval⟩
    · obtain ⟨hE, hV, ht⟩ := census_sound e he
      have heOpt := (hi.isTetmaximal_iff hN hE).mp h
      rw [IsTetmaximal, hV, ht] at heOpt
      exact Or.inl ⟨e, List.mem_filter.mpr ⟨he, beq_iff_eq.mpr heOpt⟩, hi⟩
    · obtain ⟨hP, -, -, hval⟩ := Sporadic.sporadic_sound p hp
      have hpOpt := hP.isTetmaximal_iff_shortfall.mp ((hi.isTetmaximal_iff hN hP).mp h)
      rw [hval] at hpOpt
      exact Or.inr (Or.inl ⟨p, List.mem_filter.mpr ⟨hp, beq_iff_eq.mpr hpOpt⟩, hi⟩)
    · rw [hN.isTetmaximal_iff_shortfall.mp h] at hval
      exact Or.inr (Or.inr ⟨D, hD, i, j, T, s, X, Y, W, F, hA, hT, hX, hY, hg, hF, hi,
        (tetmaximalState_iff hN hD hA hX hY hg hi).mpr hval⟩)
  · rintro (⟨e, he, hi⟩ | ⟨p, hp, hi⟩ |
      ⟨D, hD, i, j, T, s, X, Y, W, F, hA, hT, hX, hY, hg, hF, hi, hval⟩)
    · obtain ⟨he, htet⟩ := List.mem_filter.mp he
      obtain ⟨hE, hV, ht⟩ := census_sound e he
      apply (hi.isTetmaximal_iff hN hE).mpr
      rw [IsTetmaximal, hV, ht]
      exact beq_iff_eq.mp htet
    · obtain ⟨hp, htet⟩ := List.mem_filter.mp hp
      obtain ⟨hP, -, -, hv⟩ := Sporadic.sporadic_sound p hp
      apply (hi.isTetmaximal_iff hN hP).mpr
      rw [hP.isTetmaximal_iff_shortfall, hv]
      exact beq_iff_eq.mp htet
    · have h₁ := (tetmaximalState_iff hN hD hA hX hY hg hi).mp hval
      have h₂ := cappedExact D hD W i j T s X Y F hA hT hX hY hg hF
      rw [← NetIso.shortfall_eq hN hF hi] at h₂
      exact hN.isTetmaximal_iff_shortfall.mpr (Option.some.inj (h₂.symm.trans h₁))

end Tetvol
