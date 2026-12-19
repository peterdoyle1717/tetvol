import TetvolCore.Tube
import Tetvol.DirectBridge

/-! # The value function of the capped tubes (spec notes/lean-spec-L3-M6M7.md)

From the finite certificate `certOK` (TetvolCore/Tube.lean): `Gcert = Rstep` at every admissible state of every
length (`Rstep_all`). -/

namespace Tetvol
open TetvolCore

namespace TubeData
variable {a b : ℕ} (D : TubeData a b)

/-- an admissible state: caps in range, `d ∣ T`, `s < d` -/
structure Adm (i j T s : ℕ) : Prop where
  hi : i < D.n
  hj : j < D.n
  hT : T % D.d = 0
  hs : s < D.d

lemma allStates_spec {lo hi : ℕ} {p : ℕ → ℕ → ℕ → ℕ → Bool} (h : D.allStates lo hi p = true) {i j T s : ℕ}
    (hA : D.Adm i j T s) (hlo : lo ≤ T) (hhi : T < hi) : p i j T s = true := by
  simp only [allStates, lens, List.all_eq_true, List.mem_range, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  exact h i hA.hi j hA.hj T ⟨hhi, hlo, hA.hT⟩ s hA.hs

lemma someEq_iff {x y : Option ℤ} : someEq x y = true ↔ ∃ v, x = some v ∧ y = some v := by
  cases x <;> cases y <;> simp [someEq]
  exact eq_comm

/-- the shift of `Gcert` by a period beyond `T1` -/
lemma Gcert_shift (hP : 0 < D.P) {T : ℕ} (hT : D.T1 ≤ T) (i j s : ℕ) :
    D.Gcert i j (T + D.P) s = (D.Gcert i j T s).map (· + D.slope.getD (i, j, s) 0) := by
  have h1 : ¬ T + D.P < D.T1 := by omega
  have h2 : ¬ T < D.T1 := by omega
  have hm : (T + D.P - D.T1) / D.P = (T - D.T1) / D.P + 1 := by
    rw [show T + D.P - D.T1 = (T - D.T1) + D.P by omega, Nat.add_div_right _ hP]
  have hr : T + D.P - ((T - D.T1) / D.P + 1) * D.P = T - (T - D.T1) / D.P * D.P := by
    rw [Nat.add_mul, one_mul]
    have : (T - D.T1) / D.P * D.P ≤ T - D.T1 := Nat.div_mul_le_self _ _
    omega
  simp only [Gcert, h1, h2, if_false, hm, hr, Option.map_map]
  congr 1
  funext x
  simp only [Function.comp_apply]
  push_cast
  ring


/-! ## Reading the certificate -/

lemma certOK_parts (h : D.certOK = true) : D.movesOK = true ∧ D.rangeOK = true ∧ D.recOK = true ∧
    D.coverOK = true ∧ D.periodOK = true ∧ D.domOK = true := by
  simp only [certOK, Bool.and_eq_true] at h
  tauto

/-- what `rangeOK` says -/
structure Range : Prop where
  P_pos : 0 < D.P
  P_dvd : D.P % D.d = 0
  T0_dvd : D.T0 % D.d = 0
  T1_dvd : D.T1 % D.d = 0
  c_T0 : D.c ≤ D.T0
  T0_T1 : D.T0 ≤ D.T1
  fam : ∀ f, D.fam = some f → f.Tfam ≤ D.T1 ∧ (f.D = 0 ∨ D.P % f.D = 0)
  mv : ∀ m, some m ∈ D.mv → D.TV m ≤ D.T1 ∧ ∀ r ∈ m.res, D.T0 + r.2.1 ≤ D.T1

lemma range_of (h : D.rangeOK = true) : D.Range := by
  simp only [rangeOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hP, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨hP, h1, h2, h3, h4, h5, ?_, ?_⟩
  · intro f hf
    rw [hf] at h6
    simpa [Bool.or_eq_true, beq_iff_eq] using h6
  · intro m hm
    have := h7 _ hm
    simpa using this

lemma d_pos (hR : D.Range) : 0 < D.d := by
  rcases Nat.eq_zero_or_pos D.d with h | h
  · have := hR.P_dvd; rw [h, Nat.mod_zero] at this; have := hR.P_pos; omega
  · exact h

/-! ## The dispatch -/

lemma mvAt_eq_some {i T : ℕ} {m : Move} : D.mvAt i T = some m ↔ D.mv[i]? = some (some m) ∧ D.TV m ≤ T := by
  unfold mvAt
  rcases h : D.mv[i]? with _ | _ | m'
  · simp
  · simp
  · dsimp only
    split_ifs with hT
    · constructor
      · rintro ⟨⟩; exact ⟨rfl, hT⟩
      · rintro ⟨⟨⟩, -⟩; rfl
    · constructor
      · rintro ⟨⟩
      · rintro ⟨⟨⟩, h2⟩; exact absurd h2 hT

lemma mem_of_mv {i : ℕ} {m : Move} (h : D.mv[i]? = some (some m)) : some m ∈ D.mv := List.mem_of_getElem? h

lemma term_false_of_mvAt {i T : ℕ} {m : Move} (h : D.mvAt i T = some m) : D.term i = false := by
  rw [mvAt_eq_some] at h; simp [term, h.1]

lemma mvAt_none_of_term {i T : ℕ} (h : D.term i = true) : D.mvAt i T = none := by
  unfold term at h; unfold mvAt; split at h <;> simp_all

lemma famAt_none_left {i j T : ℕ} (h : D.term i = false) : D.famAt i j T = none := by
  unfold famAt; split <;> simp [h]

lemma famAt_none_right {i j T : ℕ} (h : D.term j = false) : D.famAt i j T = none := by
  unfold famAt; split <;> simp [h]

lemma famAt_eq_some {i j T : ℕ} {v : ℤ} : D.famAt i j T = some v ↔
    ∃ f, D.fam = some f ∧ D.term i = true ∧ D.term j = true ∧ f.Tfam ≤ T ∧ f.val (D.Vof i j T) = some v := by
  unfold famAt
  rcases hf : D.fam with _ | f
  · simp
  · dsimp only
    constructor
    · intro h
      split_ifs at h with hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨f, rfl, hc.1.1, hc.1.2, hc.2, h⟩
    · rintro ⟨f', ⟨⟩, h1, h2, h3, h4⟩
      rw [if_pos (by simp [h1, h2, h3])]; exact h4

/-- beyond `T1`, whether a move applies does not depend on the length -/
lemma mvAt_stable (hR : D.Range) {i T T' : ℕ} (hT : D.T1 ≤ T) (hT' : D.T1 ≤ T') : D.mvAt i T = D.mvAt i T' := by
  unfold mvAt
  split
  · rename_i m hm
    have := (hR.mv m (D.mem_of_mv hm)).1
    rw [if_pos (by omega), if_pos (by omega)]
  · rfl

lemma Vof_add {i j T : ℕ} (hi : i < D.n) (hj : j < D.n) (k : ℕ) : D.Vof i j (T + k) = D.Vof i j T + k := by
  unfold Vof
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
  push_cast; ring

/-- the family is defined further out -/
lemma famAt_mono {i j T : ℕ} (hi : i < D.n) (hj : j < D.n) {v : ℤ} (h : D.famAt i j T = some v) (k : ℕ) :
    ∃ f, D.fam = some f ∧ D.famAt i j (T + k) = some ((D.Vof i j T + k - f.v0) / (f.D : ℤ)) ∧
      v = (D.Vof i j T - f.v0) / (f.D : ℤ) := by
  obtain ⟨f, hf, h1, h2, h3, h4⟩ := (D.famAt_eq_some).1 h
  simp only [Fam.val] at h4
  split at h4
  · rename_i hv
    refine ⟨f, hf, (D.famAt_eq_some).2 ⟨f, hf, h1, h2, by omega, ?_⟩, (Option.some.inj h4).symm⟩
    rw [Fam.val, Vof_add D hi hj, if_pos (by omega)]
  · cases h4


/-! ## The maximum -/

lemma maxOpt_some {L : List (Option ℤ)} {M : ℤ} (h : maxOpt L = some M) :
    (∀ o ∈ L, ∃ x, o = some x ∧ x ≤ M) ∧ some M ∈ L := by
  induction L generalizing M with
  | nil => cases h
  | cons x l ih =>
    cases l with
    | nil => simp only [maxOpt] at h; subst h; simp
    | cons y l' =>
      simp only [maxOpt] at h
      rcases hx : x with _ | u <;> rcases ht : maxOpt (y :: l') with _ | v <;>
        simp only [hx, ht, reduceCtorEq] at h
      obtain rfl := Option.some.inj h
      obtain ⟨h1, h2⟩ := ih ht
      refine ⟨?_, ?_⟩
      · intro o ho
        rcases List.mem_cons.1 ho with rfl | ho
        · exact ⟨u, rfl, le_max_left _ _⟩
        · obtain ⟨x', hx', hle⟩ := h1 o ho; exact ⟨x', hx', hle.trans (le_max_right _ _)⟩
      · rcases max_choice u v with hm | hm <;> rw [hm]
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ h2

lemma maxOpt_exists {L : List (Option ℤ)} (hL : L ≠ []) (h : ∀ o ∈ L, ∃ x, o = some x) : ∃ M, maxOpt L = some M := by
  induction L with
  | nil => exact absurd rfl hL
  | cons x l ih =>
    obtain ⟨u, rfl⟩ := h x List.mem_cons_self
    cases l with
    | nil => exact ⟨u, rfl⟩
    | cons y l' =>
      obtain ⟨v, hv⟩ := ih (List.cons_ne_nil _ _) fun o ho => h o (List.mem_cons_of_mem _ ho)
      exact ⟨max u v, by simp only [maxOpt, hv]⟩

lemma maxOpt_of {L : List (Option ℤ)} {M : ℤ} (h : ∀ o ∈ L, ∃ x, o = some x ∧ x ≤ M) (hM : some M ∈ L) :
    maxOpt L = some M := by
  obtain ⟨M', hM'⟩ := maxOpt_exists (List.ne_nil_of_mem hM) fun o ho => (h o ho).imp fun _ h => h.1
  obtain ⟨h1, h2⟩ := maxOpt_some hM'
  obtain ⟨x, hx, hle⟩ := h1 _ hM
  cases hx
  obtain ⟨y, hy, hle'⟩ := h _ h2
  cases hy
  rw [hM', le_antisymm hle' hle]

/-- shifting each value by a slope at most `K`, one maximizing value by exactly `K`, shifts the maximum by `K` -/
lemma maxOpt_shift {α : Type*} {l : List α} {f g : α → Option ℤ} {κ : α → ℤ} {K M : ℤ}
    (hfg : ∀ r ∈ l, g r = (f r).map (· + κ r)) (hκ : ∀ r ∈ l, κ r ≤ K) (hM : maxOpt (l.map f) = some M)
    {r0 : α} (hr0 : r0 ∈ l) (h0 : κ r0 = K) (hf0 : f r0 = some M) : maxOpt (l.map g) = some (M + K) := by
  obtain ⟨h1, -⟩ := maxOpt_some hM
  apply maxOpt_of
  · intro o ho
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ho
    obtain ⟨x, hx, hle⟩ := h1 (f r) (List.mem_map_of_mem hr)
    exact ⟨x + κ r, by rw [hfg r hr, hx]; rfl, add_le_add hle (hκ r hr)⟩
  · exact List.mem_map.2 ⟨r0, hr0, by rw [hfg r0 hr0, hf0, h0]; rfl⟩

/-! ## The moves -/

lemma i_lt_of_mv (hmv : D.movesOK = true) {i : ℕ} {o : Option Move} (h : D.mv[i]? = some o) : i < D.n := by
  simp only [movesOK, Bool.and_eq_true, beq_iff_eq] at hmv
  rw [← hmv.1]; exact (List.getElem?_eq_some_iff.1 h).1

/-- what `movesOK` says about a move's result -/
lemma res_of (hmv : D.movesOK = true) {i : ℕ} {m : Move} (hm : D.mv[i]? = some (some m)) {r : ℕ × ℕ × ℕ}
    (hr : r ∈ m.res) : r.1 < D.n ∧ r.2.1 % D.d = 0 ∧ r.2.2 < D.d ∧
      ∃ X X', D.caps[i]? = some X ∧ D.caps[r.1]? = some X' ∧ (X.deg.length : ℤ) - X'.deg.length + r.2.1 = 1 := by
  have hi := D.i_lt_of_mv hmv hm
  simp only [movesOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hmv
  have h := hmv.2 i hi
  rw [hm] at h
  rcases hX : D.caps[i]? with _ | X
  · rw [hX] at h; simp at h
  · rw [hX] at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h.2 r hr
    refine ⟨h1, h2, h3, X, ?_⟩
    rcases hX' : D.caps[r.1]? with _ | X'
    · rw [hX'] at h4; simp at h4
    · rw [hX'] at h4; exact ⟨X', rfl, rfl, by simpa using h4⟩

lemma le_maxDT {l : List (ℕ × ℕ × ℕ)} {r : ℕ × ℕ × ℕ} (hr : r ∈ l) :
    r.2.1 ≤ l.foldr (fun r acc => max r.2.1 acc) 0 := by
  induction l with
  | nil => cases hr
  | cons x l ih =>
    rcases List.mem_cons.1 hr with rfl | hr
    · exact le_max_left _ _
    · exact (ih hr).trans (le_max_right _ _)

lemma le_TV {m : Move} {r : ℕ × ℕ × ℕ} (hr : r ∈ m.res) : D.c + r.2.1 ≤ D.TV m := by
  have := le_maxDT hr; unfold TV; omega

/-! ## The invariant beyond `T1` -/

/-- the slope of a state -/
abbrev k (i j s : ℕ) : ℤ := D.slope.getD (i, j, s) 0

/-- what holds at every admissible state of length `T ≥ T1`: `Gcert = Rstep` with a value, the state is not direct,
a family state has the family's slope, a move state has a maximizing result of its own slope and no result of larger
slope, a half-turn state has the slope of the reversed pair -/
def Inv (T : ℕ) : Prop := ∀ i j s, D.Adm i j T s →
  D.Gcert i j T s = D.Rstep i j T s ∧ (D.Gcert i j T s).isSome ∧
  (D.famAt i j T ≠ none ∨ D.mvAt i T ≠ none ∨ D.mvAt j T ≠ none) ∧
  (∀ v, D.famAt i j T = some v → ∃ f, D.fam = some f ∧ D.k i j s = ((D.P / f.D : ℕ) : ℤ)) ∧
  (∀ m, D.famAt i j T = none → D.mvAt i T = some m →
     (∀ r ∈ m.res, D.k r.1 j ((s + r.2.2) % D.d) ≤ D.k i j s) ∧
     ∃ r ∈ m.res, D.k r.1 j ((s + r.2.2) % D.d) = D.k i j s ∧ D.resVal m j T s r = D.Gcert i j T s) ∧
  (D.famAt i j T = none → D.mvAt i T = none → D.mvAt j T ≠ none → D.k j i s = D.k i j s)

lemma inv_window (hc : D.certOK = true) {T : ℕ} (h1 : D.T1 ≤ T) (h2 : T < D.T1 + D.P) : D.Inv T := by
  obtain ⟨-, hra, hrec, -, -, hdom⟩ := D.certOK_parts hc
  have hR := D.range_of hra
  intro i j s hA
  have hr := D.allStates_spec hrec hA (le_trans (le_trans hR.c_T0 hR.T0_T1) h1) h2
  rw [if_neg (by have := hR.T0_T1; omega), someEq_iff] at hr
  obtain ⟨v, hv1, hv2⟩ := hr
  have hd := D.allStates_spec hdom hA h1 h2
  refine ⟨hv1.trans hv2.symm, by rw [hv1]; rfl, ?_, ?_, ?_, ?_⟩
  · rcases hfa : D.famAt i j T with _ | w
    · rcases hmi : D.mvAt i T with _ | m
      · rcases hmj : D.mvAt j T with _ | m'
        · simp [hfa, hmi, hmj] at hd
        · simp
      · simp
    · simp
  · intro w hw
    rcases hf : D.fam with _ | f
    · simp [hw, hf] at hd
    · simp only [hw, hf, beq_iff_eq] at hd
      exact ⟨f, rfl, hd⟩
  · intro m hfa hmi
    simp only [hfa, hmi, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq, beq_iff_eq,
      someEq_iff] at hd
    obtain ⟨ha, r, hr, hk, w, hw1, hw2⟩ := hd
    exact ⟨ha, r, hr, hk, hw1.trans hw2.symm⟩
  · intro hfa hmi hmj
    rcases hm : D.mvAt j T with _ | m'
    · exact absurd hm hmj
    · simpa [hfa, hmi, hm] using hd


lemma mod_add_P (hR : D.Range) {T : ℕ} : (T + D.P) % D.d = 0 ↔ T % D.d = 0 := by
  rw [← Nat.dvd_iff_mod_eq_zero, ← Nat.dvd_iff_mod_eq_zero]
  exact Nat.dvd_add_left (Nat.dvd_of_mod_eq_zero hR.P_dvd)

lemma Adm.of_add (hR : D.Range) {i j T s : ℕ} (h : D.Adm i j (T + D.P) s) : D.Adm i j T s :=
  ⟨h.hi, h.hj, (D.mod_add_P hR).1 h.hT, h.hs⟩

/-- `Gcert` is periodic from `T0` on -/
lemma period_all (hc : D.certOK = true) {i j t s : ℕ} (hA : D.Adm i j t s) (ht : D.T0 ≤ t) :
    D.Gcert i j (t + D.P) s = (D.Gcert i j t s).map (· + D.k i j s) := by
  obtain ⟨-, hra, -, -, hper, -⟩ := D.certOK_parts hc
  have hR := D.range_of hra
  rcases lt_or_ge t D.T1 with h | h
  · have hp := D.allStates_spec hper hA ht h
    obtain ⟨v, h1, h2⟩ := (someEq_iff).1 hp
    rw [h1, h2]
  · exact D.Gcert_shift hR.P_pos h i j s

/-- a result of a move applying at `(i, j, T, s)` is an admissible state at length `T − ΔT` -/
lemma adm_child (hmv : D.movesOK = true) (hR : D.Range) {i j T s : ℕ} (hA : D.Adm i j T s) {m : Move}
    (hm : D.mvAt i T = some m) {r : ℕ × ℕ × ℕ} (hr : r ∈ m.res) :
    D.Adm r.1 j (T - r.2.1) ((s + r.2.2) % D.d) ∧ r.2.1 ≤ T := by
  obtain ⟨hm1, hm2⟩ := (D.mvAt_eq_some).1 hm
  obtain ⟨h1, h2, -, -⟩ := D.res_of hmv hm1 hr
  have hle : r.2.1 ≤ T := by have := D.le_TV hr; omega
  refine ⟨⟨h1, hA.hj, ?_, Nat.mod_lt _ (D.d_pos hR)⟩, hle⟩
  rw [← Nat.dvd_iff_mod_eq_zero] at h2 ⊢
  exact Nat.dvd_sub (Nat.dvd_of_mod_eq_zero hA.hT) h2

lemma Rstep_fam {i j T s : ℕ} {v : ℤ} (h : D.famAt i j T = some v) : D.Rstep i j T s = some v := by
  simp [Rstep, h]

lemma Rstep_mv {i j T s : ℕ} {m : Move} (h0 : D.famAt i j T = none) (h : D.mvAt i T = some m) :
    D.Rstep i j T s = maxOpt (m.res.map (D.resVal m j T s)) := by
  simp [Rstep, h0, h]

lemma Rstep_half {i j T s : ℕ} {m : Move} (h0 : D.famAt i j T = none) (h1 : D.mvAt i T = none)
    (h : D.mvAt j T = some m) : D.Rstep i j T s = D.Gcert j i T s := by
  simp [Rstep, h0, h1, h]

lemma Rstep_direct {i j T s : ℕ} (h0 : D.famAt i j T = none) (h1 : D.mvAt i T = none) (h2 : D.mvAt j T = none) :
    D.Rstep i j T s = D.directVal i j T s := by
  simp [Rstep, h0, h1, h2]

/-- the family's increment over a period -/
lemma fam_shift (hR : D.Range) {f : Fam} (hf : D.fam = some f) (x : ℤ) :
    (x + D.P) / (f.D : ℤ) = x / (f.D : ℤ) + ((D.P / f.D : ℕ) : ℤ) := by
  rcases (hR.fam f hf).2 with h | h
  · simp [h]
  · rw [Int.add_ediv_of_dvd_right (Int.natCast_dvd_natCast.2 (Nat.dvd_of_mod_eq_zero h)), Int.natCast_div]

lemma inv_step (hc : D.certOK = true) {T : ℕ} (hT : D.T1 ≤ T) (hI : D.Inv T) : D.Inv (T + D.P) := by
  obtain ⟨hmv, hra, -, -, -, -⟩ := D.certOK_parts hc
  have hR := D.range_of hra
  intro i j s hA'
  have hA := hA'.of_add D hR
  obtain ⟨hG, hsome, hnd, hfam, hmove, hhalf⟩ := hI i j s hA
  have hTP : D.T1 ≤ T + D.P := by omega
  have hshift := D.Gcert_shift hR.P_pos hT i j s
  rcases hfa : D.famAt i j T with _ | v
  · rcases hmi : D.mvAt i T with _ | m
    · rcases hmj : D.mvAt j T with _ | m'
      · simp [hfa, hmi, hmj] at hnd
      · -- the half turn
        have hfa' : D.famAt i j (T + D.P) = none := D.famAt_none_right (D.term_false_of_mvAt hmj)
        have hmi' : D.mvAt i (T + D.P) = none := by rw [← D.mvAt_stable hR hT hTP, hmi]
        have hmj' : D.mvAt j (T + D.P) = some m' := by rw [← D.mvAt_stable hR hT hTP, hmj]
        have hk := hhalf hfa hmi (by simp [hmj])
        have hk' : D.slope.getD (j, i, s) 0 = D.slope.getD (i, j, s) 0 := hk
        have hR' : D.Rstep i j (T + D.P) s = D.Gcert i j (T + D.P) s := by
          rw [D.Rstep_half hfa' hmi' hmj', D.Gcert_shift hR.P_pos hT j i s, hshift, hG, D.Rstep_half hfa hmi hmj,
            hk']
        refine ⟨hR'.symm, ?_, Or.inr (Or.inr (by simp [hmj'])), ?_, ?_, fun _ _ _ => hk⟩
        · rw [hshift]; simpa using hsome
        · intro w hw; rw [hfa'] at hw; cases hw
        · intro m'' _ h; rw [hmi'] at h; cases h
    · -- a move
      have hfa' : D.famAt i j (T + D.P) = none := D.famAt_none_left (D.term_false_of_mvAt hmi)
      have hmi' : D.mvAt i (T + D.P) = some m := by rw [← D.mvAt_stable hR hT hTP, hmi]
      obtain ⟨hle, r0, hr0, hk0, hv0⟩ := hmove m hfa hmi
      obtain ⟨M, hM⟩ := Option.isSome_iff_exists.1 hsome
      have hRT : maxOpt (m.res.map (D.resVal m j T s)) = some M := by rw [← D.Rstep_mv hfa hmi, ← hG, hM]
      have hres : ∀ r ∈ m.res, D.resVal m j (T + D.P) s r =
          (D.resVal m j T s r).map (· + D.k r.1 j ((s + r.2.2) % D.d)) := by
        intro r hr
        obtain ⟨hAc, hle'⟩ := D.adm_child hmv hR hA hmi hr
        have h0 : D.T0 ≤ T - r.2.1 := by
          have := (hR.mv m (D.mem_of_mv ((D.mvAt_eq_some).1 hmi).1)).2 r hr; omega
        simp only [resVal]
        rw [show T + D.P - r.2.1 = (T - r.2.1) + D.P by omega, D.period_all hc hAc h0, Option.map_map,
          Option.map_map]
        congr 1; funext x; simp only [Function.comp_apply]; ring
      have hmax := maxOpt_shift hres hle hRT hr0 hk0 (by rw [hv0, hM])
      have hGP : D.Gcert i j (T + D.P) s = some (M + D.k i j s) := by rw [hshift, hM]; rfl
      refine ⟨by rw [hGP, D.Rstep_mv hfa' hmi', hmax], by rw [hGP]; rfl, Or.inr (Or.inl (by simp [hmi'])), ?_, ?_, ?_⟩
      · intro w hw; rw [hfa'] at hw; cases hw
      · intro m' _ h
        rw [hmi'] at h; cases h
        refine ⟨hle, r0, hr0, hk0, ?_⟩
        rw [hres r0 hr0, hv0, hM, hk0, hGP]; rfl
      · intro _ h; rw [hmi'] at h; cases h
  · -- a family
    obtain ⟨f, hf, hfa', hv⟩ := D.famAt_mono hA.hi hA.hj hfa D.P
    obtain ⟨f', hf', hk⟩ := hfam v hfa
    rw [hf] at hf'; cases hf'
    have hk' : D.slope.getD (i, j, s) 0 = ((D.P / f.D : ℕ) : ℤ) := hk
    have hGP : D.Gcert i j (T + D.P) s = D.Rstep i j (T + D.P) s := by
      rw [hshift, hG, D.Rstep_fam hfa, D.Rstep_fam hfa', hv, hk', Option.map_some,
        show D.Vof i j T + D.P - f.v0 = (D.Vof i j T - f.v0) + D.P by ring, D.fam_shift hR hf]
    refine ⟨hGP, by rw [hGP, D.Rstep_fam hfa']; rfl, Or.inl (by simp [hfa']), fun _ _ => ⟨f, hf, hk⟩, ?_, ?_⟩
    · intro m h; rw [hfa'] at h; cases h
    · intro h; rw [hfa'] at h; cases h

lemma inv_all (hc : D.certOK = true) : ∀ T, D.T1 ≤ T → D.Inv T := by
  obtain ⟨-, hra, -, -, -, -⟩ := D.certOK_parts hc
  have hR := D.range_of hra
  intro T
  induction T using Nat.strong_induction_on with
  | _ T ih =>
    intro hT
    rcases lt_or_ge T (D.T1 + D.P) with h | h
    · exact D.inv_window hc hT h
    · have := D.inv_step hc (T := T - D.P) (by omega) (ih _ (by have := hR.P_pos; omega) (by omega))
      rwa [Nat.sub_add_cancel (by omega)] at this

/-- **`Gcert` satisfies the recursion at every admissible state.** -/
theorem Rstep_all (hc : D.certOK = true) {i j T s : ℕ} (hA : D.Adm i j T s) (hT : D.c ≤ T) :
    D.Gcert i j T s = D.Rstep i j T s := by
  obtain ⟨-, hra, hrec, -, -, -⟩ := D.certOK_parts hc
  have hR := D.range_of hra
  rcases lt_or_ge T D.T1 with h | h
  · have hr := D.allStates_spec hrec hA hT (by omega)
    split_ifs at hr
    · exact beq_iff_eq.1 hr
    · obtain ⟨v, h1, h2⟩ := (someEq_iff).1 hr; rw [h1, h2]
  · exact (D.inv_all hc T h i j s hA).1


/-! ## Helpers for the capped-tube theorem (Tetvol/TubeLoc.lean) -/

lemma res_ne_nil (hmv : D.movesOK = true) {i : ℕ} {m : Move} (hm : D.mv[i]? = some (some m)) : m.res ≠ [] := by
  have hi := D.i_lt_of_mv hmv hm
  simp only [movesOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hmv
  have h := hmv.2 i hi
  rw [hm] at h
  rcases hX : D.caps[i]? with _ | X
  · rw [hX] at h; simp at h
  · rw [hX] at h
    simp only [Bool.and_eq_true] at h
    intro h0
    rw [h0] at h
    split_ifs at h <;> simp at h

lemma directVal_spec {i j T s : ℕ} {v : ℤ} (h : D.directVal i j T s = some v) :
    ∃ e ∈ D.dir, e.i = i ∧ e.j = j ∧ e.T = T ∧ e.s = s ∧ v = 2 * (e.V : ℤ) - 10 - e.t := by
  unfold directVal at h
  rcases hk : D.dirIdx[(i, j, T, s)]? with _ | k <;> rw [hk] at h
  · cases h
  · dsimp only at h
    rcases he : D.dir[k]? with _ | e <;> rw [he] at h
    · cases h
    · dsimp only at h
      split_ifs at h with hkey
      simp only [Bool.and_eq_true, beq_iff_eq] at hkey
      exact ⟨e, List.mem_of_getElem? he, hkey.1.1.1, hkey.1.1.2, hkey.1.2, hkey.2, (Option.some.inj h).symm⟩

/-- the length of a result -/
lemma c_le_child (hR : D.Range) {i T : ℕ} {m : Move} (hm : D.mvAt i T = some m) {r : ℕ × ℕ × ℕ} (hr : r ∈ m.res) :
    D.c ≤ T - r.2.1 := by
  have h1 := ((D.mvAt_eq_some).1 hm).2
  have h2 := D.le_TV hr
  omega

end TubeData
end Tetvol
