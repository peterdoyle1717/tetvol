import TetvolCore.Sym
import Tetvol.Glue

/-!
# The symbolic gluing: `glue`'s faces are the numbered symbolic faces (spec notes/lean-spec-L3-M3-locality.md §0, §1)

* `atv_eq`, `latFaces_eq`: `glue`'s vertex map and lattice faces are `labS` applied to the symbolic ones;
* `glue_raw`: a successful gluing has the faces of `rawG` (as a set);
* `rawG_translate`: moving the top cap by a deck transformation does not change the raw gluing.
-/

namespace Tetvol
open TetvolCore

section
variable {p q : ℕ}

lemma level_reduceMod (z : ℤ × ℤ) : level p q (reduceMod p q z) = level p q z := by
  simp only [reduceMod, level]; ring

lemma gcd_pos' (hc : 0 < p + q) : 0 < Nat.gcd p q := by
  rcases Nat.eq_zero_or_pos p with h | h
  · subst h; simp only [Nat.gcd_zero_left]; omega
  · exact Nat.gcd_pos_of_pos_left _ h

/-- `atv` is `labS` after `atvS` -/
lemma atv_eq (X Y : Cap p q) (w : ℤ × ℤ) (T : ℤ) (z : ℤ × ℤ) :
    atv X Y w T z = (atvS X Y w T z).map (labS p q X.deg.length Y.deg.length) := by
  simp only [atv, atvS]
  split_ifs with h1 h2 h3 <;> simp [labS, level_reduceMod, Option.map_map, Function.comp_def]

lemma v0_eq (X Y : Cap p q) (w : ℤ × ℤ) (T : ℤ) (x : CV) :
    v0 X Y w T x = (v0S X Y w T x).map (labS p q X.deg.length Y.deg.length) := by
  cases x <;> simp [v0, v0S, labS, atv_eq]

lemma v1_eq (X Y : Cap p q) (w : ℤ × ℤ) (T : ℤ) (x : CV) :
    v1 X Y w T x = (v1S X Y w T x).map (labS p q X.deg.length Y.deg.length) := by
  cases x <;> simp [v1, v1S, labS, atv_eq]

lemma triOf_eq {f : CV → Option ℕ} {g : CV → Option SV} {h : SV → ℕ} (hfg : ∀ x, f x = (g x).map h)
    (t : CV × CV × CV) : triOf f t = (triS g t).map fun u => rot (map3' h u) := by
  simp only [triOf, triS, hfg]
  rcases g t.1 with _ | a <;> rcases g t.2.1 with _ | b <;> rcases g t.2.2 with _ | c <;> rfl

lemma mapM_map_eq {α β γ : Type} (f : α → Option β) (g : β → γ) (l : List α) :
    l.mapM (fun x => (f x).map g) = (l.mapM f).map (List.map g) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.mapM_cons, ih]
    rcases f x with _ | y <;> rcases l.mapM f with _ | m <;> rfl

/-- `latFaces` is `labS` after `latS` -/
lemma latFaces_eq (X Y : Cap p q) (w : ℤ × ℤ) (T : ℤ) :
    latFaces X Y w T = (latS p q T).map fun u => rot (map3' (labS p q X.deg.length Y.deg.length) u) := by
  simp only [latFaces, latS, latF, List.map_flatMap, List.map_filterMap]
  refine List.flatMap_congr fun k _ => List.flatMap_congr fun z _ => ?_
  obtain ⟨x, y⟩ := z
  congr 1
  funext tr
  rcases tr with _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, l⟩⟩⟩⟩
  · simp
  · simp only [List.all_cons, List.all_nil, List.map_cons, List.map_nil]; split_ifs <;> (try split) <;> simp_all
  · simp only [List.all_cons, List.all_nil, List.map_cons, List.map_nil]; split_ifs <;> (try split) <;> simp_all
  · by_cases h1 : 0 < level p q u1 ∧ level p q u1 < T <;> by_cases h2 : 0 < level p q u2 ∧ level p q u2 < T <;>
      by_cases h3 : 0 < level p q u3 ∧ level p q u3 < T <;>
      simp [h1, h2, h3, atv_eq, atvS, lv, labS, level_reduceMod, map3']
  · simp only [List.all_cons, List.map_cons]; split_ifs <;> (try split) <;> simp_all

/-- membership survives `dedupAdj` -/
lemma mem_dedupAdj {α : Type} [BEq α] [LawfulBEq α] (l : List α) (x : α) : x ∈ dedupAdj l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupAdj]
  | cons a l ih =>
    cases l with
    | nil => simp [dedupAdj]
    | cons b l =>
      simp only [dedupAdj] at ih ⊢
      split_ifs with h
      · rw [ih]; have := beq_iff_eq.1 h; subst this; simp
      · simp only [List.mem_cons] at ih ⊢; rw [ih]

/-- **A successful gluing has the raw gluing's faces.** -/
theorem glue_raw (X Y : Cap p q) (w : ℤ × ℤ) {V : ℕ} {F : List (ℕ × ℕ × ℕ)} (h : glue X Y w = some (V, F)) :
    ∃ R, rawG X Y w = some R ∧ F.toFinset = R.toFinset := by
  simp only [glue] at h
  split_ifs at h with hT
  have e0 := mapM_map_eq (triS (v0S X Y w (level p q w)))
    (fun u => rot (map3' (labS p q X.deg.length Y.deg.length) u)) X.faces
  have e1 := mapM_map_eq (triS (v1S X Y w (level p q w)))
    (fun u => rot (map3' (labS p q X.deg.length Y.deg.length) u)) Y.faces
  have h0 : X.faces.mapM (triOf (v0 X Y w (level p q w))) =
      X.faces.mapM (fun t => (triS (v0S X Y w (level p q w)) t).map
        fun u => rot (map3' (labS p q X.deg.length Y.deg.length) u)) :=
    congrArg (X.faces.mapM ·) (funext (triOf_eq (v0_eq X Y w _)))
  have h1 : Y.faces.mapM (triOf (v1 X Y w (level p q w))) =
      Y.faces.mapM (fun t => (triS (v1S X Y w (level p q w)) t).map
        fun u => rot (map3' (labS p q X.deg.length Y.deg.length) u)) :=
    congrArg (Y.faces.mapM ·) (funext (triOf_eq (v1_eq X Y w _)))
  rw [h0, e0, h1, e1] at h
  rcases hA : X.faces.mapM (triS (v0S X Y w (level p q w))) with _ | A
  · simp [hA] at h
  rcases hB : Y.faces.mapM (triS (v1S X Y w (level p q w))) with _ | B
  · simp [hA, hB] at h
  simp only [hA, hB, Option.map_some] at h
  split_ifs at h with hl hok
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  refine ⟨A.map (fun u => rot (map3' (labS p q X.deg.length Y.deg.length) u)) ++
    B.map (fun u => rot (map3' (labS p q X.deg.length Y.deg.length) u)) ++
    (latS p q (level p q w)).map (fun u => rot (map3' (labS p q X.deg.length Y.deg.length) u)),
    by simp [rawG, symG, hA, hB], ?_⟩
  ext t
  simp only [List.mem_toFinset, mem_dedupAdj, (List.mergeSort_perm _ _).mem_iff, latFaces_eq]

/-- the symbolic gluing is invariant under deck transformations of the top cap's placement -/
theorem symG_translate (hc : 0 < p + q) (X Y : Cap p q) (w : ℤ × ℤ) (m : ℤ) :
    symG X Y (w.1 + m * p, w.2 + m * q) = symG X Y w := by
  have hat : atvS X Y (w.1 + m * p, w.2 + m * q) = atvS X Y w := by
    funext T z
    simp only [atvS]
    have : ∀ u : ℤ × ℤ, reduceMod p q (w.1 + m * p - u.1, w.2 + m * q - u.2) = reduceMod p q (w.1 - u.1, w.2 - u.2) :=
      fun u => by
        rw [← reduceMod_shift hc (w.1 - u.1, w.2 - u.2) m]
        congr 1; ext <;> simp <;> ring
    simp only [this]
  have hatz : ∀ T z, atvS X Y w T (z.1 + m * p, z.2 + m * q) = atvS X Y w T z := by
    intro T z; simp only [atvS, level_shift, reduceMod_shift hc]
  have hv0 : v0S X Y (w.1 + m * p, w.2 + m * q) = v0S X Y w := by
    funext T x; cases x <;> simp [v0S, hat]
  have hv1 : v1S X Y (w.1 + m * p, w.2 + m * q) = v1S X Y w := by
    funext T x
    cases x with
    | K i => simp [v1S]
    | L x y =>
      simp only [v1S, hat]
      rw [← hatz T (w.1 - x, w.2 - y)]
      congr 1; ext <;> simp <;> ring
  simp only [symG, level_shift, hv0, hv1]

/-- the raw gluing is invariant under deck transformations of the top cap's placement -/
theorem rawG_translate (hc : 0 < p + q) (X Y : Cap p q) (w : ℤ × ℤ) (m : ℤ) :
    rawG X Y (w.1 + m * p, w.2 + m * q) = rawG X Y w := by
  simp only [rawG, symG_translate hc]

end

/-! ## Reduced points, level points, lattice triangles -/

section lattice
variable {p q : ℕ}

/-- a reduced point: `0 ≤ x + y < p + q` -/
def Red (p q : ℕ) (z : ℤ × ℤ) : Prop := 0 ≤ z.1 + z.2 ∧ z.1 + z.2 < (p : ℤ) + q

lemma red_reduceMod (hc : 0 < p + q) (z : ℤ × ℤ) : Red p q (reduceMod p q z) := by
  have hc' : (0 : ℤ) < (p : ℤ) + q := by exact_mod_cast hc
  simp only [Red, reduceMod]
  have h1 := Int.emod_nonneg (z.1 + z.2) (ne_of_gt hc')
  have h2 := Int.emod_lt_of_pos (z.1 + z.2) hc'
  have h3 := Int.emod_add_ediv (z.1 + z.2) ((p : ℤ) + q)
  constructor <;> nlinarith

lemma reduceMod_of_red {z : ℤ × ℤ} (h : Red p q z) : reduceMod p q z = z := by
  have hk : (z.1 + z.2) / ((p : ℤ) + q) = 0 := Int.ediv_eq_zero_of_lt h.1 h.2
  simp only [reduceMod, hk, zero_mul, sub_zero]

lemma dvd_level (z : ℤ × ℤ) : (Nat.gcd p q : ℤ) ∣ level p q z := by
  simp only [level]
  exact dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right p q)) _)
    (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left p q)) _)

/-- the points of `levelPoints L` are the reduced points of level `L` -/
lemma mem_levelPoints (hc : 0 < p + q) {L : ℤ} {z : ℤ × ℤ} :
    z ∈ levelPoints p q L ↔ Red p q z ∧ level p q z = L := by
  have hc' : (0 : ℤ) < (p : ℤ) + q := by exact_mod_cast hc
  simp only [levelPoints, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨s0, hs0, h⟩
    split_ifs at h with hd
    obtain rfl := (Option.some.inj h).symm
    have hd' : ((p : ℤ) + q) ∣ (q : ℤ) * s0 - L := Int.dvd_of_emod_eq_zero (by simpa using hd)
    obtain ⟨y, hy⟩ := hd'
    have hy' : ((q : ℤ) * s0 - L) / ((p : ℤ) + q) = y := by rw [hy]; exact Int.mul_ediv_cancel_left _ (ne_of_gt hc')
    simp only [hy', Red, level]
    refine ⟨⟨by omega, by push_cast; omega⟩, ?_⟩
    linarith
  · rintro ⟨⟨h1, h2⟩, hL⟩
    refine ⟨(z.1 + z.2).toNat, by omega, ?_⟩
    have hs : (((z.1 + z.2).toNat : ℕ) : ℤ) = z.1 + z.2 := Int.toNat_of_nonneg h1
    have he : (q : ℤ) * ((z.1 + z.2).toNat : ℤ) - L = ((p : ℤ) + q) * z.2 := by
      rw [hs, ← hL]; simp only [level]; ring
    rw [if_pos (by rw [he]; simp)]
    congr 1
    rw [he, Int.mul_ediv_cancel_left _ (ne_of_gt hc'), hs]
    ext <;> simp

/-- the two elementary triangles at a lattice point -/
def tri0 (z : ℤ × ℤ) : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) := ((z.1, z.2), (z.1 + 1, z.2), (z.1, z.2 + 1))
def tri1 (z : ℤ × ℤ) : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) := ((z.1 + 1, z.2), (z.1 + 1, z.2 + 1), (z.1, z.2 + 1))
/-- the elementary triangle of shape `sh` at `z` -/
def triSh (sh : Bool) (z : ℤ × ℤ) : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) := if sh then tri1 z else tri0 z
/-- its levels satisfy `P` -/
def levP (p q : ℕ) (P : ℤ → ℤ → ℤ → Bool) (t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) : Bool :=
  P (level p q t.1) (level p q t.2.1) (level p q t.2.2)
/-- its symbolic vertices -/
def lvT (p q : ℕ) (t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) : STri := (lv p q t.1, lv p q t.2.1, lv p q t.2.2)

lemma lv_shift (hc : 0 < p + q) (z : ℤ × ℤ) (m : ℤ) : lv p q (z.1 + m * p, z.2 + m * q) = lv p q z := by
  simp only [lv, reduceMod_shift hc]

lemma triSh_shift (sh : Bool) (z : ℤ × ℤ) (m : ℤ) :
    triSh sh (z.1 + m * p, z.2 + m * q) =
      (((triSh sh z).1.1 + m * p, (triSh sh z).1.2 + m * q), ((triSh sh z).2.1.1 + m * p, (triSh sh z).2.1.2 + m * q),
        ((triSh sh z).2.2.1 + m * p, (triSh sh z).2.2.2 + m * q)) := by
  cases sh <;> simp only [triSh, tri0, tri1, Bool.false_eq_true, if_true, if_false] <;> ext <;> simp <;> ring

lemma levP_shift {P : ℤ → ℤ → ℤ → Bool} (sh : Bool) (z : ℤ × ℤ) (m : ℤ) :
    levP p q P (triSh sh (z.1 + m * p, z.2 + m * q)) = levP p q P (triSh sh z) := by
  rw [triSh_shift]; simp only [levP, level_shift]

lemma lvT_shift (hc : 0 < p + q) (sh : Bool) (z : ℤ × ℤ) (m : ℤ) :
    lvT p q (triSh sh (z.1 + m * p, z.2 + m * q)) = lvT p q (triSh sh z) := by
  rw [triSh_shift]; simp only [lvT, lv_shift hc]

/-- **The lattice triangles of `latF`**: when `P` forces every level into `(0, top]`, they are the elementary
triangles, at any lattice point, whose levels satisfy `P`. -/
lemma mem_latF (hc : 0 < p + q) {top : ℤ} {P : ℤ → ℤ → ℤ → Bool}
    (hP : ∀ l1 l2 l3, P l1 l2 l3 = true → 0 < l1 ∧ 0 < l2 ∧ 0 < l3 ∧ l1 ≤ top ∧ l2 ≤ top ∧ l3 ≤ top) (t : STri) :
    t ∈ latF p q top P ↔ ∃ z sh, levP p q P (triSh sh z) = true ∧ t = lvT p q (triSh sh z) := by
  have hc' : (0 : ℤ) < (p : ℤ) + q := by exact_mod_cast hc
  have hd : 0 < Nat.gcd p q := gcd_pos' hc
  constructor
  · intro ht
    simp only [latF, List.mem_flatMap, List.mem_range] at ht
    obtain ⟨k, -, z, -, ht⟩ := ht
    obtain ⟨x, y⟩ := z
    simp only [List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false] at ht
    obtain ⟨tr, htr, h⟩ := ht
    rcases htr with rfl | rfl
    · dsimp only at h
      split_ifs at h with hp
      exact ⟨(x, y), false, hp, (Option.some.inj h).symm⟩
    · dsimp only at h
      split_ifs at h with hp
      exact ⟨(x, y), true, hp, (Option.some.inj h).symm⟩
  · rintro ⟨z, sh, hp, rfl⟩
    obtain ⟨x, y⟩ := z
    set z0 := reduceMod p q (x, y) with hz0
    set m := (x + y) / ((p : ℤ) + q) with hm
    have hz0e : z0 = (x + -m * p, y + -m * q) := by simp only [hz0, reduceMod, hm]; ext <;> simp <;> ring
    have hL0 : level p q z0 = level p q (x, y) := level_reduceMod _
    -- the level of the base point lies in [-c, top + c]
    have hlv := hP _ _ _ hp
    have hb : -((p : ℤ) + q) ≤ level p q (x, y) ∧ level p q (x, y) ≤ top + ((p : ℤ) + q) := by
      cases sh <;> simp only [triSh, tri0, tri1, level, Bool.false_eq_true, if_true, if_false] at hlv ⊢ <;>
        constructor <;> nlinarith [hlv.1, hlv.2.1, hlv.2.2.1, hlv.2.2.2.1, hlv.2.2.2.2.1, hlv.2.2.2.2.2]
    obtain ⟨g, hg⟩ := dvd_level (p := p) (q := q) (x, y)
    obtain ⟨g', hg'⟩ : (Nat.gcd p q : ℤ) ∣ ((p : ℤ) + q) :=
      dvd_add (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left p q)) (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right p q))
    have hdz : (0 : ℤ) < Nat.gcd p q := by exact_mod_cast hd
    set k : ℤ := g + g' with hk
    have hk0 : 0 ≤ k := by
      by_contra hneg; push_neg at hneg
      have : (Nat.gcd p q : ℤ) * k < 0 := by nlinarith
      have : (Nat.gcd p q : ℤ) * k = level p q (x, y) + ((p : ℤ) + q) := by rw [hk, mul_add, ← hg, ← hg']
      omega
    have hkL : -((p : ℤ) + q) + (k.toNat : ℤ) * (Nat.gcd p q : ℤ) = level p q (x, y) := by
      rw [Int.toNat_of_nonneg hk0, hk]; linarith [hg, hg']
    simp only [latF, List.mem_flatMap, List.mem_range]
    refine ⟨k.toNat, ?_, z0, ?_, ?_⟩
    · -- k ≤ (top + 2c) / d
      have h1 : (k.toNat : ℤ) * (Nat.gcd p q : ℤ) ≤ top + 2 * ((p : ℤ) + q) := by linarith [hb.2]
      have h2 : 0 ≤ top + 2 * ((p : ℤ) + q) := by nlinarith [Int.toNat_of_nonneg hk0]
      have h3 : k.toNat * Nat.gcd p q ≤ (top + 2 * ((p : ℤ) + q)).toNat := by
        have := Int.toNat_of_nonneg h2; omega
      have := Nat.le_div_iff_mul_le hd |>.2 h3
      omega
    · rw [mem_levelPoints hc]
      refine ⟨red_reduceMod hc _, ?_⟩
      push_cast; rw [hL0, ← hkL]
    · obtain ⟨x0, y0⟩ := z0
      simp only [List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false]
      have hz : ((x0, y0) : ℤ × ℤ) = ((x, y).1 + -m * p, (x, y).2 + -m * q) := hz0e
      cases sh
      · refine ⟨[(x0, y0), (x0 + 1, y0), (x0, y0 + 1)], Or.inl rfl, ?_⟩
        show (if levP p q P (triSh false (x0, y0)) = true then some (lvT p q (triSh false (x0, y0))) else none) = _
        rw [hz, levP_shift, if_pos hp, lvT_shift hc]
      · refine ⟨[(x0 + 1, y0), (x0 + 1, y0 + 1), (x0, y0 + 1)], Or.inr rfl, ?_⟩
        show (if levP p q P (triSh true (x0, y0)) = true then some (lvT p q (triSh true (x0, y0))) else none) = _
        rw [hz, levP_shift, if_pos hp, lvT_shift hc]

end lattice

/-! ## Cyclic triangles -/

section cyc
variable {α β : Type}

/-- the two nontrivial cyclic rotations -/
def rot1 (t : α × α × α) : α × α × α := (t.2.1, t.2.2, t.1)
def rot2 (t : α × α × α) : α × α × α := (t.2.2, t.1, t.2.1)

/-- `t` is a cyclic rotation of `s` -/
def CycR (s t : α × α × α) : Prop := t = s ∨ t = rot1 s ∨ t = rot2 s

lemma CycR.refl (s : α × α × α) : CycR s s := Or.inl rfl

lemma CycR.symm {s t : α × α × α} (h : CycR s t) : CycR t s := by
  obtain ⟨a, b, c⟩ := s
  rcases h with rfl | rfl | rfl <;> simp [CycR, rot1, rot2]

lemma CycR.trans {s t u : α × α × α} (h : CycR s t) (h' : CycR t u) : CycR s u := by
  obtain ⟨a, b, c⟩ := s
  rcases h with rfl | rfl | rfl <;> rcases h' with rfl | rfl | rfl <;> simp [CycR, rot1, rot2]

lemma CycR.map (f : α → β) {s t : α × α × α} (h : CycR s t) : CycR (map3' f s) (map3' f t) := by
  obtain ⟨a, b, c⟩ := s
  rcases h with rfl | rfl | rfl <;> simp [CycR, rot1, rot2, map3']

lemma cycR_cycN (t : STri) : CycR t (cycN t) := by
  obtain ⟨a, b, c⟩ := t
  simp only [cycN]
  split_ifs <;> simp [CycR, rot1, rot2]

/-- equal normal forms: rotations of each other -/
lemma cycR_of_cycEq {s t : STri} (h : cycEq s t = true) : CycR s t :=
  (cycR_cycN s).trans (by rw [show cycN s = cycN t from beq_iff_eq.1 h]; exact (cycR_cycN t).symm)

/-- `t` is, up to rotation, a member of `S` -/
def MemC (t : α × α × α) (S : List (α × α × α)) : Prop := ∃ u ∈ S, CycR u t

lemma memC_of_cycSetEq_left {A B : List STri} (h : cycSetEq A B = true) {t : STri} (ht : MemC t A) : MemC t B := by
  obtain ⟨u, hu, hut⟩ := ht
  simp only [cycSetEq, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨v, hv, huv⟩ := h.1 u hu
  exact ⟨v, hv, (cycR_of_cycEq huv).symm.trans hut⟩

lemma memC_of_cycSetEq_right {A B : List STri} (h : cycSetEq A B = true) {t : STri} (ht : MemC t B) : MemC t A := by
  obtain ⟨u, hu, hut⟩ := ht
  simp only [cycSetEq, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨v, hv, huv⟩ := h.2 u hu
  exact ⟨v, hv, (cycR_of_cycEq huv).symm.trans hut⟩

/-- the least-first rotation of a triple of distinct numbers does not depend on the starting vertex -/
lemma rot_of_cycR {s t : ℕ × ℕ × ℕ} (hd : s.1 ≠ s.2.1 ∧ s.2.1 ≠ s.2.2 ∧ s.1 ≠ s.2.2) (h : CycR s t) :
    rot t = rot s := by
  obtain ⟨a, b, c⟩ := s
  obtain ⟨h1, h2, h3⟩ := hd
  rcases h with rfl | rfl | rfl
  · rfl
  all_goals simp only [rot1, rot2, rot]; split_ifs <;> simp_all <;> omega

lemma cycR_rot (t : ℕ × ℕ × ℕ) : CycR t (rot t) := by
  obtain ⟨a, b, c⟩ := t
  simp only [rot]; split_ifs <;> simp [CycR, rot1, rot2]

end cyc

/-! ## The numbering is injective on the vertices of a gluing -/

section lab
variable {p q : ℕ}

/-- the vertices of a gluing of length `T`: the caps' vertices and the reduced lattice points strictly between the
end lines -/
def InDom (p q n0 n1 : ℕ) (T : ℤ) : SV → Prop
  | .B i => i < n0
  | .U k => k < n1
  | .L x y => Red p q (x, y) ∧ 0 < level p q (x, y) ∧ level p q (x, y) < T

/-- two reduced points of one level with the same block `⌊(x + y)/(c/d)⌋` are equal -/
lemma red_eq_of_level (hc : 0 < p + q) {z z' : ℤ × ℤ} (hz : Red p q z) (hz' : Red p q z')
    (hl : level p q z = level p q z')
    (hb : (z.1 + z.2) / (((p : ℤ) + q) / (Nat.gcd p q : ℤ)) = (z'.1 + z'.2) / (((p : ℤ) + q) / (Nat.gcd p q : ℤ))) :
    z = z' := by
  obtain ⟨x, y⟩ := z
  obtain ⟨x', y'⟩ := z'
  simp only [Red, level] at hz hz' hl hb
  set d : ℤ := (Nat.gcd p q : ℤ) with hdd
  set c : ℤ := (p : ℤ) + q with hcc
  have hc' : 0 < c := by simp only [hcc]; exact_mod_cast hc
  have hd0 : 0 < d := by
    simp only [hdd]; exact_mod_cast gcd_pos' hc
  obtain ⟨c1, hc1⟩ : d ∣ c :=
    dvd_add (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left p q)) (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right p q))
  have hc1p : 0 < c1 := by nlinarith
  have hcd : c / d = c1 := by rw [hc1]; exact Int.mul_ediv_cancel_left _ (ne_of_gt hd0)
  rw [hcd] at hb
  -- Bezout: d = p α + q β
  set α := Int.gcdA p q
  set β := Int.gcdB p q
  have hbez : d = (p : ℤ) * α + (q : ℤ) * β := by
    rw [hdd, ← Int.gcd_eq_gcd_ab]; simp [Int.gcd_natCast_natCast]
  have key : (q : ℤ) * ((x + y) - (x' + y')) = c * (y - y') := by simp only [hcc]; linarith
  have hdiv : c ∣ d * ((x + y) - (x' + y')) := by
    refine ⟨α * ((x + y) - (x' + y')) - α * (y - y') + β * (y - y'), ?_⟩
    have hpc : (p : ℤ) = c - q := by simp only [hcc]; ring
    calc d * ((x + y) - (x' + y')) = ((p : ℤ) * α + (q : ℤ) * β) * ((x + y) - (x' + y')) := by
          rw [hbez]
      _ = c * (α * ((x + y) - (x' + y')) - α * (y - y') + β * (y - y')) := by
          rw [hpc]; linear_combination (β - α) * key
  have hdiv1 : c1 ∣ (x + y) - (x' + y') := by
    rw [hc1] at hdiv
    exact (Int.dvd_of_mul_dvd_mul_left (ne_of_gt hd0) hdiv)
  have hs : x + y = x' + y' := by
    have h1 := Int.emod_add_mul_ediv (x + y) c1
    have h2 := Int.emod_add_mul_ediv (x' + y') c1
    have hm : (x + y) % c1 = (x' + y') % c1 := ((Int.modEq_iff_dvd).2 hdiv1).eq.symm
    rw [hb, hm] at h1
    linarith
  have hy : y = y' := by
    have : c * (y - y') = 0 := by rw [← key, hs, sub_self, mul_zero]
    have := (mul_eq_zero.1 this).resolve_left (ne_of_gt hc')
    linarith
  ext <;> simp <;> linarith

/-- **`labS` is injective on the vertices of a gluing.** -/
lemma labS_injOn (hc : 0 < p + q) (n0 n1 : ℕ) (T : ℤ) :
    Set.InjOn (labS p q n0 n1) {u | InDom p q n0 n1 T u} := by
  have hc' : (0 : ℤ) < (p : ℤ) + q := by exact_mod_cast hc
  have hd0 : (0 : ℤ) < (Nat.gcd p q : ℤ) := by exact_mod_cast gcd_pos' hc
  obtain ⟨c1, hc1⟩ : (Nat.gcd p q : ℤ) ∣ ((p : ℤ) + q) :=
    dvd_add (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left p q)) (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right p q))
  have hc1p : 0 < c1 := by nlinarith
  have hcd : ((p : ℤ) + q) / (Nat.gcd p q : ℤ) = c1 := by rw [hc1]; exact Int.mul_ediv_cancel_left _ (ne_of_gt hd0)
  -- the parts of a lattice label
  have hL : ∀ x y : ℤ, Red p q (x, y) → 0 < level p q (x, y) →
      ∃ A j : ℤ, 0 ≤ A * (Nat.gcd p q : ℤ) ∧ 0 ≤ A ∧ 0 ≤ j ∧ j < (Nat.gcd p q : ℤ) ∧
        level p q (x, y) = (A + 1) * (Nat.gcd p q : ℤ) ∧
        j = (x + y) / c1 ∧
        (tid p q (n0 + n1) (x, y) (level p q (x, y)) : ℤ) = n0 + n1 + (A * (Nat.gcd p q : ℤ) + j) := by
    intro x y hr hl
    obtain ⟨g, hg⟩ := dvd_level (p := p) (q := q) (x, y)
    have hg1 : 1 ≤ g := by by_contra h; push_neg at h; nlinarith
    have hj0 : 0 ≤ (x + y) / c1 := Int.ediv_nonneg hr.1 (le_of_lt hc1p)
    have hj1 : (x + y) / c1 < (Nat.gcd p q : ℤ) := by
      rw [Int.ediv_lt_iff_lt_mul hc1p]; have := hr.2; rw [hc1] at this; linarith
    refine ⟨g - 1, (x + y) / c1, by nlinarith, by omega, hj0, hj1, by rw [hg]; ring, rfl, ?_⟩
    simp only [tid]
    rw [hcd, hg, Int.mul_ediv_cancel_left _ (ne_of_gt hd0)]
    rw [Int.toNat_of_nonneg (by nlinarith)]
    push_cast; ring
  rintro u hu u' hu' h
  cases u with
  | B i =>
    cases u' with
    | B i' => simpa [labS] using h
    | U k' => simp only [InDom, Set.mem_setOf_eq] at hu hu'; simp only [labS] at h; omega
    | L x' y' =>
      simp only [InDom, Set.mem_setOf_eq] at hu hu'
      obtain ⟨A, j, hAd, hA, hj, -, -, -, ht⟩ := hL x' y' hu'.1 hu'.2.1
      simp only [labS] at h; omega
  | U k =>
    cases u' with
    | B i' => simp only [InDom, Set.mem_setOf_eq] at hu hu'; simp only [labS] at h; omega
    | U k' => simp only [labS] at h; simp only [SV.U.injEq]; omega
    | L x' y' =>
      simp only [InDom, Set.mem_setOf_eq] at hu hu'
      obtain ⟨A, j, hAd, hA, hj, -, -, -, ht⟩ := hL x' y' hu'.1 hu'.2.1
      simp only [labS] at h; omega
  | L x y =>
    simp only [InDom, Set.mem_setOf_eq] at hu
    obtain ⟨A, j, hAd, hA, hj, hjd, hlev, hjj, ht⟩ := hL x y hu.1 hu.2.1
    cases u' with
    | B i' => simp only [InDom, Set.mem_setOf_eq] at hu'; simp only [labS] at h; omega
    | U k' => simp only [InDom, Set.mem_setOf_eq] at hu'; simp only [labS] at h; omega
    | L x' y' =>
      simp only [InDom, Set.mem_setOf_eq] at hu'
      obtain ⟨A', j', hAd', hA', hj', hjd', hlev', hjj', ht'⟩ := hL x' y' hu'.1 hu'.2.1
      simp only [labS] at h
      have hE : A * (Nat.gcd p q : ℤ) + j = A' * (Nat.gcd p q : ℤ) + j' := by omega
      have hAA : A = A' := by
        have e1 : (A * (Nat.gcd p q : ℤ) + j) / (Nat.gcd p q : ℤ) = A := by
          rw [add_comm, Int.add_mul_ediv_right _ _ (ne_of_gt hd0), Int.ediv_eq_zero_of_lt hj hjd, zero_add]
        have e2 : (A' * (Nat.gcd p q : ℤ) + j') / (Nat.gcd p q : ℤ) = A' := by
          rw [add_comm, Int.add_mul_ediv_right _ _ (ne_of_gt hd0), Int.ediv_eq_zero_of_lt hj' hjd', zero_add]
        rw [← e1, ← e2, hE]
      subst hAA
      have hjj2 : j = j' := by omega
      have := red_eq_of_level hc hu.1 hu'.1 (by rw [hlev, hlev']) (by rw [hcd, ← hjj, ← hjj', hjj2])
      simp only [Prod.mk.injEq] at this
      rw [this.1, this.2]

end lab

end Tetvol
