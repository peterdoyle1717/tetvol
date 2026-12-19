import Tetvol.Play

/-!
# Plays on labelled face lists (spec notes/lean-spec-T60.md §9–§10)

A node of a play is a chain `lsum lab P + R`: the faces of a finite list `P` over some vertex type `W`, numbered by
`lab`, plus a fixed chain `R` that has no simplex at the numbered inner vertices. `chk` runs a play tree on `P`
executably: at each move it checks that the touched vertices are inner, that the named vertices differ and lie in the
labelled domain, and that the faces of `P` at the move are, as a multiset of cyclic triangles, exactly the move's
star (or the two triangles of the edge). `chk_sound`: if `chk` passes, the numbered tree is a valid play
(`Play.ok`) from `lsum lab P + R`, with the leaves' obligations handed to the caller. Multiplicities are exact (list
sums, `List.Perm`), so no face set is deduplicated anywhere.
-/

namespace Tetvol
open Taut

variable {V : Type*} [LinearOrder V]
set_option linter.unusedSectionVars false

section lsum
variable {W : Type} [DecidableEq W]

/-- a triangle over `W` -/
abbrev TriW (W : Type) := W × W × W

/-- the chain of a face list, numbered by `lab` -/
noncomputable def lsum (lab : W → V) (P : List (TriW W)) : Chain V :=
  (P.map fun u => ori (lab u.1) (lab u.2.1) (lab u.2.2)).sum

/-- the vertex `x` is a vertex of `u` -/
def hasW (u : TriW W) (x : W) : Bool := decide (u.1 = x) || decide (u.2.1 = x) || decide (u.2.2 = x)

/-- `v` is `u` up to a cyclic rotation -/
def IsRot (u v : TriW W) : Prop := v = u ∨ v = (u.2.1, u.2.2, u.1) ∨ v = (u.2.2, u.1, u.2.1)

@[simp] lemma lsum_nil (lab : W → V) : lsum lab ([] : List (TriW W)) = 0 := rfl

@[simp] lemma lsum_cons (lab : W → V) (u : TriW W) (P : List (TriW W)) :
    lsum lab (u :: P) = ori (lab u.1) (lab u.2.1) (lab u.2.2) + lsum lab P := by
  simp [lsum]

@[simp] lemma lsum_append (lab : W → V) (P Q : List (TriW W)) : lsum lab (P ++ Q) = lsum lab P + lsum lab Q := by
  simp [lsum]

lemma lsum_filter_add (lab : W → V) (P : List (TriW W)) (p : TriW W → Bool) :
    lsum lab (P.filter p) + lsum lab (P.filter fun u => !p u) = lsum lab P := by
  induction P with
  | nil => simp
  | cons u P ih =>
    by_cases h : p u
    · simp only [List.filter_cons, h, if_true, Bool.not_true, Bool.false_eq_true, if_false, lsum_cons]
      rw [← ih]; abel
    · simp only [List.filter_cons, h, Bool.false_eq_true, if_false, Bool.not_false, if_true, lsum_cons]
      rw [← ih]; abel

lemma ori_of_isRot (lab : W → V) {u v : TriW W} (h : IsRot u v) :
    ori (lab v.1) (lab v.2.1) (lab v.2.2) = ori (lab u.1) (lab u.2.1) (lab u.2.2) := by
  rcases h with rfl | rfl | rfl
  · rfl
  · exact ori_cycle _ _ _
  · simp only; rw [← ori_cycle, ← ori_cycle]

lemma lsum_map_rot (lab : W → V) {f : TriW W → TriW W} (hf : ∀ u, IsRot u (f u)) (P : List (TriW W)) :
    lsum lab (P.map f) = lsum lab P := by
  induction P with
  | nil => rfl
  | cons u P ih => simp only [List.map_cons, lsum_cons, ih, ori_of_isRot lab (hf u)]

/-- equal multisets of cyclic triangles have equal chains -/
lemma lsum_eq_of_perm (lab : W → V) {key : TriW W → TriW W} (hkey : ∀ u, IsRot u (key u)) {A B : List (TriW W)}
    (h : (A.map key).Perm (B.map key)) : lsum lab A = lsum lab B := by
  rw [← lsum_map_rot lab hkey A, ← lsum_map_rot lab hkey B]
  simp only [lsum, List.map_map]
  have := h.map (fun u => ori (lab u.1) (lab u.2.1) (lab u.2.2))
  simpa [List.map_map, Function.comp_def] using this.sum_eq

end lsum

section local_ops
variable {W : Type} [DecidableEq W] {lab : W → V} {D : W → Prop}

/-- the numbered vertex of an inner vertex is in a face exactly when the vertex is -/
lemma nbhd_ori_lab (hinj : ∀ u v, D u → D v → lab u = lab v → u = v) {x : W} (hx : D x) {u : TriW W}
    (hu : D u.1 ∧ D u.2.1 ∧ D u.2.2) :
    nbhd (lab x) (ori (lab u.1) (lab u.2.1) (lab u.2.2)) =
      if hasW u x then ori (lab u.1) (lab u.2.1) (lab u.2.2) else 0 := by
  obtain ⟨a, b, c⟩ := u
  obtain ⟨ha, hb, hc⟩ := hu
  simp only at ha hb hc ⊢
  by_cases h1 : a = x
  · rw [if_pos (by simp [hasW, h1]), h1, nbhd_ori_self]
  by_cases h2 : b = x
  · rw [if_pos (by simp [hasW, h2]), h2, ← ori_cycle, nbhd_ori_self]
  by_cases h3 : c = x
  · rw [if_pos (by simp [hasW, h3]), h3, ← ori_cycle, ← ori_cycle, nbhd_ori_self]
  rw [if_neg (by simp [hasW, h1, h2, h3])]
  exact nbhd_ori_of_ne (fun e => h1 (hinj _ _ ha hx e.symm)) (fun e => h2 (hinj _ _ hb hx e.symm))
    (fun e => h3 (hinj _ _ hc hx e.symm))

/-- every vertex of every face satisfies `D` -/
def AllD (D : W → Prop) (P : List (TriW W)) : Prop := ∀ u ∈ P, D u.1 ∧ D u.2.1 ∧ D u.2.2

lemma nbhd_lsum (hinj : ∀ u v, D u → D v → lab u = lab v → u = v) {x : W} (hx : D x) {P : List (TriW W)}
    (hP : AllD D P) : nbhd (lab x) (lsum lab P) = lsum lab (P.filter fun u => hasW u x) := by
  induction P with
  | nil => simp
  | cons u P ih =>
    have hP' : AllD D P := fun v hv => hP v (List.mem_cons_of_mem _ hv)
    rw [lsum_cons, nbhd_add, nbhd_ori_lab hinj hx (hP u List.mem_cons_self), ih hP']
    by_cases h : hasW u x <;> simp [h, List.filter_cons]

lemma nbhd2_lsum (hinj : ∀ u v, D u → D v → lab u = lab v → u = v) {a b : W} (ha : D a) (hb : D b)
    {P : List (TriW W)} (hP : AllD D P) :
    nbhd (lab a) (nbhd (lab b) (lsum lab P)) = lsum lab (P.filter fun u => hasW u a && hasW u b) := by
  rw [nbhd_lsum hinj hb hP, nbhd_lsum hinj ha (fun u hu => hP u (List.mem_filter.1 hu).1), List.filter_filter]

/-- the contraction of a face containing `x` -/
lemma contract_ori (x y u v : V) (hu : x ≠ u) (hv : x ≠ v) : contract x y (ori x u v) = ori y u v := by
  rw [contract, nbhd_ori_self, lk_ori_self hu hv, ← ori_eq_cone_edg]; abel

lemma lk_of_nbhd_zero {x : V} {M : Chain V} (h : nbhd x M = 0) : lk x M = 0 := by
  rw [← lk_nbhd_self, h, map_zero]

lemma contract_of_nbhd_zero {x y : V} {M : Chain V} (h : nbhd x M = 0) : contract x y M = M := by
  rw [contract, h, lk_of_nbhd_zero h, map_zero, sub_zero, add_zero]

lemma contract_add (x y : V) (M N : Chain V) : contract x y (M + N) = contract x y M + contract x y N := by
  simp only [contract, map_add, nbhd_add]; abel

/-- the renaming `a ↦ b` -/
def renW (a b : W) (u : TriW W) : TriW W :=
  ((if u.1 = a then b else u.1), (if u.2.1 = a then b else u.2.1), (if u.2.2 = a then b else u.2.2))

lemma contract_zero (x y : V) : contract x y (0 : Chain V) = 0 := by simp [contract]

/-- the contraction `x ↦ y` of any triangle: rename `x` to `y` -/
lemma contract_ori_gen (x y a b c : V) :
    contract x y (ori a b c) = ori (if a = x then y else a) (if b = x then y else b) (if c = x then y else c) := by
  by_cases hab : a = b
  · rw [hab, ori_self12, ori_self12, contract_zero]
  by_cases hbc : b = c
  · rw [hbc, ori_self23, ori_self23, contract_zero]
  by_cases hac : a = c
  · rw [hac, ori_self13, ori_self13, contract_zero]
  by_cases h1 : a = x
  · rw [if_pos h1, if_neg (fun e => hab (h1.trans e.symm)), if_neg (fun e => hac (h1.trans e.symm)), ← h1]
    exact contract_ori _ _ _ _ hab hac
  by_cases h2 : b = x
  · rw [if_neg h1, if_pos h2, if_neg (fun e => hbc (h2.trans e.symm)), ← ori_cycle a b c, h2,
      contract_ori _ _ _ _ (fun e => hbc (h2.trans e)) (fun e => hab (e.symm.trans h2.symm)), ori_cycle]
  by_cases h3 : c = x
  · rw [if_neg h1, if_neg h2, if_pos h3, ← ori_cycle a b c, ← ori_cycle b c a, h3,
      contract_ori _ _ _ _ (fun e => hac (e.symm.trans h3.symm)) (fun e => hbc (e.symm.trans h3.symm)),
      ori_cycle y a b]
  rw [if_neg h1, if_neg h2, if_neg h3]
  exact contract_of_nbhd_zero (nbhd_ori_of_ne (Ne.symm h1) (Ne.symm h2) (Ne.symm h3))

lemma contract_ori_lab (hinj : ∀ u v, D u → D v → lab u = lab v → u = v) {a b : W} (ha : D a)
    {u : TriW W} (hu : D u.1 ∧ D u.2.1 ∧ D u.2.2) :
    contract (lab a) (lab b) (ori (lab u.1) (lab u.2.1) (lab u.2.2)) =
      ori (lab (renW a b u).1) (lab (renW a b u).2.1) (lab (renW a b u).2.2) := by
  have e : ∀ v, D v → (if lab v = lab a then lab b else lab v) = lab (if v = a then b else v) := by
    intro v hv
    by_cases h : v = a
    · rw [if_pos h, if_pos (congrArg lab h)]
    · rw [if_neg h, if_neg (fun e => h (hinj _ _ hv ha e))]
  rw [contract_ori_gen, e _ hu.1, e _ hu.2.1, e _ hu.2.2]
  rfl

lemma contract_lsum (hinj : ∀ u v, D u → D v → lab u = lab v → u = v) {a b : W} (ha : D a)
    {P : List (TriW W)} (hP : AllD D P) : contract (lab a) (lab b) (lsum lab P) = lsum lab (P.map (renW a b)) := by
  induction P with
  | nil => simp [contract, lsum]
  | cons u P ih =>
    have hP' : AllD D P := fun v hv => hP v (List.mem_cons_of_mem _ hv)
    rw [lsum_cons, contract_add, contract_ori_lab hinj ha (hP u List.mem_cons_self), ih hP', List.map_cons,
      lsum_cons]

/-- the flip of the edge `ab` with triangles `abp`, `baq`: `−abp − baq + paq + qbp = ∂[a,b,p,q]` -/
lemma flip_identity (a b p q : V) :
    -(ori a b p + ori b a q) + (ori p a q + ori q b p) = bdry (tet a b p q) := by
  rw [bdry_tet, ori_swap12 a b q, ori_swap12 a p q, ← ori_cycle q b p]
  abel

end local_ops

section exec
variable {W : Type} [DecidableEq W] {Lf : Type}

/-- a symbolic play tree with leaf data in `Lf` -/
inductive STree (W Lf : Type) where
  | leaf (d : Lf) : STree W Lf
  | f3 (x a b c : W) (k : STree W Lf) : STree W Lf
  | f4 (x y p z q : W) (k1 k2 : STree W Lf) : STree W Lf
  | fc (a b p q : W) (kc kf : STree W Lf) : STree W Lf

/-- the numbered play -/
def STree.num (lab : W → V) : STree W Lf → Play V
  | .leaf _ => .leaf
  | .f3 x a b c k => .f3 (lab x) (lab a) (lab b) (lab c) (k.num lab)
  | .f4 x y p z q k1 k2 => .f4 (lab x) (lab y) (lab p) (lab z) (lab q) (k1.num lab) (k2.num lab)
  | .fc a b p q kc kf => .fc (lab a) (lab b) (lab p) (lab q) (kc.num lab) (kf.num lab)

/-- the faces of `P` are, as cyclic triangles with multiplicity, those of `S` -/
def cycPerm (key : TriW W → TriW W) (P S : List (TriW W)) : Bool := (P.map key).isPerm (S.map key)

/-- a face with three different vertices -/
def nondeg (u : TriW W) : Bool := decide (u.1 ≠ u.2.1) && decide (u.2.1 ≠ u.2.2) && decide (u.1 ≠ u.2.2)

/-- the executable play: `inner` marks the vertices a move may touch, `dom` the labelled domain, `key` the cyclic
normal form, `lf` the check at a leaf (given its face list, weight and counter) -/
def chk (inner dom : W → Bool) (key : TriW W → TriW W) (lf : Lf → List (TriW W) → ℤ → ℤ → Bool) :
    STree W Lf → List (TriW W) → ℤ → ℤ → Bool
  | .leaf d, P, w, n => lf d P w n
  | .f3 x a b c k, P, w, n =>
      inner x && dom a && dom b && dom c && decide (x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) &&
      cycPerm key (P.filter fun u => hasW u x) [(x, a, b), (x, b, c), (x, c, a)] &&
      chk inner dom key lf k ((P.filter fun u => !hasW u x) ++ [(a, b, c)]) (w - 1) (n - 1)
  | .f4 x y p z q k1 k2, P, w, n =>
      inner x && dom y && dom p && dom z && dom q && decide (x ≠ y ∧ x ≠ p ∧ x ≠ z ∧ x ≠ q ∧ y ≠ p ∧ y ≠ z ∧ y ≠ q ∧ p ≠ z ∧ p ≠ q ∧ z ≠ q) &&
      cycPerm key (P.filter fun u => hasW u x) [(x, y, p), (x, p, z), (x, z, q), (x, q, y)] &&
      chk inner dom key lf k1 ((P.filter fun u => !hasW u x) ++ [(y, p, z), (y, z, q)]) (w - 1) n &&
      chk inner dom key lf k2 ((P.filter fun u => !hasW u x) ++ [(p, z, q), (p, q, y)]) (w - 1) n
  | .fc a b p q kc kf, P, w, n =>
      inner a && inner b && dom p && dom q && decide (a ≠ b ∧ a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q ∧ p ≠ q) &&
      cycPerm key (P.filter fun u => hasW u a && hasW u b) [(a, b, p), (b, a, q)] &&
      chk inner dom key lf kc ((P.map (renW a b)).filter nondeg) (w - 1) n &&
      chk inner dom key lf kf ((P.filter fun u => !(hasW u a && hasW u b)) ++ [(p, a, q), (q, b, p)]) w (n + 1)

lemma lsum_filter_nondeg (lab : W → V) (P : List (TriW W)) : lsum lab (P.filter nondeg) = lsum lab P := by
  induction P with
  | nil => rfl
  | cons u P ih =>
    obtain ⟨x, y, z⟩ := u
    by_cases h : nondeg (x, y, z)
    · simp only [List.filter_cons, h, if_true, lsum_cons, ih]
    · simp only [List.filter_cons, h, Bool.false_eq_true, if_false, lsum_cons, ih]
      simp only [nondeg, Bool.and_eq_true, decide_eq_true_eq, not_and_or, not_not] at h
      rcases h with (rfl | rfl) | rfl
      · rw [ori_self12, zero_add]
      · rw [ori_self23, zero_add]
      · rw [ori_self13, zero_add]

lemma allD_filter {D : W → Prop} {P : List (TriW W)} (h : AllD D P) (p : TriW W → Bool) : AllD D (P.filter p) :=
  fun u hu => h u (List.mem_filter.1 hu).1

lemma allD_append {D : W → Prop} {P Q : List (TriW W)} (h1 : AllD D P) (h2 : AllD D Q) : AllD D (P ++ Q) := by
  intro u hu
  rcases List.mem_append.1 hu with hu | hu
  exacts [h1 u hu, h2 u hu]

lemma allD_ren {D : W → Prop} {P : List (TriW W)} (h : AllD D P) {a b : W} (hb : D b) : AllD D (P.map (renW a b)) := by
  intro u hu
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
  obtain ⟨h1, h2, h3⟩ := h v hv
  simp only [renW]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> assumption

/-- **Soundness of the executable play.** -/
theorem chk_sound {inner dom : W → Bool} {key : TriW W → TriW W} (hkey : ∀ u, IsRot u (key u))
    {lf : Lf → List (TriW W) → ℤ → ℤ → Bool} {lab : W → V}
    (hinj : ∀ u v, dom u → dom v → lab u = lab v → u = v) (hid : ∀ x, inner x → dom x)
    {R : Chain V} (hR : ∀ x, inner x → nbhd (lab x) R = 0)
    {Leaf : Chain V → ℤ → ℤ → Prop}
    (hleaf : ∀ d P w n, lf d P w n = true → AllD (fun v => dom v) P → Leaf (lsum lab P + R) w n) :
    ∀ (t : STree W Lf) (P : List (TriW W)) (w n : ℤ), AllD (fun v => dom v) P → chk inner dom key lf t P w n = true →
      (t.num lab).ok Leaf (lsum lab P + R) w n
  | .leaf d, P, w, n, hP, h => hleaf d P w n h hP
  | .f3 x a b c k, P, w, n, hP, h => by
      simp only [chk, Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨hx, ha⟩, hb⟩, hc⟩, hnd⟩, hperm⟩, hk⟩ := h
      have hxd := hid x hx
      have ne : ∀ {s t : W}, dom s → dom t → s ≠ t → lab s ≠ lab t := fun hs ht h e => h (hinj _ _ hs ht e)
      simp only [decide_eq_true_eq] at hnd
      obtain ⟨hxa, hxb, hxc, hab, hac, hbc⟩ := hnd
      have hS : nbhd (lab x) (lsum lab P + R) = ori (lab x) (lab a) (lab b) + ori (lab x) (lab b) (lab c) +
          ori (lab x) (lab c) (lab a) := by
        rw [nbhd_add, hR x hx, add_zero, nbhd_lsum hinj hxd hP,
          lsum_eq_of_perm lab hkey (List.isPerm_iff.1 hperm)]
        simp only [lsum_cons, lsum_nil, add_zero, add_assoc]
      refine ⟨⟨ne hxd ha hxa, ne hxd hb hxb, ne hxd hc hxc, ne ha hb hab, ne ha hc hac, ne hb hc hbc⟩, hS, ?_⟩
      have e : lsum lab P + R - nbhd (lab x) (lsum lab P + R) + ori (lab a) (lab b) (lab c) =
          lsum lab ((P.filter fun u => !hasW u x) ++ [(a, b, c)]) + R := by
        rw [nbhd_add, hR x hx, add_zero, nbhd_lsum hinj hxd hP, lsum_append, ← lsum_filter_add lab P (fun u => hasW u x)]
        simp only [lsum_cons, lsum_nil, add_zero]; abel
      rw [e]
      exact chk_sound hkey hinj hid hR hleaf k _ _ _
        (allD_append (allD_filter hP _) (by simp [AllD, ha, hb, hc])) hk
  | .f4 x y p z q k1 k2, P, w, n, hP, h => by
      simp only [chk, Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hx, hy⟩, hp⟩, hz⟩, hq⟩, hnd⟩, hperm⟩, hk1⟩, hk2⟩ := h
      have hxd := hid x hx
      have ne : ∀ {s t : W}, dom s → dom t → s ≠ t → lab s ≠ lab t := fun hs ht h e => h (hinj _ _ hs ht e)
      simp only [decide_eq_true_eq] at hnd
      obtain ⟨hxy, hxp, hxz, hxq, hyp, hyz, hyq, hpz, hpq, hzq⟩ := hnd
      have hS : nbhd (lab x) (lsum lab P + R) = ori (lab x) (lab y) (lab p) + ori (lab x) (lab p) (lab z) +
          ori (lab x) (lab z) (lab q) + ori (lab x) (lab q) (lab y) := by
        rw [nbhd_add, hR x hx, add_zero, nbhd_lsum hinj hxd hP,
          lsum_eq_of_perm lab hkey (List.isPerm_iff.1 hperm)]
        simp only [lsum_cons, lsum_nil, add_zero, add_assoc]
      refine ⟨⟨ne hxd hy hxy, ne hxd hp hxp, ne hxd hz hxz, ne hxd hq hxq, ne hy hp hyp, ne hy hz hyz, ne hy hq hyq,
        ne hp hz hpz, ne hp hq hpq, ne hz hq hzq⟩, hS, ?_, ?_⟩
      · have e : lsum lab P + R - nbhd (lab x) (lsum lab P + R) + (ori (lab y) (lab p) (lab z) +
            ori (lab y) (lab z) (lab q)) = lsum lab ((P.filter fun u => !hasW u x) ++ [(y, p, z), (y, z, q)]) + R := by
          rw [nbhd_add, hR x hx, add_zero, nbhd_lsum hinj hxd hP, lsum_append,
            ← lsum_filter_add lab P (fun u => hasW u x)]
          simp only [lsum_cons, lsum_nil, add_zero]; abel
        rw [e]
        exact chk_sound hkey hinj hid hR hleaf k1 _ _ _
          (allD_append (allD_filter hP _) (by simp [AllD, hy, hp, hz, hq])) hk1
      · have e : lsum lab P + R - nbhd (lab x) (lsum lab P + R) + (ori (lab p) (lab z) (lab q) +
            ori (lab p) (lab q) (lab y)) = lsum lab ((P.filter fun u => !hasW u x) ++ [(p, z, q), (p, q, y)]) + R := by
          rw [nbhd_add, hR x hx, add_zero, nbhd_lsum hinj hxd hP, lsum_append,
            ← lsum_filter_add lab P (fun u => hasW u x)]
          simp only [lsum_cons, lsum_nil, add_zero]; abel
        rw [e]
        exact chk_sound hkey hinj hid hR hleaf k2 _ _ _
          (allD_append (allD_filter hP _) (by simp [AllD, hy, hp, hz, hq])) hk2
  | .fc a b p q kc kf, P, w, n, hP, h => by
      simp only [chk, Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hp⟩, hq⟩, hnd⟩, hperm⟩, hkc⟩, hkf⟩ := h
      have had := hid a ha
      have hbd := hid b hb
      have ne : ∀ {s t : W}, dom s → dom t → s ≠ t → lab s ≠ lab t := fun hs ht h e => h (hinj _ _ hs ht e)
      simp only [decide_eq_true_eq] at hnd
      obtain ⟨hab, hap, haq, hbp, hbq, hpq⟩ := hnd
      have hRb : nbhd (lab a) (nbhd (lab b) R) = 0 := by rw [hR b hb, nbhd_zero]
      have hE2 : nbhd (lab a) (nbhd (lab b) (lsum lab P)) = ori (lab a) (lab b) (lab p) + ori (lab b) (lab a) (lab q) := by
        rw [nbhd2_lsum hinj had hbd hP, lsum_eq_of_perm lab hkey (List.isPerm_iff.1 hperm)]
        simp only [lsum_cons, lsum_nil, add_zero]
      refine ⟨⟨ne had hbd hab, ne had hp hap, ne had hq haq, ne hbd hp hbp, ne hbd hq hbq, ne hp hq hpq⟩,
        by rw [nbhd_add, nbhd_add, hRb, add_zero, hE2], ?_, ?_⟩
      · have e : contract (lab a) (lab b) (lsum lab P + R) = lsum lab ((P.map (renW a b)).filter nondeg) + R := by
          rw [contract_add, contract_lsum hinj had hP, contract_of_nbhd_zero (hR a ha), lsum_filter_nondeg]
        rw [e]
        exact chk_sound hkey hinj hid hR hleaf kc _ _ _ (allD_filter (allD_ren hP hbd) _) hkc
      · have e : lsum lab P + R + bdry (tet (lab a) (lab b) (lab p) (lab q)) =
            lsum lab ((P.filter fun u => !(hasW u a && hasW u b)) ++ [(p, a, q), (q, b, p)]) + R := by
          rw [← flip_identity, lsum_append, ← lsum_filter_add lab P (fun u => hasW u a && hasW u b),
            ← nbhd2_lsum hinj had hbd hP, hE2]
          simp only [lsum_cons, lsum_nil, add_zero]; abel
        rw [e]
        exact chk_sound hkey hinj hid hR hleaf kf _ _ _
          (allD_append (allD_filter hP _) (by simp [AllD, hp, hq, had, hbd])) hkf

end exec

end Tetvol
