import TetvolMarks
import Tetvol.Glue

/-! # Development finds every tube (spec notes/lean-spec-L8-handoff.md §4, completeness)

`Graph a b T F φ`: `φ` lays the lattice cylinder of period `(a, b)` and length `T` on the face list `F`, positively oriented,
with a vertex of degree other than 6 at the origin. `develop_of_graph`: the development from the image of the base triangle
succeeds, and its table is `φ`. -/

namespace Tetvol.Handoff
open TetvolCore TetvolCore.Marks

/-- the triple is a face of the list, up to rotation -/
def InF (F : List (ℕ × ℕ × ℕ)) (x y z : ℕ) : Prop := (x, y, z) ∈ F ∨ (y, z, x) ∈ F ∨ (z, x, y) ∈ F

lemma InF.rot {F : List (ℕ × ℕ × ℕ)} {x y z : ℕ} (h : InF F x y z) : InF F y z x := by
  unfold InF at *; tauto

/-- the labels are below `n`, and no directed edge is listed twice -/
structure Good (n : ℕ) (F : List (ℕ × ℕ × ℕ)) : Prop where
  lt : ∀ t ∈ F, t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n
  nodup : (TetvolCore.dedges F).Nodup

/-! ## The tables -/

lemma foldl_set_get? {α : Type*} (l : List (ℕ × α)) :
    ∀ (A : Array (Option α)), (l.map Prod.fst).Nodup → (∀ e ∈ l, e.1 < A.size) →
      (l.foldl (fun A e => A.set! e.1 (some e.2)) A).size = A.size ∧
      (∀ e ∈ l, (l.foldl (fun A e => A.set! e.1 (some e.2)) A)[e.1]? = some (some e.2)) ∧
      ∀ k, k ∉ l.map Prod.fst → (l.foldl (fun A e => A.set! e.1 (some e.2)) A)[k]? = A[k]? := by
  induction l with
  | nil => intro A _ _; simp
  | cons x l ih =>
    intro A hn hs
    simp only [List.map_cons, List.nodup_cons] at hn
    obtain ⟨h1, h2, h3⟩ := ih (A.set! x.1 (some x.2)) hn.2 (fun e he => by simpa using hs e (List.mem_cons_of_mem _ he))
    simp only [List.foldl_cons]
    refine ⟨by simpa using h1, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · rw [h3 _ hn.1]
        have := hs e (by simp)
        simp [Array.set!, this]
      · exact h2 e he
    · intro k hk
      simp only [List.map_cons, List.mem_cons, not_or] at hk
      rw [h3 k hk.2]
      simp [Array.set!, Ne.symm hk.1]

/-- the entries of the edge table of a face -/
def keys (n : ℕ) (F : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) :=
  F.flatMap fun t => [(t.1 * n + t.2.1, t.2.2), (t.2.1 * n + t.2.2, t.1), (t.2.2 * n + t.1, t.2.1)]

lemma mkTab_nx (n : ℕ) (F : List (ℕ × ℕ × ℕ)) :
    (mkTab n F).nx = (keys n F).foldl (fun A e => A.set! e.1 (some e.2)) (Array.replicate (n * n) none) := by
  simp only [mkTab, keys, List.foldl_flatMap, List.foldl_cons, List.foldl_nil]

lemma key_inj {n u v u' v' : ℕ} (hv : v < n) (hv' : v' < n) (h : u * n + v = u' * n + v') : u = u' ∧ v = v' := by
  have h1 : (u * n + v) / n = u := by rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, add_zero]
  have h2 : (u' * n + v') / n = u' := by rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv', add_zero]
  have : u = u' := by rw [← h1, ← h2, h]
  subst this
  exact ⟨rfl, by omega⟩

lemma keys_fst (n : ℕ) (F : List (ℕ × ℕ × ℕ)) : (keys n F).map Prod.fst = (TetvolCore.dedges F).map fun e => e.1 * n + e.2 := by
  simp only [keys, TetvolCore.dedges, List.map_flatMap]
  rfl

lemma mem_dedges_lt {n : ℕ} {F : List (ℕ × ℕ × ℕ)} (hF : Good n F) {e : ℕ × ℕ} (he : e ∈ TetvolCore.dedges F) : e.1 < n ∧ e.2 < n := by
  simp only [TetvolCore.dedges, List.mem_flatMap] at he
  obtain ⟨⟨a, b, c⟩, ht, he⟩ := he
  obtain ⟨h1, h2, h3⟩ := hF.lt _ ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩

/-- **The third vertex of a face is read off the table.** -/
lemma next_of_inF {n : ℕ} {F : List (ℕ × ℕ × ℕ)} (hF : Good n F) {u v w : ℕ} (h : InF F u v w) :
    (mkTab n F).next u v = some w := by
  have hk : (u * n + v, w) ∈ keys n F := by
    simp only [keys, List.mem_flatMap, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    rcases h with h | h | h
    · exact ⟨_, h, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, .inr (.inr ⟨rfl, rfl⟩)⟩
    · exact ⟨_, h, .inr (.inl ⟨rfl, rfl⟩)⟩
  have hn : ((keys n F).map Prod.fst).Nodup := by
    rw [keys_fst]
    refine hF.nodup.map_on fun e he e' he' h => ?_
    obtain ⟨h1, h2⟩ := key_inj (mem_dedges_lt hF he).2 (mem_dedges_lt hF he').2 h
    exact Prod.ext h1 h2
  have hs : ∀ e ∈ keys n F, e.1 < (Array.replicate (n * n) (none : Option ℕ)).size := by
    intro e he
    have : e.1 ∈ (keys n F).map Prod.fst := List.mem_map_of_mem he
    rw [keys_fst] at this
    obtain ⟨d, hd, hd'⟩ := List.mem_map.mp this
    obtain ⟨h1, h2⟩ := mem_dedges_lt hF hd
    rw [Array.size_replicate, ← hd']
    calc d.1 * n + d.2 < d.1 * n + n := by omega
      _ = (d.1 + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right _ h1
  have := (foldl_set_get? (keys n F) (Array.replicate (n * n) none) hn hs).2.1 _ hk
  simp only [Tab.next]
  rw [mkTab_nx]
  change (((keys n F).foldl _ _)[u * n + v]?).join = some w
  rw [this]
  rfl

/-! ## Reduction modulo the period -/

section lattice
variable {a b : ℕ}

lemma reduceMod_eq (z : ℤ × ℤ) : ∃ k : ℤ, reduceMod a b z = (z.1 + k * a, z.2 + k * b) :=
  ⟨-((z.1 + z.2) / ((a : ℤ) + b)), by simp only [reduceMod]; ext <;> ring⟩

lemma reduceMod_idem (hab : 0 < a + b) (z : ℤ × ℤ) : reduceMod a b (reduceMod a b z) = reduceMod a b z := by
  obtain ⟨k, hk⟩ := reduceMod_eq (a := a) (b := b) z
  conv_lhs => rw [hk]
  exact reduceMod_shift hab z k

lemma level_reduceMod (z : ℤ × ℤ) : level a b (reduceMod a b z) = level a b z := by
  obtain ⟨k, hk⟩ := reduceMod_eq (a := a) (b := b) z
  rw [hk]; exact level_shift z k

end lattice

/-! ## Tubes in a face list -/

/-- `φ` lays the cylinder of period `(a, b)` and length `T` on `F`, positively oriented, the origin of degree other than 6 -/
structure Graph (a b T : ℕ) (N : Tab) (F : List (ℕ × ℕ × ℕ)) (φ : ℤ × ℤ → ℕ) : Prop where
  per : ∀ z : ℤ × ℤ, ∀ k : ℤ, φ (z.1 + k * a, z.2 + k * b) = φ z
  face : ∀ D, active a b T D = true → InF F (φ (Marks.tri D).1) (φ (Marks.tri D).2.1) (φ (Marks.tri D).2.2)
  inner : ∀ z z' : ℤ × ℤ, 0 < level a b z → level a b z < T → 0 < level a b z' → level a b z' < T → φ z = φ z' →
    reduceMod a b z = reduceMod a b z'
  flat : ∀ z : ℤ × ℤ, 0 < level a b z → level a b z < T → N.dg (φ z) = 6
  origin : N.dg (φ (0, 0)) ≠ 6
  top : ∃ z : ℤ × ℤ, level a b z = T ∧ N.dg (φ z) ≠ 6

variable {a b T : ℕ} {N : Tab} {F : List (ℕ × ℕ × ℕ)} {φ : ℤ × ℤ → ℕ}

lemma Graph.red (G : Graph a b T N F φ) (z : ℤ × ℤ) : φ (reduceMod a b z) = φ z := by
  obtain ⟨k, hk⟩ := reduceMod_eq (a := a) (b := b) z
  rw [hk]; exact G.per z k

/-- a table that agrees with `φ` -/
def Agrees (a b : ℕ) (φ : ℤ × ℤ → ℕ) (L : Lay) : Prop := ∀ e ∈ L, reduceMod a b e.1 = e.1 ∧ e.2 = φ e.1

/-- the points placed -/
def placed (L : Lay) : List Pt := L.map Prod.fst

lemma at_of_placed (G : Graph a b T N F φ) {L : Lay} (hL : Agrees a b φ L) {z : ℤ × ℤ}
    (hz : reduceMod a b z ∈ placed L) : Lay.at a b L z = some (φ z) := by
  obtain ⟨e, he, hez⟩ := List.mem_map.mp hz
  unfold Lay.at
  dsimp only
  generalize hf : List.find? _ L = o
  cases o with
  | none => exact absurd (List.find?_eq_none.mp hf e he) (by simp [hez])
  | some e' =>
    have h1 := List.mem_of_find?_eq_some hf
    have h2 : e'.1 = reduceMod a b z := by simpa using List.find?_some hf
    rw [Option.map_some, (hL e' h1).2, h2, G.red]

lemma placed_of_at {L : Lay} {z : ℤ × ℤ} {v : ℕ} (h : Lay.at a b L z = some v) : (reduceMod a b z, v) ∈ L := by
  unfold Lay.at at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  have h2 : e.1 = reduceMod a b z := by simpa using List.find?_some he
  rw [← h2]; exact List.mem_of_find?_eq_some he

/-- **Placing the right vertex succeeds.** -/
lemma put_of_graph (hab : 0 < a + b) (G : Graph a b T N F φ) {L : Lay} (hL : Agrees a b φ L) (z : ℤ × ℤ) :
    ∃ L', put a b T N L z (φ z) = some L' ∧ Agrees a b φ L' ∧ (∀ w, w ∈ placed L' ↔ w = reduceMod a b z ∨ w ∈ placed L) := by
  by_cases hz : reduceMod a b z ∈ placed L
  · refine ⟨L, ?_, hL, fun w => ⟨.inr, ?_⟩⟩
    · simp [put, at_of_placed G hL hz]
    · rintro (rfl | h)
      · exact hz
      · exact h
  · have hn : Lay.at a b L z = none := by
      cases h : Lay.at a b L z with
      | none => rfl
      | some v => exact absurd (List.mem_map_of_mem (f := Prod.fst) (placed_of_at h)) hz
    have hA : Agrees a b φ ((reduceMod a b z, φ z) :: L) := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨reduceMod_idem hab z, (G.red z).symm⟩
      · exact hL e he
    refine ⟨(reduceMod a b z, φ z) :: L, ?_, hA, fun w => by simp [placed]⟩
    simp only [put, hn, level_reduceMod]
    split_ifs with h1 h2
    · rfl
    · exfalso
      apply h2
      refine ⟨G.flat z h1.1 h1.2, List.all_eq_true.mpr fun e he => ?_⟩
      by_contra hc
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨h3, h4⟩, h5⟩ := hc
      have := G.inner e.1 z h4 h5 h1.1 h1.2 (by rw [← (hL e he).2, h3])
      rw [(hL e he).1] at this
      exact hz (this ▸ List.mem_map_of_mem he)
    · rfl

/-- one step of the check of the traversal: its first two corners are placed, and it is an active triangle -/
def stepOK (a b T : ℕ) (P : Option (List Pt)) (s : Step) : Option (List Pt) :=
  P.bind fun P => if P.contains (reduceMod a b s.1) && P.contains (reduceMod a b s.2.1) &&
    (actives a b T).any (fun D => (rots (Marks.tri D)).contains s) then some (reduceMod a b s.2.2 :: P) else none

/-- the traversal is sound: each step is an active triangle with its first two corners placed, and at the end every corner
of the listed active triangles is placed (checked for each type) -/
def stepsOK (a b T : ℕ) : Bool :=
  match (steps a b T).foldl (stepOK a b T)
      (some [reduceMod a b (Marks.tri base).2.2, reduceMod a b (Marks.tri base).2.1, reduceMod a b (Marks.tri base).1]) with
  | some P => (actives a b T).all fun D =>
      P.contains (reduceMod a b (Marks.tri D).1) && P.contains (reduceMod a b (Marks.tri D).2.1) && P.contains (reduceMod a b (Marks.tri D).2.2)
  | none => false

lemma inF_of_rots (G : Graph a b T N F φ) {D : Bool × Pt} (hD : active a b T D = true) {s : Step} (hs : s ∈ rots (Marks.tri D)) :
    InF F (φ s.1) (φ s.2.1) (φ s.2.2) := by
  have h := G.face D hD
  simp only [rots, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact h
  · exact h.rot
  · exact h.rot.rot

lemma foldl_stepOK_none (a b T : ℕ) (S : List Step) : S.foldl (stepOK a b T) none = none := by
  induction S with
  | nil => rfl
  | cons s S ih => simpa [stepOK] using ih

/-- the step of `develop` -/
def devStep (a b T : ℕ) (N : Tab) (L : Lay) (s : Step) : Option Lay := do
  let x ← Lay.at a b L s.1
  let y ← Lay.at a b L s.2.1
  let z ← N.next x y
  put a b T N L s.2.2 z

lemma actives_active {a b T : ℕ} {D : Bool × Pt} (h : D ∈ actives a b T) : active a b T D = true :=
  (List.mem_filter.mp h).2

lemma run_of_graph (hab : 0 < a + b) (G : Graph a b T N F φ) (hN : ∀ u v w, InF F u v w → N.next u v = some w) (S : List Step) :
    ∀ (L : Lay) (P Q : List Pt), Agrees a b φ L → (∀ w ∈ P, w ∈ placed L) → S.foldl (stepOK a b T) (some P) = some Q →
      ∃ L', S.foldlM (devStep a b T N) L = some L' ∧ Agrees a b φ L' ∧ ∀ w ∈ Q, w ∈ placed L' := by
  induction S with
  | nil =>
    intro L P Q hL hP h
    obtain rfl : P = Q := by simpa using h
    exact ⟨L, rfl, hL, hP⟩
  | cons s S ih =>
    intro L P Q hL hP h
    simp only [List.foldl_cons, stepOK, Option.bind_some] at h
    split_ifs at h with hc
    · simp only [Bool.and_eq_true, List.contains_iff_mem, List.any_eq_true] at hc
      obtain ⟨⟨h1, h2⟩, D, hD, hs⟩ := hc
      obtain ⟨L1, e1, hL1, hp1⟩ := put_of_graph hab G hL s.2.2
      obtain ⟨L', e', hL', hp'⟩ := ih L1 _ Q hL1 (fun w hw => (hp1 w).mpr ((List.mem_cons.mp hw).imp id (hP w))) h
      refine ⟨L', ?_, hL', hp'⟩
      have hstep : devStep a b T N L s = some L1 := by
        simp only [devStep, at_of_placed G hL (hP _ h1), at_of_placed G hL (hP _ h2),
          hN _ _ _ (inF_of_rots G (actives_active hD) hs), Option.bind_eq_bind, Option.bind_some, e1]
      rw [List.foldlM_cons, hstep]
      exact e'
    · exact absurd h (by rw [foldl_stepOK_none]; simp)

/-- every point of height `T` is a corner of an active triangle of the list, up to the period -/
def topOK (a b T : ℕ) : Bool :=
  (levelPoints a b T).all fun z => (actives a b T).any fun D =>
    z == reduceMod a b (Marks.tri D).1 || z == reduceMod a b (Marks.tri D).2.1 || z == reduceMod a b (Marks.tri D).2.2

/-- a reduced point of level `ℓ` is in the list of them -/
lemma mem_levelPoints (hab : 0 < a + b) {z : ℤ × ℤ} (hz : reduceMod a b z = z) : z ∈ levelPoints a b (level a b z) := by
  obtain ⟨x, y⟩ := z
  have hc : (0 : ℤ) < (a : ℤ) + b := by exact_mod_cast hab
  have hk : (x + y) / ((a : ℤ) + b) = 0 := by
    simp only [reduceMod, Prod.mk.injEq] at hz
    have h3 : (x + y) / ((a : ℤ) + b) * ((a : ℤ) + b) = 0 := by linarith [hz.1, hz.2]
    exact (mul_eq_zero.mp h3).resolve_right hc.ne'
  have h0 : 0 ≤ x + y := by
    by_contra h
    have := Int.ediv_neg_of_neg_of_pos (not_le.mp h) hc
    omega
  have h1 : x + y < (a : ℤ) + b := by
    have := Int.lt_ediv_add_one_mul_self (x + y) hc
    rw [hk] at this
    linarith
  simp only [levelPoints, List.mem_filterMap, List.mem_range]
  refine ⟨(x + y).toNat, by omega, ?_⟩
  have hs : (((x + y).toNat : ℕ) : ℤ) = x + y := Int.toNat_of_nonneg h0
  have hL : (b : ℤ) * (x + y) - level a b (x, y) = y * ((a : ℤ) + b) := by simp only [level]; ring
  rw [hs, hL, Int.mul_emod_left, Int.mul_ediv_cancel _ hc.ne']
  simp

/-- **A tube is found**: the development from the image of the base triangle succeeds, and its table is the tube's map on every
corner of every listed active triangle. -/
theorem develop_of_graph (hab : 0 < a + b) (hS : stepsOK a b T = true) (hT : topOK a b T = true) (G : Graph a b T N F φ)
    (hN : ∀ u v w, InF F u v w → N.next u v = some w) :
    ∃ L, develop a b T N (steps a b T) (φ (Marks.tri base).1) (φ (Marks.tri base).2.1) (φ (Marks.tri base).2.2) = some L ∧ Agrees a b φ L ∧
      ∀ D ∈ actives a b T, ∀ z ∈ [(Marks.tri D).1, (Marks.tri D).2.1, (Marks.tri D).2.2], Lay.at a b L z = some (φ z) := by
  obtain ⟨L1, e1, hL1, hp1⟩ := put_of_graph hab G (L := []) (by simp [Agrees]) (Marks.tri base).1
  obtain ⟨L2, e2, hL2, hp2⟩ := put_of_graph hab G hL1 (Marks.tri base).2.1
  obtain ⟨L3, e3, hL3, hp3⟩ := put_of_graph hab G hL2 (Marks.tri base).2.2
  unfold stepsOK at hS
  split at hS
  case h_2 => exact absurd hS (by simp)
  case h_1 Q hQ =>
  obtain ⟨L, e, hL, hp⟩ := run_of_graph hab G hN (steps a b T) L3 _ Q hL3 (by
    intro w hw
    rw [hp3, hp2, hp1]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    tauto) hQ
  have hall : ∀ D ∈ actives a b T, ∀ z ∈ [(Marks.tri D).1, (Marks.tri D).2.1, (Marks.tri D).2.2], Lay.at a b L z = some (φ z) := by
    intro D hD z hz
    have h1 := List.all_eq_true.mp hS D hD
    simp only [Bool.and_eq_true, List.contains_iff_mem] at h1
    refine at_of_placed G hL (hp _ ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact h1.1.1
    · exact h1.1.2
    · exact h1.2
  refine ⟨L, ?_, hL, hall⟩
  have h0 : ¬ N.dg (φ (Marks.tri base).2.2) = 6 := G.origin
  have htop : (L.any fun e => level a b e.1 == T && N.dg e.2 != 6) = true := by
    obtain ⟨z, hz, hd⟩ := G.top
    have h1 : reduceMod a b z ∈ levelPoints a b T := by
      have := mem_levelPoints hab (reduceMod_idem hab z)
      rwa [level_reduceMod, hz] at this
    obtain ⟨D, hD, h2⟩ := List.any_eq_true.mp (List.all_eq_true.mp hT _ h1)
    have h3 : ∃ z' ∈ [(Marks.tri D).1, (Marks.tri D).2.1, (Marks.tri D).2.2], reduceMod a b z = reduceMod a b z' := by
      simp only [Bool.or_eq_true, beq_iff_eq] at h2
      rcases h2 with (h | h) | h
      · exact ⟨_, by simp, h⟩
      · exact ⟨_, by simp, h⟩
      · exact ⟨_, by simp, h⟩
    obtain ⟨z', hz', h4⟩ := h3
    have h5 := placed_of_at (hall D hD z' hz')
    refine List.any_eq_true.mpr ⟨_, h5, ?_⟩
    rw [← h4, level_reduceMod, hz, ← G.red z', ← h4, G.red]
    simpa using hd
  simp only [develop, if_neg h0, e1, e2, e3, Option.bind_eq_bind, Option.bind_some, pure_bind]
  change Option.bind ((steps a b T).foldlM (devStep a b T N) L3) _ = some L
  rw [e, Option.bind_some]
  exact if_pos htop


/-- both checks of the traversal, for the twelve types at length `c + d` -/
theorem steps_ok : ∀ ab ∈ [(2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)],
    stepsOK ab.1 ab.2 (ab.1 + ab.2 + Nat.gcd ab.1 ab.2) = true ∧ topOK ab.1 ab.2 (ab.1 + ab.2 + Nat.gcd ab.1 ab.2) = true := by
  decide +kernel

end Tetvol.Handoff
