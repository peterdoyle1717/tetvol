import Tetvol.Basic

/-!
# Deciding `IsNet` for nets on `Fin n`

`closed` (boundary zero) is equivalent to: every directed edge occurs as often as its reverse
(`bdry_chain_eq_zero_iff`). With it, every field of `IsNet` is decidable for nets on `Fin n`.
-/

namespace Tetvol
open Taut

variable {V : Type*} [LinearOrder V]
set_option linter.unusedSectionVars false

/-- `(u,v)` is a directed edge of the oriented triangle `f` -/
def IsDir (f : V × V × V) (u v : V) : Prop :=
  (f.1 = u ∧ f.2.1 = v) ∨ (f.2.1 = u ∧ f.2.2 = v) ∨ (f.2.2 = u ∧ f.1 = v)

instance [DecidableEq V] (f : V × V × V) (u v : V) : Decidable (IsDir f u v) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- the number of triangles with directed edge `(u,v)` -/
def dcount (F : Finset (V × V × V)) (u v : V) : ℕ := (F.filter (fun f => IsDir f u v)).card

lemma edg_eq (x y : V) :
    edg x y = if x = y then 0 else (if y < x then -1 else 1 : ℤ) • Finsupp.single {x, y} 1 := by
  rw [edg, cone_single, one_smul, coneGen]
  by_cases h : x = y
  · simp [h]
  · rw [if_neg (by simpa using h), if_neg h]
    congr 1
    simp only [sgn, cnt, Finset.filter_singleton]
    split <;> simp

lemma pair_eq_pair {x y u v : V} (hxy : x ≠ y) (h : ({x, y} : Finset V) = {u, v}) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have hx : x ∈ ({u, v} : Finset V) := h ▸ by simp
  have hy : y ∈ ({u, v} : Finset V) := h ▸ by simp
  have hu : u ∈ ({x, y} : Finset V) := h.symm ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hu
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

lemma edg_apply_pair {u v : V} (huv : u < v) (x y : V) :
    edg x y {u, v} = (if x = u ∧ y = v then 1 else 0) - (if x = v ∧ y = u then 1 else 0) := by
  rw [edg_eq]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl, if_neg (fun h => huv.ne (h.1.symm.trans h.2)), if_neg (fun h => huv.ne (h.2.symm.trans h.1))]
    simp
  · rw [if_neg hxy, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases he : ({x, y} : Finset V) = {u, v}
    · rw [if_pos he]
      rcases pair_eq_pair hxy he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [if_neg (not_lt.mpr huv.le), if_pos ⟨rfl, rfl⟩, if_neg (fun h => hxy h.1)]; simp
      · rw [if_pos huv, if_neg (fun h => hxy h.1), if_pos ⟨rfl, rfl⟩]; simp
    · rw [if_neg he, mul_zero]
      rw [if_neg (fun h => he (by rw [h.1, h.2])), if_neg (fun h => he (by rw [h.1, h.2, Finset.pair_comm]))]
      simp

lemma edg_apply_of_ne {x y : V} {s : Finset V} (h : s ≠ {x, y}) : edg x y s = 0 := by
  rw [edg_eq]; split
  · rfl
  · rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne h, smul_zero]

lemma bdry_ori_cyc (a b c : V) : bdry (ori a b c) = edg a b + edg b c + edg c a := by
  rw [bdry_ori, edg_anti a c]; abel

lemma bdry_chain (N : Net V) :
    bdry N.chain = ∑ f ∈ N.faces, (edg f.1 f.2.1 + edg f.2.1 f.2.2 + edg f.2.2 f.1) := by
  rw [Net.chain, map_sum]
  exact Finset.sum_congr rfl fun f _ => bdry_ori_cyc _ _ _

lemma indicator_dir {f : V × V × V} (hd : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.1 ≠ f.2.2) (u v : V) :
    ((if f.1 = u ∧ f.2.1 = v then 1 else 0) + (if f.2.1 = u ∧ f.2.2 = v then 1 else 0) +
      (if f.2.2 = u ∧ f.1 = v then 1 else 0) : ℤ) = if IsDir f u v then 1 else 0 := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨h1, h2, h3⟩ := hd
  simp only [IsDir]
  split_ifs <;> simp_all <;> tauto

lemma bdry_chain_apply_pair {N : Net V} (hd : ∀ f ∈ N.faces, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.1 ≠ f.2.2)
    {u v : V} (huv : u < v) :
    bdry N.chain {u, v} = (dcount N.faces u v : ℤ) - dcount N.faces v u := by
  rw [bdry_chain, Finset.sum_apply']
  simp only [Finsupp.add_apply, edg_apply_pair huv]
  have key : ∀ f ∈ N.faces, ((if f.1 = u ∧ f.2.1 = v then 1 else 0) - (if f.1 = v ∧ f.2.1 = u then 1 else 0) +
      ((if f.2.1 = u ∧ f.2.2 = v then 1 else 0) - (if f.2.1 = v ∧ f.2.2 = u then 1 else 0)) +
      ((if f.2.2 = u ∧ f.1 = v then 1 else 0) - (if f.2.2 = v ∧ f.1 = u then 1 else 0)) : ℤ) =
      (if IsDir f u v then 1 else 0) - (if IsDir f v u then 1 else 0) := by
    intro f hf
    rw [← indicator_dir (hd f hf), ← indicator_dir (hd f hf)]; ring
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, dcount, dcount, Finset.card_filter,
    Finset.card_filter]
  push_cast; rfl

theorem bdry_chain_eq_zero_iff {N : Net V} (hd : ∀ f ∈ N.faces, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.1 ≠ f.2.2) :
    bdry N.chain = 0 ↔ ∀ u v, u < v → dcount N.faces u v = dcount N.faces v u := by
  constructor
  · intro h u v huv
    have := bdry_chain_apply_pair hd huv
    rw [h, Finsupp.coe_zero, Pi.zero_apply] at this
    omega
  · intro h
    ext s
    rw [Finsupp.coe_zero, Pi.zero_apply]
    by_cases hs : ∃ u v, u < v ∧ s = {u, v}
    · obtain ⟨u, v, huv, rfl⟩ := hs
      rw [bdry_chain_apply_pair hd huv, h u v huv, sub_self]
    · rw [bdry_chain, Finset.sum_apply']
      refine Finset.sum_eq_zero fun f _ => ?_
      have hne : ∀ x y : V, s ≠ {x, y} ∨ x = y := by
        intro x y
        by_contra hc
        push Not at hc
        rcases lt_or_gt_of_ne hc.2 with hlt | hlt
        · exact hs ⟨x, y, hlt, hc.1⟩
        · exact hs ⟨y, x, hlt, by rw [hc.1, Finset.pair_comm]⟩
      have z : ∀ x y : V, edg x y s = 0 := by
        intro x y
        rcases hne x y with h' | rfl
        · exact edg_apply_of_ne h'
        · rw [edg_eq, if_pos rfl]; rfl
      simp only [Finsupp.add_apply, z, add_zero]

/-! ## Decidability on `Fin n` -/

section Reach
variable {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

/-- one breadth-first step: `r` and its neighbours -/
def reachStep (r : Finset W) : Finset W := r ∪ Finset.univ.filter (fun v => ∃ u ∈ r, G.Adj u v)

/-- the vertices within `k` steps of `a` (breadth-first closure) -/
def reach (a : W) : ℕ → Finset W
  | 0 => {a}
  | k + 1 => reachStep G (reach a k)

lemma reachable_of_mem_reach {a : W} : ∀ {k : ℕ} {v : W}, v ∈ reach G a k → G.Reachable a v
  | 0, v, h => by rw [reach, Finset.mem_singleton] at h; subst h; rfl
  | k + 1, v, h => by
    rw [reach, reachStep, Finset.mem_union, Finset.mem_filter] at h
    rcases h with h | ⟨-, u, hu, huv⟩
    · exact reachable_of_mem_reach h
    · exact (reachable_of_mem_reach hu).trans huv.reachable

lemma reach_mono (a : W) (k : ℕ) : reach G a k ⊆ reach G a (k + 1) := by
  intro v hv; rw [reach, reachStep]; exact Finset.mem_union_left _ hv

lemma reach_mono' (a : W) {j k : ℕ} (h : j ≤ k) : reach G a j ⊆ reach G a k := by
  induction k with
  | zero => rw [Nat.le_zero.mp h]
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le h with h' | rfl
    · exact (ih (Nat.lt_succ_iff.mp h')).trans (reach_mono G a k)
    · exact Finset.Subset.refl _

lemma mem_reach_of_walk {a : W} : ∀ {x v : W} (p : G.Walk x v) {j : ℕ}, x ∈ reach G a j →
    v ∈ reach G a (j + p.length)
  | _, _, .nil, j, h => by simpa using h
  | _, _, .cons (v := u) hxu q, j, h => by
    have hu : u ∈ reach G a (j + 1) := by
      rw [reach, reachStep, Finset.mem_union, Finset.mem_filter]
      exact Or.inr ⟨Finset.mem_univ _, _, h, hxu⟩
    have := mem_reach_of_walk q hu
    rwa [SimpleGraph.Walk.length_cons, ← add_assoc, add_right_comm]

theorem reachable_iff_mem_reach (a b : W) : G.Reachable a b ↔ b ∈ reach G a (Fintype.card W) := by
  refine ⟨fun ⟨p⟩ => ?_, reachable_of_mem_reach G⟩
  classical
  let q := p.toPath
  have hq := q.2.length_lt
  have h0 : a ∈ reach G a 0 := by rw [reach]; exact Finset.mem_singleton_self a
  have := mem_reach_of_walk G q.1 h0
  rw [zero_add] at this
  exact reach_mono' G a hq.le this

/-- breadth-first closure that stops at a fixpoint -/
def reachUpTo (r : Finset W) : ℕ → Finset W
  | 0 => r
  | k + 1 => if reachStep G r = r then r else reachUpTo (reachStep G r) k

lemma reach_eq_iterate (a : W) : ∀ k, reach G a k = (reachStep G)^[k] {a}
  | 0 => rfl
  | k + 1 => by rw [reach, reach_eq_iterate a k, Function.iterate_succ_apply']

lemma reachUpTo_eq_iterate : ∀ (k : ℕ) (r : Finset W), reachUpTo G r k = (reachStep G)^[k] r
  | 0, _ => rfl
  | k + 1, r => by
    rw [reachUpTo]
    split_ifs with h
    · exact (Function.iterate_fixed h (k + 1)).symm
    · rw [reachUpTo_eq_iterate k, Function.iterate_succ_apply]

lemma reach_eq_reachUpTo (a : W) (k : ℕ) : reach G a k = reachUpTo G {a} k := by
  rw [reach_eq_iterate, reachUpTo_eq_iterate]

/-- connectivity on `s` from a single source -/
theorem connOn_iff_source (s : Finset W) :
    ConnOn G s ↔ s = ∅ ∨ ∃ a ∈ s, ∀ b ∈ s, b ∈ reachUpTo G {a} (Fintype.card W) := by
  simp only [← reach_eq_reachUpTo, ← reachable_iff_mem_reach]
  constructor
  · intro h
    rcases s.eq_empty_or_nonempty with hs | ⟨a, ha⟩
    · exact Or.inl hs
    · exact Or.inr ⟨a, ha, h a ha⟩
  · rintro (rfl | ⟨a0, -, h⟩) a ha b hb
    · simp at ha
    · exact (h a ha).symm.trans (h b hb)

instance (priority := high) decConnOn (s : Finset W) : Decidable (ConnOn G s) :=
  decidable_of_iff _ (connOn_iff_source G s).symm

end Reach

lemma injOn_tri_iff (F : Finset (V × V × V)) :
    Set.InjOn tri (F : Set (V × V × V)) ↔ ∀ f ∈ F, ∀ g ∈ F, tri f = tri g → f = g := by
  rfl

/-- `IsNet` with `closed` and `inj` replaced by their decidable equivalents -/
structure IsNetB {n : ℕ} (N : Net (Fin n)) : Prop where
  distinct : ∀ f ∈ N.faces, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.1 ≠ f.2.2
  inj : ∀ f ∈ N.faces, ∀ g ∈ N.faces, tri f = tri g → f = g
  sphere : IsSphere2 N.σ
  closed : ∀ u v : Fin n, u < v → dcount N.faces u v = dcount N.faces v u
  maxdeg : ∀ v, N.deg v ≤ 6

/-! Bounded quantifiers `∀ x ∈ s` are decided by running through `s`, not through the whole (finite) type: otherwise
`∀ f ∈ σ` over `Finset (Finset (Fin n))` enumerates all 2^n subsets. -/
attribute [local instance 2000] Finset.decidableDforallFinset

/-- adjacency in the 1-skeleton without building the edge set -/
instance (priority := high) skelAdjDec {W : Type*} [LinearOrder W] (σ : Finset (Finset W)) :
    DecidableRel (skel σ).Adj :=
  fun a b => decidable_of_iff (a ≠ b ∧ ∃ f ∈ σ, a ∈ f ∧ b ∈ f) (by
    show _ ↔ (a ≠ b ∧ {a, b} ∈ edgesOf σ)
    rw [mem_edgesOf]
    constructor
    · rintro ⟨hab, f, hf, ha, hb⟩
      exact ⟨hab, f, hf, Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩, Finset.card_pair hab⟩
    · rintro ⟨hab, f, hf, hs, -⟩
      exact ⟨hab, f, hf, hs (Finset.mem_insert_self _ _), hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩)

instance {n : ℕ} (N : Net (Fin n)) : Decidable (IsSphere2 N.σ) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _) ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

instance {n : ℕ} (N : Net (Fin n)) : Decidable (IsNetB N) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _) ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

theorem isNet_iff_isNetB {n : ℕ} (N : Net (Fin n)) : IsNet N ↔ IsNetB N := by
  constructor
  · intro h
    exact ⟨h.distinct, (injOn_tri_iff _).mp h.inj, h.sphere, (bdry_chain_eq_zero_iff h.distinct).mp h.closed,
      h.maxdeg⟩
  · intro h
    exact ⟨h.distinct, (injOn_tri_iff _).mpr h.inj, h.sphere, (bdry_chain_eq_zero_iff h.distinct).mpr h.closed,
      h.maxdeg⟩

instance {n : ℕ} (N : Net (Fin n)) : Decidable (IsNet N) := decidable_of_iff _ (isNet_iff_isNetB N).symm

end Tetvol
