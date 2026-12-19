import Tetvol.Handoff.Defs
import Tetvol.Handoff.Develop
import Tetvol.Bridge.Net
import Tetvol.Cover.Transfer

/-! # A tube of a Chambers net, read in the tables of the check (spec notes/lean-spec-L8-handoff.md §4)

`flist N ε`: the faces of `N` over ℕ, each reversed if `ε = −1`. Its rotations are the oriented faces `IsFace N ε`, its table
degrees are the link lengths, and a tube of sign `ε` with a vertex of degree other than 6 at the origin is a `Graph` in it. -/

namespace Tetvol.Handoff
open Chambers Chambers.Tube TetvolCore TetvolCore.Marks

variable {n : ℕ} {N : Chambers.Net n} {a b T : ℕ} {ε : ℤ}

/-- the faces of `N` over ℕ, oriented by `ε` -/
def flist (N : Chambers.Net n) (ε : ℤ) : List (ℕ × ℕ × ℕ) :=
  if ε = 1 then N.faces.map (fun t => (t.1.val, t.2.1.val, t.2.2.val))
  else Marks.rev (N.faces.map (fun t => (t.1.val, t.2.1.val, t.2.2.val)))

lemma mem_flist (hε : ε = 1 ∨ ε = -1) {t : ℕ × ℕ × ℕ} : t ∈ flist N ε ↔ ∃ f ∈ N.faces,
    t = if ε = 1 then (f.1.val, f.2.1.val, f.2.2.val) else (f.1.val, f.2.2.val, f.2.1.val) := by
  unfold flist
  rcases hε with rfl | rfl
  · simp [eq_comm]
  · simp only [Marks.rev, show ¬ ((-1 : ℤ) = 1) by decide, if_false, List.mem_map]
    constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨f, hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩; exact ⟨_, ⟨f, hf, rfl⟩, rfl⟩

/-- **The oriented faces are the rotations of the list.** -/
lemma inF_flist (hε : ε = 1 ∨ ε = -1) (x y z : Fin n) : InF (flist N ε) x y z ↔ IsFace N ε x y z := by
  unfold InF IsFace
  simp only [mem_flist hε]
  rcases hε with rfl | rfl
  · simp only [if_true, Prod.mk.injEq, Fin.val_inj]
    constructor
    · rintro (⟨⟨p, q, r⟩, hf, rfl, rfl, rfl⟩ | ⟨⟨p, q, r⟩, hf, rfl, rfl, rfl⟩ | ⟨⟨p, q, r⟩, hf, rfl, rfl, rfl⟩) <;>
        exact ⟨_, hf, by simp [faceMatch]⟩
    · rintro ⟨⟨p, q, r⟩, hf, h⟩
      simp only [faceMatch, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      split_ifs at h with h1 h2
      on_goal 2 => omega
      rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact .inl ⟨_, hf, rfl, rfl, rfl⟩
      · exact .inr (.inr ⟨_, hf, rfl, rfl, rfl⟩)
      · exact .inr (.inl ⟨_, hf, rfl, rfl, rfl⟩)
  · simp only [show ¬ ((-1 : ℤ) = 1) by decide, if_false, Prod.mk.injEq, Fin.val_inj]
    constructor
    · rintro (⟨⟨p, q, r⟩, hf, rfl, rfl, rfl⟩ | ⟨⟨p, q, r⟩, hf, rfl, rfl, rfl⟩ | ⟨⟨p, q, r⟩, hf, rfl, rfl, rfl⟩) <;>
      · refine ⟨_, hf, ?_⟩
        obtain ⟨h1, h2, h3⟩ := N.distinct _ hf
        simp only at h1 h2 h3
        simp only [faceMatch, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
        rw [if_neg (by tauto), if_pos (by tauto)]
    · rintro ⟨⟨p, q, r⟩, hf, h⟩
      simp only [faceMatch, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      split_ifs at h with h1 h2
      rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact .inl ⟨_, hf, rfl, rfl, rfl⟩
      · exact .inr (.inr ⟨_, hf, rfl, rfl, rfl⟩)
      · exact .inr (.inl ⟨_, hf, rfl, rfl, rfl⟩)

lemma flist_lt (hε : ε = 1 ∨ ε = -1) : ∀ t ∈ flist N ε, t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n := by
  intro t ht
  obtain ⟨f, -, rfl⟩ := (mem_flist hε).mp ht
  split_ifs <;> exact ⟨Fin.is_lt _, Fin.is_lt _, Fin.is_lt _⟩

lemma flist_good (hε : ε = 1 ∨ ε = -1) : Good n (flist N ε) := by
  refine ⟨flist_lt hε, ?_⟩
  have h1 : ((Chambers.dirEdges N.faces).map fun e => (e.1.val, e.2.val)).Nodup :=
    N.dirEdges_nodup.map fun e e' h => by
      simp only [Prod.mk.injEq, Fin.val_inj] at h
      exact Prod.ext h.1 h.2
  have h2 : ((Chambers.dirEdges N.faces).map fun e => (e.2.val, e.1.val)).Nodup :=
    N.dirEdges_nodup.map fun e e' h => by
      simp only [Prod.mk.injEq, Fin.val_inj] at h
      exact Prod.ext h.2 h.1
  unfold flist
  rcases hε with rfl | rfl
  · rw [if_pos rfl]
    simpa only [TetvolCore.dedges, Chambers.dirEdges, List.flatMap_map, List.map_flatMap, Tri.dirEdges, List.map_cons,
      List.map_nil] using h1
  · rw [if_neg (by decide)]
    simp only [Chambers.dirEdges, List.map_flatMap, Tri.dirEdges, List.map_cons, List.map_nil] at h2
    simp only [TetvolCore.dedges, Marks.rev, List.flatMap_map]
    refine (List.Perm.nodup_iff (List.Perm.flatMap_left _ fun f _ => ?_)).mp h2
    exact (List.Perm.swap _ _ _).trans ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)) |>.trans
      (by rfl)

/-! ## Degrees -/

lemma modify_get (A : Array ℕ) (i v : ℕ) : (A.modify i (· + 1)).getD v 0 = A.getD v 0 + if i = v ∧ v < A.size then 1 else 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases h : i = v
  · subst h
    by_cases hi : i < A.size
    · simp [hi]
    · simp [hi]
  · simp [h]

/-- the number of corners of the list at `v` -/
def cnt (F : List (ℕ × ℕ × ℕ)) (v : ℕ) : ℕ := (F.flatMap fun t => [t.1, t.2.1, t.2.2]).count v

lemma mkTab_dg {n : ℕ} (F : List (ℕ × ℕ × ℕ)) {v : ℕ} (hv : v < n) : (mkTab n F).dg v = cnt F v := by
  have key : ∀ (F : List (ℕ × ℕ × ℕ)) (A : Array ℕ), v < A.size →
      (F.foldl (fun A t => ((A.modify t.1 (· + 1)).modify t.2.1 (· + 1)).modify t.2.2 (· + 1)) A).getD v 0 =
        A.getD v 0 + cnt F v := by
    intro F
    induction F with
    | nil => intro A _; simp [cnt]
    | cons t F ih =>
      intro A hA
      rw [List.foldl_cons, ih _ (by simpa using hA)]
      simp only [modify_get, Array.size_modify, hA, and_true, cnt, List.flatMap_cons, List.count_append, List.count_cons,
        List.count_nil, beq_iff_eq]
      omega
  simp only [Tab.dg, mkTab]
  rw [key F _ (by simpa using hv)]
  simp [Array.getD_eq_getD_getElem?, hv]

lemma cnt_flist (_hε : ε = 1 ∨ ε = -1) (v : Fin n) : cnt (flist N ε) v = (Chambers.linkOf N.faces v).length := by
  have key : ∀ l : List (Tri n), (∀ f ∈ l, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) →
      cnt (l.map fun t => (t.1.val, t.2.1.val, t.2.2.val)) v = (Chambers.linkOf l v).length ∧
      cnt (Marks.rev (l.map fun t => (t.1.val, t.2.1.val, t.2.2.val))) v = (Chambers.linkOf l v).length := by
    intro l
    induction l with
    | nil => intro _; simp [cnt, Marks.rev, Chambers.linkOf]
    | cons f l ih =>
      intro h
      obtain ⟨p, q, r⟩ := f
      obtain ⟨h1, h2, h3⟩ := h (p, q, r) (by simp)
      dsimp only at h1 h2 h3
      obtain ⟨i1, i2⟩ := ih fun f hf => h f (List.mem_cons_of_mem _ hf)
      simp only [cnt, Marks.rev, Chambers.linkOf, List.map_cons, List.flatMap_cons, List.count_append, List.count_cons,
        List.count_nil, beq_iff_eq, List.filterMap_cons, Fin.val_inj] at i1 i2 ⊢
      rw [i1, i2]
      by_cases a1 : p = v
      · subst a1
        rw [show Tri.linkAt p (p, q, r) = some (q, r) by simp [Tri.linkAt]]
        simp [h1.symm, h3, Nat.add_comm]
      · by_cases a2 : q = v
        · subst a2
          rw [show Tri.linkAt q (p, q, r) = some (r, p) by simp [Tri.linkAt, a1]]
          simp [a1, h2.symm, Nat.add_comm]
        · by_cases a3 : r = v
          · subst a3
            rw [show Tri.linkAt r (p, q, r) = some (p, q) by simp [Tri.linkAt, a1, a2]]
            simp [a1, a2, Nat.add_comm]
          · rw [show Tri.linkAt v (p, q, r) = none by simp [Tri.linkAt, a1, a2, a3]]
            simp [a1, a2, a3]
  obtain ⟨k1, k2⟩ := key N.faces N.distinct
  unfold flist
  split_ifs <;> assumption

lemma dg_flist (hε : ε = 1 ∨ ε = -1) (v : Fin n) : (mkTab n (flist N ε)).dg v = (Chambers.linkOf N.faces v).length := by
  rw [mkTab_dg _ v.is_lt, cnt_flist hε]

/-! ## The tube as a graph -/

lemma corners_eq (D : Bool × (ℤ × ℤ)) : Tube.corners D = Marks.tri D := by
  obtain ⟨_ | _, i, j⟩ := D <;> rfl

lemma height_eq (a b : ℕ) (z : ℤ × ℤ) : height (per a b) z = level a b z := rfl

lemma active_iff (D : Bool × (ℤ × ℤ)) : Tube.Active (per a b) T D ↔ Marks.active a b T D = true := by
  simp only [Tube.Active, Marks.active, corners_eq, height_eq, lo3, hi3, Bool.and_eq_true, decide_eq_true_eq]

lemma per_mul (Z : NetTube N (per a b) T ε) (z : ℤ × ℤ) (k : ℤ) : Z.φ (z.1 + k * a, z.2 + k * b) = Z.φ z := by
  have := Z.periodic_mul z k
  simpa [Prod.ext_iff] using this

lemma reduceMod_congr (hab : 0 < a + b) {z z' : ℤ × ℤ} {k : ℤ} (h : z = z' + k • per a b) :
    reduceMod a b z = reduceMod a b z' := by
  have : z = (z'.1 + k * a, z'.2 + k * b) := by rw [h]; ext <;> simp
  rw [this]; exact reduceMod_shift hab z' k

/-- **A tube with a vertex of degree other than 6 at the origin is a graph in the tables.** -/
theorem graph_of_tube (hab : 0 < a + b) (Z : NetTube N (per a b) T ε) (h0 : (Chambers.linkOf N.faces (Z.φ (0, 0))).length ≠ 6) :
    Graph a b T (mkTab n (flist N ε)) (flist N ε) (fun z => (Z.φ z).val) where
  per z k := by rw [per_mul]
  face D hD := by
    rw [inF_flist Z.eps]
    have := Z.faces D ((active_iff D).mpr hD)
    rwa [corners_eq] at this
  inner z z' h1 h2 h3 h4 h := by
    obtain ⟨k, hk⟩ := Z.inner_inj (z := z) (w := z') h1 h2 h3 h4 (Fin.val_injective h)
    exact reduceMod_congr hab hk
  flat z h1 h2 := by rw [dg_flist Z.eps]; exact Z.flat z h1 h2
  origin := by rw [dg_flist Z.eps]; exact h0
  top := by
    obtain ⟨z, hz, hd⟩ := Z.end1
    exact ⟨z, hz, by rw [dg_flist Z.eps]; exact hd⟩

end Tetvol.Handoff
