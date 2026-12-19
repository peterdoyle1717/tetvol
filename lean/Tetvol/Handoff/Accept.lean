import Tetvol.Handoff.Tables
import Tetvol.Sym
import Chambers.NetFacts

/-! # A relabelled net passes the acceptance tests of `glue` (spec notes/lean-spec-L8-handoff.md §3, S2)

`netOK_of_net`: let `N` be a Chambers net on `Fin n`, `lab` an injective labelling with values below `n`, and `F` a list without
repeats whose members are the faces of `N` relabelled and rotated. Then `F` has `2n − 4` members and `netOK n want F = true`,
`want` the list of degrees by label. (For a tube of sign `−1`, `N` is the mirror image, Mirror.lean.) -/

namespace Tetvol.Handoff
open Chambers Chambers.Tube TetvolCore TetvolCore.Marks

/-! ## Sorting and removing repeats -/

lemma tleq_trans (a b c : ℕ × ℕ × ℕ) : tleq a b = true → tleq b c = true → tleq a c = true := by
  simp only [tleq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega

lemma tleq_total (a b : ℕ × ℕ × ℕ) : (tleq a b || tleq b a) = true := by
  simp only [tleq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega

lemma tleq_antisymm (a b : ℕ × ℕ × ℕ) : tleq a b = true → tleq b a = true → a = b := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only [tleq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Prod.mk.injEq]; omega

lemma pleq_trans (a b c : ℕ × ℕ) : pleq a b = true → pleq b c = true → pleq a c = true := by
  simp only [pleq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega

lemma pleq_total (a b : ℕ × ℕ) : (pleq a b || pleq b a) = true := by
  simp only [pleq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega

lemma pleq_antisymm (a b : ℕ × ℕ) : pleq a b = true → pleq b a = true → a = b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [pleq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Prod.mk.injEq]; omega

lemma dedupAdj_nodup (l : List (ℕ × ℕ × ℕ)) (h : l.Pairwise fun a b => tleq a b = true) : (dedupAdj l).Nodup := by
  induction l with
  | nil => simp [dedupAdj]
  | cons a l ih =>
    cases l with
    | nil => simp [dedupAdj]
    | cons b l =>
      obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
      unfold dedupAdj
      split_ifs with hab
      · exact ih h2
      · refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih h2⟩
        rw [mem_dedupAdj] at hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact hab (by simp)
        · have h3 := (List.pairwise_cons.mp h2).1 a hmem
          exact hab (by rw [tleq_antisymm a b (h1 b (by simp)) h3]; simp)

/-- the sorted list without repeats of `glue` has no repeats -/
lemma sorted_nodup (l : List (ℕ × ℕ × ℕ)) : (dedupAdj (l.mergeSort tleq)).Nodup :=
  dedupAdj_nodup _ (List.pairwise_mergeSort tleq_trans tleq_total l)

lemma nodupAdj_of_nodup {α : Type} [BEq α] [LawfulBEq α] : ∀ l : List α, l.Nodup → nodupAdj l = true
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: l, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp h
    simp only [nodupAdj, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
    exact ⟨fun e => h1 (by simp [e]), nodupAdj_of_nodup _ h2⟩

lemma sort_eq_of_perm {l l' : List (ℕ × ℕ)} (h : l.Perm l') : l.mergeSort pleq = l'.mergeSort pleq :=
  List.Perm.eq_of_pairwise (fun a b _ _ => pleq_antisymm a b) (List.pairwise_mergeSort pleq_trans pleq_total l)
    (List.pairwise_mergeSort pleq_trans pleq_total l')
    ((List.mergeSort_perm l _).trans (h.trans (List.mergeSort_perm l' _).symm))

/-! ## The walk round a link -/

lemma go_of_orbit {P : List (ℕ × ℕ)} {v0 : ℕ} {f : ℕ → ℕ} {n : ℕ}
    (hnext : ∀ k, (P.find? (·.1 == f^[k] v0)).map (·.2) = some (f^[k + 1] v0)) (hret : f^[n] v0 = v0)
    (hinj : ∀ i < n, ∀ j < n, f^[i] v0 = f^[j] v0 → i = j) :
    ∀ fuel k, k < n → n < k + fuel →
      linkOneCycle.go v0 n (fun v => (P.find? (·.1 == v)).map (·.2)) (f^[k] v0) k fuel = true := by
  intro fuel
  induction fuel with
  | zero => intro k h1 h2; omega
  | succ fuel ih =>
    intro k h1 h2
    unfold linkOneCycle.go
    simp only [hnext k]
    by_cases hk : k + 1 = n
    · rw [hk, hret]; simp
    · have hne : f^[k + 1] v0 ≠ v0 := fun h => by
        have := hinj (k + 1) (by omega) 0 (by omega) (by simpa using h)
        omega
      rw [if_neg (by simpa using hne), if_neg (by omega)]
      exact ih (k + 1) (by omega) (by omega)

/-- **A relation that reaches everything is one cycle for the test.** -/
lemma linkOneCycle_of {P : List (ℕ × ℕ)} (hne : P ≠ []) (hnd : (P.map (·.1)).Nodup) (hmem : ∀ e ∈ P, e.2 ∈ P.map (·.1))
    (hreach : ∀ x ∈ P.map (·.1), ∀ y ∈ P.map (·.1), Relation.ReflTransGen (fun x y => (x, y) ∈ P) x y) : linkOneCycle P = true := by
  set S := P.map (·.1) with hS
  let f : ℕ → ℕ := fun v => ((P.find? (·.1 == v)).map (·.2)).getD v
  have hfind : ∀ v ∈ S, (P.find? (·.1 == v)).map (·.2) = some (f v) ∧ (v, f v) ∈ P := by
    intro v hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    cases h : P.find? (·.1 == e.1) with
    | none => exact absurd (List.find?_eq_none.mp h e he) (by simp)
    | some e' =>
      have h1 := List.find?_some h
      have h2 := List.mem_of_find?_eq_some h
      rw [beq_iff_eq] at h1
      have h3 : f e.1 = e'.2 := by simp only [f, h, Option.map_some, Option.getD_some]
      exact ⟨by rw [h3]; rfl, by rw [h3, ← h1]; exact h2⟩
  have huniq : ∀ v w, (v, w) ∈ P → f v = w := by
    intro v w hvw
    have h1 := (hfind v (List.mem_map.mpr ⟨_, hvw, rfl⟩)).2
    have := List.inj_on_of_nodup_map hnd h1 hvw rfl
    exact (Prod.mk.inj this).2
  have hmaps : ∀ a ∈ S, f a ∈ S := fun a ha => hmem _ (hfind a ha).2
  have hiter : ∀ a ∈ S, ∀ b ∈ S, ∃ k, f^[k] a = b := by
    intro a ha b hb
    have h := hreach a ha b hb
    clear hb
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hbc ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, by rw [Function.iterate_succ_apply', hk, huniq _ _ hbc]⟩
  unfold linkOneCycle
  cases hmin : (P.map (·.1)).min? with
  | none => exact absurd (List.map_eq_nil_iff.mp (List.min?_eq_none_iff.mp hmin)) hne
  | some v0 =>
    have hv0 : v0 ∈ S := List.min?_mem hmin
    obtain ⟨h1, h2, -⟩ := Chambers.orbit_spec hnd hv0 hmaps hiter
    have hlen : S.length = P.length := by rw [hS, List.length_map]
    rw [hlen] at h1 h2
    have hin : ∀ k, f^[k] v0 ∈ S := by
      intro k
      induction k with
      | zero => exact hv0
      | succ k ih => rw [Function.iterate_succ_apply']; exact hmaps _ ih
    exact go_of_orbit (f := f) (fun k => by rw [Function.iterate_succ_apply']; exact (hfind _ (hin k)).1) h1
      (fun i hi j hj h => h2 hi hj h) (P.length + 1) 0 (List.length_pos_of_ne_nil hne) (by omega)

/-! ## The relabelled faces -/

variable {n : ℕ} (N : Chambers.Net n) (lab : Fin n → ℕ)

/-- the faces of `N` relabelled and rotated least-first -/
def relab : List (ℕ × ℕ × ℕ) := N.faces.map fun f => TetvolCore.rot (lab f.1, lab f.2.1, lab f.2.2)

lemma rot_cases (a b c : ℕ) : TetvolCore.rot (a, b, c) = (a, b, c) ∨ TetvolCore.rot (a, b, c) = (b, c, a) ∨
    TetvolCore.rot (a, b, c) = (c, a, b) := by
  simp only [TetvolCore.rot]; split_ifs <;> simp

lemma perm3 {α : Type*} (x y z : α) : [y, z, x].Perm [x, y, z] :=
  (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)

lemma dedges_relab : (TetvolCore.dedges (relab N lab)).Perm ((Chambers.dirEdges N.faces).map fun e => (lab e.1, lab e.2)) := by
  simp only [TetvolCore.dedges, relab, Chambers.dirEdges, List.flatMap_map, List.map_flatMap]
  refine List.Perm.flatMap_left _ fun f _ => ?_
  obtain ⟨a, b, c⟩ := f
  simp only [Chambers.Tri.dirEdges, List.map_cons, List.map_nil]
  rcases rot_cases (lab a) (lab b) (lab c) with h | h | h <;> rw [h]
  · exact perm3 _ _ _
  · exact (perm3 _ _ _).trans (perm3 _ _ _)

lemma corners_relab : (TetvolCore.corners (relab N lab)).Perm (N.faces.flatMap fun f =>
    [(lab f.1, lab f.2.1, lab f.2.2), (lab f.2.1, lab f.2.2, lab f.1), (lab f.2.2, lab f.1, lab f.2.1)]) := by
  simp only [TetvolCore.corners, relab, List.flatMap_map]
  refine List.Perm.flatMap_left _ fun f _ => ?_
  obtain ⟨a, b, c⟩ := f
  rcases rot_cases (lab a) (lab b) (lab c) with h | h | h <;> simp only [h]
  · exact List.Perm.refl _
  · exact perm3 _ _ _
  · exact (perm3 _ _ _).trans (perm3 _ _ _)

variable {N lab}

/-- the pairs at `lab v` are the link of `v` relabelled -/
lemma link_relab (hlab : Function.Injective lab) (v : Fin n) :
    (((TetvolCore.corners (relab N lab)).filter (·.1 == lab v)).map (·.2)).Perm
      ((Chambers.linkOf N.faces v).map fun e => (lab e.1, lab e.2)) := by
  refine (((corners_relab N lab).filter _).map _).trans ?_
  have key : ∀ l : List (Tri n), (∀ f ∈ l, f ∈ N.faces) →
      ((l.flatMap fun f => [(lab f.1, lab f.2.1, lab f.2.2), (lab f.2.1, lab f.2.2, lab f.1),
        (lab f.2.2, lab f.1, lab f.2.1)]).filter (·.1 == lab v)).map (·.2) =
      (Chambers.linkOf l v).map fun e => (lab e.1, lab e.2) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons f l ih =>
      intro hl
      have ih' := ih fun g hg => hl g (List.mem_cons_of_mem _ hg)
      obtain ⟨h1, h2, h3⟩ := N.distinct f (hl f (by simp))
      obtain ⟨a, b, c⟩ := f
      simp only at h1 h2 h3
      unfold Chambers.linkOf at ih' ⊢
      rw [List.flatMap_cons, List.filter_append, List.map_append, ih', List.filterMap_cons]
      simp only [Chambers.Tri.linkAt, List.filter_cons, List.filter_nil, beq_iff_eq, hlab.eq_iff]
      by_cases ha : a = v
      · have hb : b ≠ v := fun h => h1 (ha.trans h.symm)
        have hc : c ≠ v := fun h => h3 (h.trans ha.symm)
        simp [ha, hb, hc]
      · by_cases hb : b = v
        · have hc : c ≠ v := fun h => h2 (hb.trans h.symm)
          simp [ha, hb, hc]
        · by_cases hc : c = v <;> simp [ha, hb, hc]
  rw [key _ fun _ h => h]

lemma relab_nodup (hlab : Function.Injective lab) : (relab N lab).Nodup := by
  have h1 : (TetvolCore.dedges (relab N lab)).Nodup := (dedges_relab N lab).nodup_iff.mpr
    (N.dirEdges_nodup.map fun e e' h => Prod.ext (hlab (Prod.mk.inj h).1) (hlab (Prod.mk.inj h).2))
  unfold TetvolCore.dedges at h1
  rw [List.nodup_flatMap] at h1
  refine List.Pairwise.imp_of_mem ?_ h1.2
  rintro ⟨a, b, c⟩ _ - - hd rfl
  exact hd (a := (a, b)) (by simp) (by simp)

/-- **The acceptance tests hold.** -/
theorem netOK_of_net (hlab : Function.Injective lab) (hlt : ∀ v, lab v < n) {want : List ℕ} (hlen : want.length = n)
    (hwant : ∀ v, want[lab v]? = some (Chambers.linkOf N.faces v).length) {F : List (ℕ × ℕ × ℕ)} (hF : F.Nodup)
    (hmem : ∀ t, t ∈ F ↔ t ∈ relab N lab) : F.length = 2 * n - 4 ∧ netOK n want F = true := by
  have hP : F.Perm (relab N lab) := (List.perm_ext_iff_of_nodup hF (relab_nodup hlab)).mpr hmem
  have hsurj : ∀ u < n, ∃ v, lab v = u := by
    intro u hu
    let g : Fin n → Fin n := fun v => ⟨lab v, hlt v⟩
    have hg : Function.Injective g := fun v w h => hlab (Fin.mk.inj_iff.mp h)
    obtain ⟨v, hv⟩ := (Finite.injective_iff_surjective.mp hg) ⟨u, hu⟩
    exact ⟨v, congrArg Fin.val hv⟩
  have hD : (TetvolCore.dedges F).Perm ((Chambers.dirEdges N.faces).map fun e => (lab e.1, lab e.2)) :=
    (List.Perm.flatMap_right _ hP).trans (dedges_relab N lab)
  have hDn : (TetvolCore.dedges F).Nodup := hD.nodup_iff.mpr
    (N.dirEdges_nodup.map fun e e' h => Prod.ext (hlab (Prod.mk.inj h).1) (hlab (Prod.mk.inj h).2))
  have hC : (TetvolCore.corners F).Perm (TetvolCore.corners (relab N lab)) := List.Perm.flatMap_right _ hP
  have hL : ∀ v, (((TetvolCore.corners F).filter (·.1 == lab v)).map (·.2)).Perm
      ((Chambers.linkOf N.faces v).map fun e => (lab e.1, lab e.2)) := fun v => ((hC.filter _).map _).trans (link_relab hlab v)
  refine ⟨?_, ?_⟩
  · have := N.faces_add_four
    rw [hP.length_eq, relab, List.length_map]; omega
  simp only [netOK, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [List.all_eq_true]
    intro t ht
    obtain ⟨⟨a, b, c⟩, -, rfl⟩ := List.mem_map.mp ((hmem t).mp ht)
    rcases rot_cases (lab a) (lab b) (lab c) with h | h | h <;> simp [h, hlt]
  · rw [List.all_eq_true]
    intro e he
    rw [(List.mergeSort_perm _ _).mem_iff, hD.mem_iff] at he
    obtain ⟨⟨u, v⟩, he', rfl⟩ := List.mem_map.mp he
    have hne : u ≠ v := by
      obtain ⟨f, hf, h⟩ := List.mem_flatMap.mp he'
      obtain ⟨h1, h2, h3⟩ := N.distinct f hf
      simp only [Chambers.Tri.dirEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    simpa [hlab.eq_iff] using hne
  · exact nodupAdj_of_nodup _ ((List.mergeSort_perm _ _).nodup_iff.mpr hDn)
  · rw [beq_iff_eq]
    refine sort_eq_of_perm ((List.perm_ext_iff_of_nodup (hDn.map Prod.swap_injective) hDn).mpr ?_)
    have hsym : ∀ e : ℕ × ℕ, e ∈ TetvolCore.dedges F → e.swap ∈ TetvolCore.dedges F := by
      intro e he
      rw [hD.mem_iff] at he ⊢
      obtain ⟨e, he', rfl⟩ := List.mem_map.mp he
      exact List.mem_map.mpr ⟨_, N.dirEdges_symm e he', rfl⟩
    intro e
    constructor
    · intro he
      obtain ⟨e, he', rfl⟩ := List.mem_map.mp he
      exact hsym e he'
    · intro he
      exact List.mem_map.mpr ⟨e.swap, hsym e he, rfl⟩
  · rw [beq_iff_eq]
    refine List.ext_getElem? fun u => ?_
    by_cases hu : u < n
    · obtain ⟨v, rfl⟩ := hsurj u hu
      rw [hwant v, List.getElem?_map, List.getElem?_range hu, Option.map_some]
      have := (hL v).length_eq
      rw [List.length_map, List.length_map] at this
      rw [this]
    · rw [List.getElem?_eq_none (by simpa using hu), List.getElem?_eq_none (by omega)]
  · rw [List.all_eq_true]
    intro u hu
    obtain ⟨v, rfl⟩ := hsurj u (List.mem_range.mp hu)
    have hfst : ((((TetvolCore.corners F).filter (·.1 == lab v)).map (·.2)).map (·.1)).Perm ((linkSupport N.faces v).map lab) := by
      have := (hL v).map (·.1)
      simpa only [linkSupport, List.map_map, Function.comp_def] using this
    refine linkOneCycle_of ?_ ?_ ?_ ?_
    · intro h
      have h1 := (hL v).length_eq
      have h2 := (N.link v).1
      rw [h, List.length_map] at h1
      simp only [List.length_nil] at h1
      omega
    · exact hfst.nodup_iff.mpr ((N.linkSupport_nodup v).map hlab)
    · intro e he
      rw [(hL v).mem_iff] at he
      obtain ⟨⟨y, z⟩, he', rfl⟩ := List.mem_map.mp he
      rw [hfst.mem_iff]
      obtain ⟨f, hf, -, -, h3⟩ := N.exists_face_of_mem_linkOf he'
      exact List.mem_map_of_mem (N.mem_linkSupport_iff.mpr (N.dirEdges_symm _ (N.mem_dirEdges_of_mem_face hf h3)))
    · intro x hx y hy
      rw [hfst.mem_iff] at hx hy
      obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hx
      obtain ⟨y, hy', rfl⟩ := List.mem_map.mp hy
      refine Relation.ReflTransGen.lift lab (fun a b hab => ?_) ((N.link v).2 x hx' y hy')
      rw [(hL v).mem_iff]
      exact List.mem_map.mpr ⟨(a, b), hab, rfl⟩

end Tetvol.Handoff
