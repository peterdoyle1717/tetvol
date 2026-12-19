import Tetvol.Handoff.Iso

/-! # The mirror image of a net (spec notes/lean-spec-L8-handoff.md §3, S2)

`mirror N`: the faces of `N` reversed, `(a, b, c) ↦ (a, c, b)`. The identity carries `N` to it with sign `−1`, so a tube of sign
`−1` becomes one of sign `1`. -/

namespace Tetvol.Handoff
open Chambers Chambers.Tube TetvolCore Tetvol.Bridge

variable {n : ℕ} (N : Chambers.Net n)

lemma linkAt_rev3 (v : Fin n) {f : Tri n} (hd : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) :
    Chambers.Tri.linkAt v (rev3 f) = (Chambers.Tri.linkAt v f).map Prod.swap := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨h1, h2, h3⟩ := hd
  simp only at h1 h2 h3
  simp only [rev3, Chambers.Tri.linkAt]
  by_cases ha : a = v
  · simp [ha]
  · by_cases hb : b = v
    · have hc : c ≠ v := fun h => h2 (hb.trans h.symm)
      simp [ha, hb, hc]
    · by_cases hc : c = v <;> simp [ha, hb, hc]

lemma linkOf_rev3 (v : Fin n) : Chambers.linkOf (N.faces.map rev3) v = (Chambers.linkOf N.faces v).map Prod.swap := by
  have key : ∀ l : List (Tri n), (∀ f ∈ l, f ∈ N.faces) →
      Chambers.linkOf (l.map rev3) v = (Chambers.linkOf l v).map Prod.swap := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons f l ih =>
      intro hl
      have ih' := ih fun g hg => hl g (List.mem_cons_of_mem _ hg)
      unfold Chambers.linkOf at ih' ⊢
      rw [List.map_cons, List.filterMap_cons, List.filterMap_cons, linkAt_rev3 v (N.distinct f (hl f (by simp)))]
      cases Chambers.Tri.linkAt v f with
      | none => simpa using ih'
      | some p => simpa using ih'
  exact key _ fun _ h => h

lemma mem_dirEdges_rev3 (l : List (Tri n)) (e : Fin n × Fin n) :
    e ∈ Chambers.dirEdges (l.map rev3) ↔ e.swap ∈ Chambers.dirEdges l := by
  obtain ⟨u, v⟩ := e
  simp only [Chambers.dirEdges, List.mem_flatMap, List.mem_map, Prod.swap]
  constructor
  · rintro ⟨_, ⟨⟨a, b, c⟩, hf, rfl⟩, h⟩
    refine ⟨_, hf, ?_⟩
    simp only [rev3, Chambers.Tri.dirEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h ⊢
    tauto
  · rintro ⟨⟨a, b, c⟩, hf, h⟩
    refine ⟨_, ⟨_, hf, rfl⟩, ?_⟩
    simp only [rev3, Chambers.Tri.dirEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h ⊢
    tauto

lemma dirEdges_rev3_perm (l : List (Tri n)) :
    (Chambers.dirEdges (l.map rev3)).Perm ((Chambers.dirEdges l).map Prod.swap) := by
  simp only [Chambers.dirEdges, List.flatMap_map, List.map_flatMap]
  refine List.Perm.flatMap_left _ fun f _ => ?_
  obtain ⟨a, b, c⟩ := f
  simp only [rev3, Chambers.Tri.dirEdges, List.map_cons, List.map_nil, Prod.swap]
  exact (List.Perm.cons _ (List.Perm.swap _ _ _)).trans ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _)))

/-- the mirror image -/
def mirror : Chambers.Net n where
  faces := N.faces.map rev3
  distinct := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    obtain ⟨h1, h2, h3⟩ := N.distinct g hg
    exact ⟨h3.symm, h2.symm, h1.symm⟩
  dirEdges_nodup := (dirEdges_rev3_perm _).nodup_iff.mpr (N.dirEdges_nodup.map Prod.swap_injective)
  dirEdges_symm e he := by
    rw [mem_dirEdges_rev3] at he ⊢
    exact N.dirEdges_symm _ he
  link v := by
    rw [linkOf_rev3]
    refine ⟨by simpa using (N.link v).1, fun x hx y hy => ?_⟩
    have hs : ∀ x ∈ linkSupport (N.faces.map rev3) v, x ∈ linkSupport N.faces v := by
      intro x hx
      unfold linkSupport at hx
      rw [linkOf_rev3, List.map_map] at hx
      obtain ⟨⟨y, z⟩, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨f, hf, -, -, h3⟩ := N.exists_face_of_mem_linkOf hp
      exact N.mem_linkSupport_iff.mpr (N.dirEdges_symm _ (N.mem_dirEdges_of_mem_face hf h3))
    have h := Relation.ReflTransGen.swap ((N.link v).2 y (hs y hy) x (hs x hx))
    refine Relation.ReflTransGen.mono (fun a b hab => ?_) h
    unfold LinkRel
    rw [linkOf_rev3]
    exact List.mem_map.mpr ⟨(b, a), hab, rfl⟩
  connected := by
    have : edgeGraph (N.faces.map rev3) = edgeGraph N.faces := by
      ext u v
      simp only [edgeGraph, SimpleGraph.fromRel_adj, mem_dirEdges_rev3, Prod.swap]
      tauto
    rw [this]; exact N.connected
  euler := by
    have := N.euler
    rwa [(dirEdges_rev3_perm _).length_eq, List.length_map, List.length_map]

lemma mirror_faces : (mirror N).faces = N.faces.map rev3 := rfl

/-- the identity carries a net to its mirror image, with sign `−1` -/
lemma carry_mirror : Carry N (mirror N) id (-1) where
  inj := Function.injective_id
  surj := Function.surjective_id
  sign := .inr rfl
  fwd f hf := by
    refine ⟨rev3 f, List.mem_map_of_mem hf, ?_⟩
    obtain ⟨a, b, c⟩ := f
    obtain ⟨h1, h2, h3⟩ := N.distinct _ hf
    simp only at h1 h2 h3
    show faceMatch (a, b, c) (a, c, b) = -1
    rw [fm_swap _ h1 h2 h3]
    simp [faceMatch]
  bwd f' hf' := by
    obtain ⟨⟨a, b, c⟩, hf, rfl⟩ := List.mem_map.mp hf'
    refine ⟨_, hf, ?_⟩
    obtain ⟨h1, h2, h3⟩ := N.distinct _ hf
    simp only at h1 h2 h3
    show faceMatch (a, b, c) (a, c, b) = -1
    rw [fm_swap _ h1 h2 h3]
    simp [faceMatch]
  deg v := by
    show (Chambers.linkOf (N.faces.map rev3) v).length = _
    rw [linkOf_rev3, List.length_map]

lemma mirror_sixNet (h : N.SixNet) : (mirror N).SixNet := fun v => by
  have := (carry_mirror N).deg v
  exact this.trans_le (h v)

end Tetvol.Handoff
