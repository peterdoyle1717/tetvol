import Chambers.NetFacts
import Tetvol.Check

/-!
# Chambers' nets as tetvol nets (spec L6 §2)

`toT N` keeps the oriented faces of a Chambers net, as a finset; nothing tests or flips an orientation.
`isNet_toT`: on a 6-net (`Chambers.Net.SixNet`) it is a tetvol 6-net (`Tetvol.IsNet`), with vertex set all of
`Fin n` (`verts_toT`) and degree the length of the Chambers link (`deg_toT`).
-/

namespace Tetvol.Bridge
open Taut

variable {n : ℕ}

/-- Chambers' net as a tetvol net: the same oriented faces. -/
def toT (N : Chambers.Net n) : Tetvol.Net (Fin n) := ⟨N.faces.toFinset⟩

variable (N : Chambers.Net n)

theorem tri_eq_verts (f : Fin n × Fin n × Fin n) : tri f = Chambers.Tri.verts f := rfl

/-- No face is listed twice. -/
theorem faces_nodup : N.faces.Nodup := by
  have h := (List.nodup_flatMap.mp N.dirEdges_nodup).2
  refine h.imp_of_mem ?_
  intro a b ha _ hab heq
  subst heq
  have hd := N.distinct a ha
  obtain ⟨a1, a2, a3⟩ := a
  exact (List.disjoint_left.mp hab) (by simp [Chambers.Tri.dirEdges] : (a1, a2) ∈ Chambers.Tri.dirEdges (a1, a2, a3))
    (by simp [Chambers.Tri.dirEdges])

theorem mem_toT {f : Fin n × Fin n × Fin n} : f ∈ (toT N).faces ↔ f ∈ N.faces := by
  simp [toT]

/-- Two faces on one vertex set are equal. -/
theorem inj_toT : Set.InjOn tri ((toT N).faces : Set (Fin n × Fin n × Fin n)) := by
  intro f hf g hg h
  exact N.face_eq_of_verts ((mem_toT N).mp hf) ((mem_toT N).mp hg) h

/-- In a face with three distinct vertices, two distinct vertices are joined by a directed edge one way or the
other. -/
theorem dart_of_mem {f : Fin n × Fin n × Fin n} (hd : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) {u w : Fin n}
    (hu : u ∈ tri f) (hw : w ∈ tri f) (huw : u ≠ w) :
    (u, w) ∈ Chambers.Tri.dirEdges f ∨ (w, u) ∈ Chambers.Tri.dirEdges f := by
  obtain ⟨a, b, c⟩ := f
  simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hu hw
  simp only [Chambers.Tri.dirEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
  rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> simp_all

theorem isDir_iff (f : Fin n × Fin n × Fin n) (u v : Fin n) : IsDir f u v ↔ (u, v) ∈ Chambers.Tri.dirEdges f := by
  obtain ⟨a, b, c⟩ := f
  simp only [IsDir, Chambers.Tri.dirEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all

/-- Each directed edge of the net lies in exactly one face; others in none. -/
theorem dcount_toT (u v : Fin n) :
    dcount (toT N).faces u v = if (u, v) ∈ Chambers.dirEdges N.faces then 1 else 0 := by
  unfold dcount
  split_ifs with h
  · rw [Finset.card_eq_one]
    refine ⟨N.faceOf u v, ?_⟩
    ext g
    simp only [Finset.mem_filter, Finset.mem_singleton, mem_toT, isDir_iff]
    constructor
    · rintro ⟨hg, hgd⟩
      exact (N.faceOf_eq_of_mem hg hgd).symm
    · rintro rfl
      exact N.faceOf_spec h
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro g hg hgd
    exact h (N.mem_dirEdges_of_mem_face ((mem_toT N).mp hg) ((isDir_iff g u v).mp hgd))

theorem closed_toT (u v : Fin n) : dcount (toT N).faces u v = dcount (toT N).faces v u := by
  rw [dcount_toT, dcount_toT]
  by_cases h : (u, v) ∈ Chambers.dirEdges N.faces
  · rw [if_pos h, if_pos (N.dirEdges_symm _ h)]
  · have h' : (v, u) ∉ Chambers.dirEdges N.faces := fun h' => h (N.dirEdges_symm _ h')
    rw [if_neg h, if_neg h']

/-- The facets of `toT N` are the vertex sets of the faces, one per face. -/
theorem σ_toT : (toT N).σ = N.faces.toFinset.image tri := rfl

theorem injOn_tri : Set.InjOn tri (N.faces.toFinset : Set (Fin n × Fin n × Fin n)) := inj_toT N

theorem card_σ_toT : (toT N).σ.card = N.faces.length := by
  rw [σ_toT, Finset.card_image_of_injOn (injOn_tri N), List.toFinset_card_of_nodup (faces_nodup N)]

theorem mem_σ_toT {s : Finset (Fin n)} : s ∈ (toT N).σ ↔ ∃ f ∈ N.faces, tri f = s := by
  simp [σ_toT]

/-- The number of faces at `v` is the length of its link. -/
theorem deg_toT (v : Fin n) : (toT N).deg v = (Chambers.linkOf N.faces v).length := by
  unfold Net.deg
  rw [σ_toT, Finset.filter_image, Finset.card_image_of_injOn
    ((injOn_tri N).mono (fun f hf => (Finset.mem_filter.mp hf).1))]
  rw [Chambers.linkOf, List.length_filterMap_eq_countP, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((faces_nodup N).filter _)]
  · congr 1
    ext f
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, Option.isSome_iff_exists]
    constructor
    · rintro ⟨hf, hv⟩
      obtain ⟨y, z, h⟩ := Chambers.Tri.linkAt_isSome (show v ∈ Chambers.Tri.verts f from hv)
      exact ⟨hf, ⟨(y, z), h⟩⟩
    · rintro ⟨hf, ⟨⟨y, z⟩, h⟩⟩
      exact ⟨hf, (Chambers.Tri.mem_verts_of_mem_dirEdges (Chambers.Tri.linkAt_spec h).1).1⟩

/-- Every vertex lies on a face. -/
theorem exists_face (v : Fin n) : ∃ f ∈ N.faces, v ∈ tri f := by
  have h3 := (N.link v).1
  obtain ⟨⟨y, z⟩, hp⟩ : ∃ p, p ∈ Chambers.linkOf N.faces v := List.exists_mem_of_length_pos (by omega)
  obtain ⟨f, hf, h1, -, -⟩ := N.exists_face_of_mem_linkOf hp
  exact ⟨f, hf, (Chambers.Tri.mem_verts_of_mem_dirEdges h1).1⟩

theorem verts_toT : (toT N).verts = Finset.univ := by
  ext v
  simp only [Finset.mem_univ, iff_true, Net.verts, mem_vertsOf, mem_σ_toT]
  obtain ⟨f, hf, hv⟩ := exists_face N v
  exact ⟨tri f, ⟨f, hf, rfl⟩, hv⟩

theorem card_verts_toT : (toT N).verts.card = n := by
  rw [verts_toT, Finset.card_univ, Fintype.card_fin]

/-! ## The sphere -/

/-- An edge of `toT N` is the vertex pair of a directed edge of the net. -/
theorem edge_of_mem_edgesOf {e : Finset (Fin n)} (he : e ∈ edgesOf (toT N).σ) :
    ∃ u w, u ≠ w ∧ (u, w) ∈ Chambers.dirEdges N.faces ∧ e = {u, w} := by
  obtain ⟨s, hs, hes, hc⟩ := mem_edgesOf.mp he
  obtain ⟨f, hf, rfl⟩ := (mem_σ_toT N).mp hs
  obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hc
  have hu : u ∈ tri f := hes (by simp)
  have hw : w ∈ tri f := hes (by simp)
  rcases dart_of_mem (N.distinct f hf) hu hw huw with h | h
  · exact ⟨u, w, huw, N.mem_dirEdges_of_mem_face hf h, rfl⟩
  · exact ⟨w, u, huw.symm, N.mem_dirEdges_of_mem_face hf h, Finset.pair_comm u w⟩

theorem mem_edgesOf_of_dart {u w : Fin n} (h : (u, w) ∈ Chambers.dirEdges N.faces) :
    ({u, w} : Finset (Fin n)) ∈ edgesOf (toT N).σ := by
  obtain ⟨hf, hfd⟩ := N.faceOf_spec h
  have huw : u ≠ w := Chambers.Tri.ne_of_mem_dirEdges (N.distinct _ hf) hfd
  obtain ⟨hu, hw⟩ := Chambers.Tri.mem_verts_of_mem_dirEdges hfd
  refine mem_edgesOf.mpr ⟨tri (N.faceOf u w), (mem_σ_toT N).mpr ⟨_, hf, rfl⟩, ?_, Finset.card_pair huw⟩
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact hu
  · exact hw

/-- Every edge lies in exactly two facets: the faces of its two directed edges. -/
theorem edgeDeg_toT {e : Finset (Fin n)} (he : e ∈ edgesOf (toT N).σ) : edgeDeg (toT N).σ e = 2 := by
  obtain ⟨u, w, huw, hd, rfl⟩ := edge_of_mem_edgesOf N he
  have hd' := N.dirEdges_symm _ hd
  obtain ⟨hf1, hf1d⟩ := N.faceOf_spec hd
  obtain ⟨hf2, hf2d⟩ := N.faceOf_spec hd'
  have hne : tri (N.faceOf u w) ≠ tri (N.faceOf w u) := fun h =>
    N.faceOf_ne_swap hd (N.face_eq_of_verts hf1 hf2 h)
  unfold edgeDeg
  rw [Finset.card_eq_two]
  refine ⟨tri (N.faceOf u w), tri (N.faceOf w u), hne, ?_⟩
  ext s
  simp only [Finset.mem_filter, mem_σ_toT, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨f, hf, rfl⟩, hsub⟩
    have hu : u ∈ tri f := hsub (by simp)
    have hw : w ∈ tri f := hsub (by simp)
    rcases dart_of_mem (N.distinct f hf) hu hw huw with h | h
    · exact Or.inl (by rw [N.faceOf_eq_of_mem hf h])
    · exact Or.inr (by rw [N.faceOf_eq_of_mem hf h])
  · rintro (rfl | rfl)
    · refine ⟨⟨_, hf1, rfl⟩, ?_⟩
      obtain ⟨hu, hw⟩ := Chambers.Tri.mem_verts_of_mem_dirEdges hf1d
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hu
      · exact hw
    · refine ⟨⟨_, hf2, rfl⟩, ?_⟩
      obtain ⟨hw, hu⟩ := Chambers.Tri.mem_verts_of_mem_dirEdges hf2d
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hu
      · exact hw

/-- The link vertices of `v` in `toT N` are Chambers' link support. -/
theorem mem_linkVerts_toT {v x : Fin n} : x ∈ linkVerts (toT N).σ v ↔ x ∈ Chambers.linkSupport N.faces v := by
  rw [N.mem_linkSupport_iff]
  simp only [linkVerts, Finset.mem_erase, mem_vertsOf, Finset.mem_filter, mem_σ_toT]
  constructor
  · rintro ⟨hxv, s, ⟨⟨f, hf, rfl⟩, hv⟩, hx⟩
    rcases dart_of_mem (N.distinct f hf) hv hx (Ne.symm hxv) with h | h
    · exact N.mem_dirEdges_of_mem_face hf h
    · exact N.dirEdges_symm _ (N.mem_dirEdges_of_mem_face hf h)
  · intro h
    obtain ⟨hf, hfd⟩ := N.faceOf_spec h
    obtain ⟨hv, hx⟩ := Chambers.Tri.mem_verts_of_mem_dirEdges hfd
    exact ⟨(Chambers.Tri.ne_of_mem_dirEdges (N.distinct _ hf) hfd).symm, _, ⟨⟨_, hf, rfl⟩, hv⟩, hx⟩

theorem linkConn_toT (v : Fin n) : ConnOn (linkGraph (toT N).σ v) (linkVerts (toT N).σ v) := by
  intro a ha b hb
  have hr := (N.link v).2 a ((mem_linkVerts_toT N).mp ha) b ((mem_linkVerts_toT N).mp hb)
  clear ha hb
  induction hr with
  | refl => exact SimpleGraph.Reachable.refl _
  | tail _ hyz ih =>
    rename_i y z
    refine ih.trans (SimpleGraph.Adj.reachable ?_)
    obtain ⟨f, hf, h1, h2, h3⟩ := N.exists_face_of_mem_linkOf hyz
    refine ⟨Chambers.Tri.ne_of_mem_dirEdges (N.distinct f hf) h2, (mem_σ_toT N).mpr ⟨f, hf, ?_⟩⟩
    obtain ⟨a, b, c⟩ := f
    have hd := N.distinct _ hf
    simp only [Chambers.Tri.dirEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h1 h2 h3
    simp only [tri]
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp_all <;> grind

theorem conn_toT : ConnOn (skel (toT N).σ) (vertsOf (toT N).σ) := by
  intro a _ b _
  refine (N.connected.preconnected a b).mono ?_
  intro u w h
  refine ⟨h.1, ?_⟩
  rcases h.2 with h | h
  · exact mem_edgesOf_of_dart N h
  · rw [Finset.pair_comm]; exact mem_edgesOf_of_dart N h

theorem pure_toT : ∀ s ∈ (toT N).σ, s.card = 3 := by
  intro s hs
  obtain ⟨f, hf, rfl⟩ := (mem_σ_toT N).mp hs
  obtain ⟨a, b, c⟩ := f
  obtain ⟨hab, hbc, hca⟩ := N.distinct _ hf
  simp only [tri]
  rw [Finset.card_eq_three]
  exact ⟨a, b, c, hab, hca.symm, hbc, rfl⟩

/-- Double counting on a closed pseudomanifold: `3F = 2E` (Taut's `three_mul_card_faces`, from purity and
closedness only). -/
theorem three_mul_card_faces_toT : 3 * (toT N).σ.card = 2 * (edgesOf (toT N).σ).card := by
  classical
  set σ := (toT N).σ
  have key : ∑ f ∈ σ, ((edgesOf σ).filter (fun e => e ⊆ f)).card
      = ∑ e ∈ edgesOf σ, (σ.filter (fun f => e ⊆ f)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hcongr : ∀ f ∈ σ, ((edgesOf σ).filter (fun e => e ⊆ f)).card = 3 := by
    intro f hf
    have : (edgesOf σ).filter (fun e => e ⊆ f) = f.powersetCard 2 := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun ⟨he, hef⟩ => ⟨hef, card_of_mem_edgesOf he⟩,
        fun ⟨hef, hc⟩ => ⟨mem_edgesOf.mpr ⟨f, hf, hef, hc⟩, hef⟩⟩
    rw [this, Finset.card_powersetCard, pure_toT N f hf]
    rfl
  have hcl : ∀ e ∈ edgesOf σ, (σ.filter (fun f => e ⊆ f)).card = 2 := fun e he => edgeDeg_toT N he
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, Finset.sum_congr rfl hcl, Finset.sum_const,
    smul_eq_mul] at key
  linarith

theorem vertsOf_toT : vertsOf (toT N).σ = Finset.univ := verts_toT N

theorem sphere_toT : IsSphere2 (toT N).σ where
  pure := pure_toT N
  closed := fun e he => edgeDeg_toT N he
  linkConn := fun v _ => linkConn_toT N v
  conn := conn_toT N
  euler := by
    have h1 := three_mul_card_faces_toT N
    have h2 := card_σ_toT N
    have h3 := N.faces_add_four
    rw [vertsOf_toT, Finset.card_univ, Fintype.card_fin]
    omega

/-- **A Chambers 6-net is a tetvol 6-net**, with the same oriented faces. -/
theorem isNet_toT (h6 : N.SixNet) : IsNet (toT N) := by
  rw [isNet_iff_isNetB]
  exact
    { distinct := fun f hf => by
        obtain ⟨h1, h2, h3⟩ := N.distinct f ((mem_toT N).mp hf)
        exact ⟨h1, h2, h3.symm⟩
      inj := fun f hf g hg h => inj_toT N hf hg h
      sphere := sphere_toT N
      closed := fun u v _ => closed_toT N u v
      maxdeg := fun v => by rw [deg_toT]; exact h6 v }

end Tetvol.Bridge
