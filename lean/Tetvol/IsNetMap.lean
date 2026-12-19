import Tetvol.Check

/-! # 6-nets pull back along injective relabellings

If `f : V → W` is injective and the faces of `M` are the images of those of `N` under `f` on each coordinate, then
`IsNet M → IsNet N`. Used to take `IsNet` of a glued net over ℕ to its copy over `Fin V` (spec
notes/lean-spec-L3-M5-direct.md), instead of deciding it. -/

namespace Tetvol
open Taut

variable {V W : Type*} [LinearOrder V] [LinearOrder W]

/-- a relabelling on each coordinate of a triangle -/
def map3 (f : V → W) (x : V × V × V) : W × W × W := (f x.1, f x.2.1, f x.2.2)

lemma map3_injective {f : V → W} (hf : Function.Injective f) : Function.Injective (map3 f) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [map3, Prod.mk.injEq] at h
  rw [hf h.1, hf h.2.1, hf h.2.2]

lemma tri_map3 (f : V → W) (x : V × V × V) : tri (map3 f x) = (tri x).image f := by
  simp [tri, map3, Finset.image_insert, Finset.image_singleton]

section Pull
variable {f : V → W} (hf : Function.Injective f)
include hf

lemma image_image_injective : Function.Injective (Finset.image f) := Finset.image_injective hf

lemma vertsOf_image (σ : Finset (Finset V)) : vertsOf (σ.image (Finset.image f)) = (vertsOf σ).image f := by
  ext y; simp only [mem_vertsOf, Finset.mem_image]; constructor
  · rintro ⟨g, ⟨t, ht, rfl⟩, hy⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨x, ⟨t, ht, hx⟩, rfl⟩
  · rintro ⟨x, ⟨t, ht, hx⟩, rfl⟩
    exact ⟨t.image f, ⟨t, ht, rfl⟩, Finset.mem_image_of_mem f hx⟩

lemma edgeDeg_image (σ : Finset (Finset V)) (e : Finset V) :
    edgeDeg (σ.image (Finset.image f)) (e.image f) = edgeDeg σ e := by
  unfold edgeDeg
  rw [Finset.filter_image, Finset.card_image_of_injective _ (image_image_injective hf)]
  congr 1
  apply Finset.filter_congr
  intro t _
  exact Finset.image_subset_image_iff hf

lemma mem_edgesOf_image {σ : Finset (Finset V)} {e : Finset V} (he : e ∈ edgesOf σ) :
    e.image f ∈ edgesOf (σ.image (Finset.image f)) := by
  obtain ⟨t, ht, hs, hc⟩ := mem_edgesOf.1 he
  exact mem_edgesOf.2 ⟨t.image f, Finset.mem_image_of_mem _ ht, Finset.image_subset_image hs,
    by rw [Finset.card_image_of_injective _ hf, hc]⟩

lemma edgesOf_image (σ : Finset (Finset V)) :
    edgesOf (σ.image (Finset.image f)) = (edgesOf σ).image (Finset.image f) := by
  ext e; constructor
  · intro he
    obtain ⟨t', ht', hs, hc⟩ := mem_edgesOf.1 he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 ht'
    -- e ⊆ t.image f, so e is the image of its preimage in t
    have : ∃ e0 ⊆ t, e0.image f = e := by
      classical
      refine ⟨t.filter (fun x => f x ∈ e), Finset.filter_subset _ _, ?_⟩
      ext y; simp only [Finset.mem_image, Finset.mem_filter]; constructor
      · rintro ⟨x, ⟨-, hx⟩, rfl⟩; exact hx
      · intro hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hs hy); exact ⟨x, ⟨hx, hy⟩, rfl⟩
    obtain ⟨e0, he0, rfl⟩ := this
    refine Finset.mem_image.2 ⟨e0, mem_edgesOf.2 ⟨t, ht, he0, ?_⟩, rfl⟩
    rwa [Finset.card_image_of_injective _ hf] at hc
  · intro he
    obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 he
    exact mem_edgesOf_image hf he0

/-- reachability pulls back along an injective map when every edge of the target graph at an image point leads to
an image point, and the two graphs' edges between image points correspond -/
lemma reachable_pull {G : SimpleGraph V} {H : SimpleGraph W}
    (hadj : ∀ a y, H.Adj (f a) y → ∃ b, y = f b ∧ G.Adj a b) {a b : V} (h : H.Reachable (f a) (f b)) :
    G.Reachable a b := by
  obtain ⟨p⟩ := h
  suffices ∀ (x y : W) (q : H.Walk x y) (a : V), x = f a → ∀ b, y = f b → G.Reachable a b from
    this _ _ p a rfl b rfl
  intro x y q
  induction q with
  | nil => intro a ha b hb; rw [hf (ha.symm.trans hb)]
  | cons hxy q ih =>
    intro a ha b hb
    subst ha
    obtain ⟨c, rfl, hac⟩ := hadj a _ hxy
    exact hac.reachable.trans (ih c rfl b hb)

lemma isSphere2_pull {σ : Finset (Finset V)} (h : IsSphere2 (σ.image (Finset.image f))) : IsSphere2 σ := by
  classical
  have hcardσ : (σ.image (Finset.image f)).card = σ.card := Finset.card_image_of_injective _ (image_image_injective hf)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have := h.pure _ (Finset.mem_image_of_mem _ ht)
    rwa [Finset.card_image_of_injective _ hf] at this
  · intro e he
    have := h.closed _ (mem_edgesOf_image hf he)
    rwa [edgeDeg_image hf] at this
  · intro v hv
    have hv' : f v ∈ vertsOf (σ.image (Finset.image f)) := by
      rw [vertsOf_image hf]; exact Finset.mem_image_of_mem f hv
    have hc := h.linkConn _ hv'
    intro a ha b hb
    have hl : ∀ x, x ∈ linkVerts σ v → f x ∈ linkVerts (σ.image (Finset.image f)) (f v) := by
      intro x hx
      simp only [linkVerts, Finset.mem_erase, mem_vertsOf, Finset.mem_filter] at hx ⊢
      obtain ⟨hxv, t, ⟨ht, hvt⟩, hxt⟩ := hx
      exact ⟨fun h' => hxv (hf h'), t.image f, ⟨Finset.mem_image_of_mem _ ht, Finset.mem_image_of_mem f hvt⟩,
        Finset.mem_image_of_mem f hxt⟩
    refine reachable_pull hf ?_ (hc _ (hl a ha) _ (hl b hb))
    intro a' y ⟨hne, hmem⟩
    obtain ⟨t, ht, hteq⟩ := Finset.mem_image.1 hmem
    have hy : y ∈ t.image f := by rw [hteq]; simp
    obtain ⟨b', -, rfl⟩ := Finset.mem_image.1 hy
    refine ⟨b', rfl, fun h' => hne (by rw [h']), ?_⟩
    have : t = {v, a', b'} := by
      apply Finset.image_injective hf
      rw [hteq]; simp [Finset.image_insert, Finset.image_singleton]
    rw [← this]; exact ht
  · intro a ha b hb
    have hm : ∀ x, x ∈ vertsOf σ → f x ∈ vertsOf (σ.image (Finset.image f)) := by
      intro x hx; rw [vertsOf_image hf]; exact Finset.mem_image_of_mem f hx
    refine reachable_pull hf ?_ (h.conn _ (hm a ha) _ (hm b hb))
    intro a' y ⟨hne, hmem⟩
    rw [edgesOf_image hf] at hmem
    obtain ⟨e, he, heq⟩ := Finset.mem_image.1 hmem
    have hy : y ∈ e.image f := by rw [heq]; simp
    obtain ⟨b', -, rfl⟩ := Finset.mem_image.1 hy
    refine ⟨b', rfl, fun h' => hne (by rw [h']), ?_⟩
    have : e = {a', b'} := by
      apply Finset.image_injective hf
      rw [heq]; simp [Finset.image_insert, Finset.image_singleton]
    rw [← this]; exact he
  · have := h.euler
    rw [vertsOf_image hf, edgesOf_image hf, Finset.card_image_of_injective _ hf, hcardσ,
      Finset.card_image_of_injective _ (image_image_injective hf)] at this
    exact this

/-- **6-nets pull back along injective relabellings.** -/
theorem IsNet.pull {N : Net V} {M : Net W} (hM : IsNet M) (hfaces : M.faces = N.faces.image (map3 f)) : IsNet N := by
  classical
  have hσ : M.σ = N.σ.image (Finset.image f) := by
    simp only [Net.σ, hfaces, Finset.image_image]
    exact Finset.image_congr fun x _ => tri_map3 f x
  have hmem : ∀ x ∈ N.faces, map3 f x ∈ M.faces := fun x hx => by rw [hfaces]; exact Finset.mem_image_of_mem _ hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨h1, h2, h3⟩ := hM.distinct _ (hmem x hx)
    exact ⟨fun h => h1 (by simp [map3, h]), fun h => h2 (by simp [map3, h]), fun h => h3 (by simp [map3, h])⟩
  · intro x hx y hy hxy
    apply map3_injective hf
    apply hM.inj (hmem x hx) (hmem y hy)
    simp only [tri_map3]; rw [hxy]
  · have h2 := hM.sphere; rw [hσ] at h2; exact isSphere2_pull hf h2
  · have hdN : ∀ x ∈ N.faces, x.1 ≠ x.2.1 ∧ x.2.1 ≠ x.2.2 ∧ x.1 ≠ x.2.2 := by
      intro x hx
      obtain ⟨h1, h2, h3⟩ := hM.distinct _ (hmem x hx)
      exact ⟨fun h => h1 (by simp [map3, h]), fun h => h2 (by simp [map3, h]), fun h => h3 (by simp [map3, h])⟩
    have hdc : ∀ u v, dcount N.faces u v = dcount M.faces (f u) (f v) := by
      intro u v
      unfold dcount
      rw [hfaces, Finset.filter_image, Finset.card_image_of_injective _ (map3_injective hf)]
      congr 1
      apply Finset.filter_congr
      intro x _
      simp only [Function.comp_apply, IsDir, map3, hf.eq_iff]
    rw [bdry_chain_eq_zero_iff hdN]
    have hM' := (bdry_chain_eq_zero_iff hM.distinct).1 hM.closed
    intro u v huv
    rw [hdc, hdc]
    rcases lt_or_gt_of_ne (hf.ne (ne_of_lt huv)) with h | h
    · exact hM' _ _ h
    · exact (hM' _ _ h).symm
  · intro v
    have := hM.maxdeg (f v)
    unfold Net.deg at this ⊢
    rw [hσ, Finset.filter_image, Finset.card_image_of_injective _ (image_image_injective hf)] at this
    convert this using 2
    apply Finset.filter_congr
    intro t _
    simp only [Function.comp_apply, Finset.mem_image, hf.eq_iff, exists_eq_right]

end Pull

/-- the vertices of a face lie in the vertex set -/
lemma mem_verts_of_face {N : Net V} {x : V × V × V} (hx : x ∈ N.faces) :
    x.1 ∈ N.verts ∧ x.2.1 ∈ N.verts ∧ x.2.2 ∈ N.verts := by
  have ht : tri x ∈ N.σ := Finset.mem_image_of_mem tri hx
  refine ⟨?_, ?_, ?_⟩ <;> exact mem_vertsOf.2 ⟨tri x, ht, by simp [tri]⟩

/-- **6-nets pull back along relabellings injective on the vertices** (nets over `ℕ`): the map is extended off the
vertex set to an injective map of `ℕ`, past the largest value on the vertex set. -/
theorem IsNet.pullOn {N M : Net ℕ} {f : ℕ → ℕ} (hf : Set.InjOn f N.verts) (hM : IsNet M)
    (hfaces : M.faces = N.faces.image (map3 f)) : IsNet N := by
  classical
  set m := (N.verts.image f).sup id + 1 with hm
  let g : ℕ → ℕ := fun x => if x ∈ N.verts then f x else m + x
  have hle : ∀ x ∈ N.verts, f x < m := fun x hx => by
    have := Finset.le_sup (f := id) (Finset.mem_image_of_mem f hx); simp only [id] at this; omega
  have hg : Function.Injective g := by
    intro x y h
    simp only [g] at h
    by_cases hx : x ∈ N.verts <;> by_cases hy : y ∈ N.verts <;> simp only [hx, hy, if_true, if_false] at h
    · exact hf hx hy h
    · have := hle x hx; omega
    · have := hle y hy; omega
    · omega
  refine IsNet.pull hg hM ?_
  rw [hfaces]
  refine Finset.image_congr fun x hx => ?_
  obtain ⟨h1, h2, h3⟩ := mem_verts_of_face (Finset.mem_coe.1 hx)
  simp [map3, g, h1, h2, h3]

end Tetvol
