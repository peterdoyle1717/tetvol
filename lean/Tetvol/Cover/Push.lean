import Tetvol.IsNetMap

/-! # 6-nets push forward along injective relabellings (the converse of `IsNet.pull`; spec L7 §6a) -/

namespace Tetvol
open Taut

variable {V W : Type*} [LinearOrder V] [LinearOrder W] {f : V → W} (hf : Function.Injective f)
include hf

lemma isSphere2_push {σ : Finset (Finset V)} (h : IsSphere2 σ) : IsSphere2 (σ.image (Finset.image f)) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t' ht'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 ht'
    rw [Finset.card_image_of_injective _ hf]; exact h.pure t ht
  · intro e' he'
    rw [edgesOf_image hf] at he'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 he'
    rw [edgeDeg_image hf]; exact h.closed e he
  · intro v' hv'
    rw [vertsOf_image hf] at hv'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hv'
    have hl : ∀ x', x' ∈ linkVerts (σ.image (Finset.image f)) (f v) → ∃ x ∈ linkVerts σ v, f x = x' := by
      intro x' hx'
      simp only [linkVerts, Finset.mem_erase, mem_vertsOf, Finset.mem_filter] at hx'
      obtain ⟨hxv, t', ⟨ht', hvt⟩, hxt⟩ := hx'
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 ht'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hxt
      obtain ⟨v0, hv0, he⟩ := Finset.mem_image.1 hvt
      obtain rfl := hf he
      refine ⟨x, ?_, rfl⟩
      simp only [linkVerts, Finset.mem_erase, mem_vertsOf, Finset.mem_filter]
      exact ⟨fun h' => hxv (by rw [h']), t, ⟨ht, hv0⟩, hx⟩
    intro a' ha' b' hb'
    obtain ⟨a, ha, rfl⟩ := hl a' ha'
    obtain ⟨b, hb, rfl⟩ := hl b' hb'
    refine (h.linkConn v hv a ha b hb).map (⟨f, ?_⟩ : linkGraph σ v →g linkGraph (σ.image (Finset.image f)) (f v))
    intro x y ⟨hne, hmem⟩
    refine ⟨hf.ne hne, Finset.mem_image.2 ⟨_, hmem, ?_⟩⟩
    simp [Finset.image_insert, Finset.image_singleton]
  · intro a' ha' b' hb'
    rw [vertsOf_image hf] at ha' hb'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb'
    refine (h.conn a ha b hb).map (⟨f, ?_⟩ : skel σ →g skel (σ.image (Finset.image f)))
    intro x y ⟨hne, hmem⟩
    refine ⟨hf.ne hne, ?_⟩
    have := mem_edgesOf_image hf hmem
    simpa [Finset.image_insert, Finset.image_singleton] using this
  · rw [vertsOf_image hf, edgesOf_image hf, Finset.card_image_of_injective _ hf,
      Finset.card_image_of_injective _ (image_image_injective hf),
      Finset.card_image_of_injective _ (image_image_injective hf)]
    exact h.euler

/-- **6-nets push forward along injective relabellings.** -/
theorem IsNet.push {N : Net V} {M : Net W} (hN : IsNet N) (hfaces : M.faces = N.faces.image (map3 f)) : IsNet M := by
  classical
  have hσ : M.σ = N.σ.image (Finset.image f) := by
    simp only [Net.σ, hfaces, Finset.image_image]
    exact Finset.image_congr fun x _ => tri_map3 f x
  have hd : ∀ x ∈ M.faces, x.1 ≠ x.2.1 ∧ x.2.1 ≠ x.2.2 ∧ x.1 ≠ x.2.2 := by
    intro x' hx'
    rw [hfaces] at hx'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
    obtain ⟨h1, h2, h3⟩ := hN.distinct x hx
    exact ⟨hf.ne h1, hf.ne h2, hf.ne h3⟩
  refine ⟨hd, ?_, ?_, ?_, ?_⟩
  · intro x' hx' y' hy' hxy
    rw [hfaces] at hx' hy'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx')
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy')
    rw [tri_map3, tri_map3] at hxy
    rw [hN.inj hx hy (Finset.image_injective hf hxy)]
  · rw [hσ]; exact isSphere2_push hf hN.sphere
  · have hdc : ∀ u v, dcount N.faces u v = dcount M.faces (f u) (f v) := by
      intro u v
      unfold dcount
      rw [hfaces, Finset.filter_image, Finset.card_image_of_injective _ (map3_injective hf)]
      congr 1
      apply Finset.filter_congr
      intro x _
      simp only [IsDir, map3, hf.eq_iff]
    have hsym : ∀ u v, dcount N.faces u v = dcount N.faces v u := by
      have hN' := (bdry_chain_eq_zero_iff hN.distinct).1 hN.closed
      intro u v
      rcases lt_trichotomy u v with h | h | h
      · exact hN' _ _ h
      · rw [h]
      · exact (hN' _ _ h).symm
    have hz : ∀ (u' v' : W), ((¬ ∃ u, f u = u') ∨ ¬ ∃ v, f v = v') → dcount M.faces u' v' = 0 := by
      intro u' v' h
      unfold dcount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x' hx' hdir
      rw [hfaces] at hx'
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hx'
      simp only [IsDir, map3] at hdir
      rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact h.elim (fun h => h ⟨_, h1⟩) (fun h => h ⟨_, h2⟩)
    rw [bdry_chain_eq_zero_iff hd]
    intro u' v' _
    by_cases hu : ∃ u, f u = u'
    · by_cases hv : ∃ v, f v = v'
      · obtain ⟨u, rfl⟩ := hu
        obtain ⟨v, rfl⟩ := hv
        rw [← hdc, ← hdc, hsym]
      · rw [hz _ _ (Or.inr hv), hz _ _ (Or.inl hv)]
    · rw [hz _ _ (Or.inl hu), hz _ _ (Or.inr hu)]
  · intro v'
    by_cases hv : ∃ v, f v = v'
    · obtain ⟨v, rfl⟩ := hv
      have := hN.maxdeg v
      unfold Net.deg at this ⊢
      rw [hσ, Finset.filter_image, Finset.card_image_of_injective _ (image_image_injective hf)]
      convert this using 2
      apply Finset.filter_congr
      intro t _
      simp only [Finset.mem_image, hf.eq_iff, exists_eq_right]
    · unfold Net.deg
      rw [Finset.filter_eq_empty_iff.2, Finset.card_empty]
      · omega
      · intro t' ht' hvt
        rw [hσ] at ht'
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 ht'
        obtain ⟨v, -, e⟩ := Finset.mem_image.1 hvt
        exact hv ⟨v, e⟩

end Tetvol
