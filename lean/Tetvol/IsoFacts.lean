import Tetvol.Census11
import Tetvol.OpenRange

/-! Basic facts about `NetIso` (Census11.lean): it composes, and it preserves the number of vertices, degrees and
adjacency. Used by the open-range coverage argument (notes/lean-spec-L5.md). -/

namespace Tetvol.Census
open Taut

variable {V W X : Type*} [LinearOrder V] [LinearOrder W] [LinearOrder X]

lemma NetIso.card_verts {N : Net V} {M : Net W} (h : NetIso N M) : M.verts.card = N.verts.card := by
  obtain ⟨f, hf, hv, -⟩ := h
  rw [← hv, Finset.card_image_of_injOn hf]

lemma NetIso.trans {N : Net V} {M : Net W} {L : Net X} (h₁ : NetIso N M) (h₂ : NetIso M L) : NetIso N L := by
  classical
  obtain ⟨f, hf, hv, hs⟩ := h₁
  obtain ⟨g, hg, hv', hs'⟩ := h₂
  refine ⟨g ∘ f, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    have ha' : f a ∈ M.verts := hv ▸ Finset.mem_image_of_mem f ha
    have hb' : f b ∈ M.verts := hv ▸ Finset.mem_image_of_mem f hb
    exact hf ha hb (hg ha' hb' hab)
  · rw [← Finset.image_image, hv, hv']
  · rw [← hs', ← hs, Finset.image_image]
    refine Finset.image_congr fun s _ => ?_
    simp only [Function.comp_apply, Finset.image_image]

/-- a face of `N` lies in its vertex set -/
lemma face_subset_verts {N : Net V} {s : Finset V} (hs : s ∈ N.σ) : s ⊆ N.verts :=
  fun _ hv => mem_vertsOf.mpr ⟨s, hs, hv⟩

/-- the degree is preserved -/
lemma NetIso.deg {N : Net V} {M : Net W} (h : NetIso N M) {v : V} (hv : v ∈ N.verts) :
    ∃ f : V → W, Set.InjOn f N.verts ∧ N.verts.image f = M.verts ∧ N.σ.image (Finset.image f) = M.σ ∧
      M.deg (f v) = N.deg v := by
  classical
  obtain ⟨f, hf, hvs, hs⟩ := h
  refine ⟨f, hf, hvs, hs, ?_⟩
  have hinj : Set.InjOn (Finset.image f) (N.σ : Set (Finset V)) := by
    intro s hsN t htN hst
    ext a
    constructor
    · intro ha
      have : f a ∈ t.image f := hst ▸ Finset.mem_image_of_mem f ha
      obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp this
      rw [hf (face_subset_verts hsN ha) (face_subset_verts htN hb) hba.symm]; exact hb
    · intro ha
      have : f a ∈ s.image f := hst.symm ▸ Finset.mem_image_of_mem f ha
      obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp this
      rw [hf (face_subset_verts htN ha) (face_subset_verts hsN hb) hba.symm]; exact hb
  have hfil : M.σ.filter (f v ∈ ·) = (N.σ.filter (v ∈ ·)).image (Finset.image f) := by
    rw [← hs]
    ext t
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨s, hsN, rfl⟩, hvt⟩
      refine ⟨s, ⟨hsN, ?_⟩, rfl⟩
      obtain ⟨b, hb, hbv⟩ := Finset.mem_image.mp hvt
      rw [← hf (face_subset_verts hsN hb) hv hbv]; exact hb
    · rintro ⟨s, ⟨hsN, hvs'⟩, rfl⟩
      exact ⟨⟨s, hsN, rfl⟩, Finset.mem_image_of_mem f hvs'⟩
  rw [Net.deg, Net.deg, hfil, Finset.card_image_of_injOn (hinj.mono (by
    intro s hs'; exact (Finset.mem_filter.mp hs').1))]

end Tetvol.Census
