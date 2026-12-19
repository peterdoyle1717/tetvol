import Tetvol.IsoFacts

/-! `NetIso` is symmetric (spec notes/lean-spec-L7-coverage.md §3). -/

namespace Tetvol.Census
open Taut

variable {V W : Type*} [LinearOrder V] [LinearOrder W]

/-- symmetry, through the inverse of `f` on the vertices of `N` (`V` nonempty, so that an inverse exists) -/
lemma NetIso.symm [Nonempty V] {N : Net V} {M : Net W} (h : NetIso N M) : NetIso M N := by
  classical
  obtain ⟨f, hf, hv, hs⟩ := h
  set g := Function.invFunOn f (N.verts : Set V)
  have hgf : ∀ v ∈ N.verts, g (f v) = v := fun v hv' => hf.leftInvOn_invFunOn hv'
  have hfg : ∀ w ∈ M.verts, g w ∈ N.verts ∧ f (g w) = w := by
    intro w hw
    rw [← hv] at hw
    obtain ⟨v, hv', rfl⟩ := Finset.mem_image.mp hw
    rw [hgf v hv']; exact ⟨hv', rfl⟩
  refine ⟨g, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    rw [← (hfg a ha).2, ← (hfg b hb).2, show g a = g b from hab]
  · ext v; constructor
    · intro hv'
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv'
      exact (hfg w hw).1
    · intro hv'
      exact Finset.mem_image.mpr ⟨f v, hv ▸ Finset.mem_image_of_mem f hv', hgf v hv'⟩
  · rw [← hs, Finset.image_image]
    refine (Finset.image_congr fun s hs' => ?_).trans Finset.image_id
    simp only [Function.comp_apply, Finset.image_image, id]
    conv_rhs => rw [← Finset.image_id (s := s)]
    exact Finset.image_congr fun v hv' => hgf v (face_subset_verts hs' hv')

end Tetvol.Census
