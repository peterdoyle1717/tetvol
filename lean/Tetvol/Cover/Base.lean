import Tetvol.Cover.Struct
import Tetvol.IsoFacts
import Tetvol.Glue
import TetvolExec.Cover

/-! # The base of the coverage induction: a 6-net with four vertices is the tetrahedron `TetvolCore.Cover.tet` -/

namespace Tetvol
open Taut Census

variable {V : Type*} [LinearOrder V]
set_option linter.unusedSectionVars false

/-- the rank of `v` in `s` -/
def rankIn (s : Finset V) (v : V) : ℕ := (s.filter (· < v)).card

lemma rankIn_injOn (s : Finset V) : Set.InjOn (rankIn s) s := by
  have mono : ∀ v ∈ s, ∀ w ∈ s, v < w → rankIn s v < rankIn s w := by
    intro v hv w hw hvw
    apply Finset.card_lt_card
    refine ⟨fun u hu => ?_, fun h => ?_⟩
    · simp only [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, hu.2.trans hvw⟩
    · have := (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hv, hvw⟩))).2
      exact lt_irrefl _ this
  intro v hv w hw hvw
  rcases lt_trichotomy v w with h | h | h
  · exact absurd hvw (mono v hv w hw h).ne
  · exact h
  · exact absurd hvw (mono w hw v hv h).ne'

lemma rankIn_image (s : Finset V) : s.image (rankIn s) = Finset.range s.card := by
  apply Finset.eq_of_subset_of_card_le
  · intro r hr
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hr
    apply Finset.mem_range.mpr
    apply Finset.card_lt_card
    exact ⟨Finset.filter_subset _ _, fun h => lt_irrefl v (Finset.mem_filter.mp (h hv)).2⟩
  · rw [Finset.card_range, Finset.card_image_of_injOn (rankIn_injOn s)]

/-- a 6-net with four vertices has as faces all the 3-subsets of its vertices -/
lemma IsNet.σ_of_four {N : Net V} (hN : IsNet N) (h4 : N.verts.card = 4) : N.σ = N.verts.powersetCard 3 := by
  have hc := two_mul_card_verts hN.sphere
  change 2 * N.verts.card = _ at hc
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    exact Finset.mem_powersetCard.mpr ⟨face_subset_verts ht, hN.sphere.pure t ht⟩
  · rw [Finset.card_powersetCard, h4]; simp; omega

lemma netOf_tet_verts : (netOf TetvolCore.Cover.tet).verts = Finset.range 4 := by decide
lemma netOf_tet_σ : (netOf TetvolCore.Cover.tet).σ = (Finset.range 4).powersetCard 3 := by decide

/-- **A 6-net with four vertices is isomorphic to `tet`.** -/
theorem IsNet.iso_tet {N : Net V} (hN : IsNet N) (h4 : N.verts.card = 4) :
    NetIso N (netOf TetvolCore.Cover.tet) := by
  have hinj := rankIn_injOn N.verts
  have himg := rankIn_image N.verts
  rw [h4] at himg
  refine ⟨rankIn N.verts, hinj, by rw [himg, netOf_tet_verts], ?_⟩
  rw [netOf_tet_σ, hN.σ_of_four h4]
  apply Finset.eq_of_subset_of_card_le
  · intro u hu
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hts, htc⟩ := Finset.mem_powersetCard.mp ht
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · rw [← himg]; exact Finset.image_subset_image hts
    · rw [Finset.card_image_of_injOn (hinj.mono (by exact_mod_cast hts)), htc]
  · rw [Finset.card_image_of_injOn]
    · simp [Finset.card_powersetCard, h4]
    · intro t ht t' ht' he
      have hts := (Finset.mem_powersetCard.mp ht).1
      have hts' := (Finset.mem_powersetCard.mp ht').1
      have : (rankIn N.verts) '' (t : Set V) = (rankIn N.verts) '' (t' : Set V) := by
        rw [← Finset.coe_image, ← Finset.coe_image]; exact congrArg _ he
      exact_mod_cast (hinj.image_eq_image_iff (by exact_mod_cast hts) (by exact_mod_cast hts')).mp this

end Tetvol
