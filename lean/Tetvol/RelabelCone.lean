import Tetvol.RelabelOn
import Tetvol.Ops

/-!
# Relabelling commutes with coning

`relabelOn f (cone x Y) = cone (f x) (relabelOn f Y)` for every map `f` and chain `Y` (both sides vanish where `f`
identifies two vertices of a simplex), so `relabelOn f (ori a b c) = ori (f a) (f b) (f c)`.
-/

namespace Tetvol
open Taut Classical

variable {V W : Type*} [LinearOrder V] [LinearOrder W]

lemma relabelOn_coneGen (f : V → W) (x : V) (s : Finset V) :
    relabelOn f (coneGen x s) = cone (f x) (relabelGenOn f s) := by
  by_cases hxs : x ∈ s
  · rw [coneGen, if_pos hxs, map_zero]
    by_cases hf : Set.InjOn f (s : Set V)
    · rw [relabelGenOn_of_injOn f hf, map_zsmul, cone_single, coneGen,
        if_pos (Finset.mem_image_of_mem f hxs), smul_zero, smul_zero]
    · rw [relabelGenOn, if_neg hf, map_zero]
  rw [coneGen, if_neg hxs, map_zsmul, relabelOn_single, one_smul]
  by_cases hfi : Set.InjOn f ((insert x s : Finset V) : Set V)
  · have hf : Set.InjOn f (s : Set V) := hfi.mono (by simp)
    have hfx : f x ∉ s.image f := by
      intro h
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 h
      exact hxs (hfi (by simp [hy]) (by simp) hyx ▸ hy)
    rw [relabelGenOn_of_injOn f hfi, relabelGenOn_of_injOn f hf, map_zsmul, cone_single, coneGen, if_neg hfx,
      Finset.image_insert, psgnOn_insert f hxs, smul_smul, one_smul, smul_smul]
    congr 1
    have h := sgn_mul_sgn_image f hxs hfi
    have hp := sgn_mul_self x s
    linear_combination (-(sgn x s * psgnOn f s)) * h + (psgnOn f s * sgn (f x) (s.image f)) * hp
  · rw [relabelGenOn, if_neg hfi, smul_zero]
    by_cases hf : Set.InjOn f (s : Set V)
    · have hfx : f x ∈ s.image f := by
        rw [Finset.coe_insert, Set.injOn_insert (by simpa using hxs)] at hfi
        push_neg at hfi
        obtain ⟨y, hy, hyx⟩ := hfi hf
        exact Finset.mem_image.2 ⟨y, by simpa using hy, hyx⟩
      rw [relabelGenOn_of_injOn f hf, map_zsmul, cone_single, coneGen, if_pos hfx, smul_zero, smul_zero]
    · rw [relabelGenOn, if_neg hf, map_zero]

/-- **Relabelling commutes with coning.** -/
theorem relabelOn_cone (f : V → W) (x : V) (Y : Chain V) :
    relabelOn f (cone x Y) = cone (f x) (relabelOn f Y) := by
  have h : (relabelOn f).comp (cone x) = (cone (f x)).comp (relabelOn f) := by
    refine Finsupp.lhom_ext fun s c => ?_
    simp only [LinearMap.comp_apply, cone_single, relabelOn_single, map_zsmul, relabelOn_coneGen]
  exact congrArg (fun φ : Chain V →ₗ[ℤ] Chain W => φ Y) h

lemma relabelOn_single_singleton (f : V → W) (c : V) :
    relabelOn f (Finsupp.single {c} (1 : ℤ)) = Finsupp.single {f c} 1 := by
  rw [relabelOn_single, one_smul, relabelGenOn_of_injOn f (by simp), Finset.image_singleton]
  have : psgnOn f {c} = 1 := by
    rw [psgnOn, invOn, Finset.singleton_product_singleton, Finset.filter_singleton, if_neg (by simp)]
    simp
  rw [this, one_smul]

/-- **The relabelled oriented triangle.** -/
theorem relabelOn_ori (f : V → W) (a b c : V) : relabelOn f (ori a b c) = ori (f a) (f b) (f c) := by
  rw [ori, ori, relabelOn_cone, relabelOn_cone, relabelOn_single_singleton]

end Tetvol
