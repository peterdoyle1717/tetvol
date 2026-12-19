import Tetvol.Sym
import Tetvol.IsNetMap
import Tetvol.RelabelOn

/-!
# Nets up to rotation of their faces, and images of nets (spec notes/lean-spec-L3-M3-locality.md §10.7)

`rotNet N` stores each face of `N` least-first (`TetvolCore.rot`), as `glue` and `rawG` do; it is a 6-net with the same complex
and chain when `N` is (`IsNet.rotNet`). `imgNet g N` relabels by `g`; for `g` injective on the vertices it is a
6-net with the same tetrahedral volume (`IsNet.imgNet`). `image_rot_eq_of_cyc`: two face sets with the same cyclic
triangles have the same least-first faces. Together (`transfer`): a net whose faces, up to rotation, are the images
of a 6-net's faces under a map injective on its vertices is, once stored least-first, a 6-net with as many vertices
and the same tetrahedral volume.
-/

namespace Tetvol
open Taut TetvolCore

/-- the net with each face stored least-first -/
def rotNet (N : Net ℕ) : Net ℕ := ⟨N.faces.image TetvolCore.rot⟩

/-- the net relabelled by `g` -/
def imgNet (g : ℕ → ℕ) (N : Net ℕ) : Net ℕ := ⟨N.faces.image (map3 g)⟩

lemma tri_rot (t : ℕ × ℕ × ℕ) : tri (TetvolCore.rot t) = tri t := by
  obtain ⟨a, b, c⟩ := t
  simp only [TetvolCore.rot]
  split_ifs <;> ext <;> simp only [tri, Finset.mem_insert, Finset.mem_singleton] <;> tauto

lemma ori_rot (t : ℕ × ℕ × ℕ) : ori (TetvolCore.rot t).1 (TetvolCore.rot t).2.1 (TetvolCore.rot t).2.2 = (ori t.1 t.2.1 t.2.2 : Chain ℕ) := by
  obtain ⟨a, b, c⟩ := t
  simp only [TetvolCore.rot]
  split_ifs
  · rfl
  · exact ori_cycle a b c
  · exact (ori_cycle c a b).symm

lemma rot_rot (t : ℕ × ℕ × ℕ) : TetvolCore.rot (TetvolCore.rot t) = TetvolCore.rot t := by
  obtain ⟨a, b, c⟩ := t
  simp only [TetvolCore.rot]
  split_ifs <;> simp_all <;> omega

lemma distinct_rot {t : ℕ × ℕ × ℕ} (h : t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2) :
    (TetvolCore.rot t).1 ≠ (TetvolCore.rot t).2.1 ∧ (TetvolCore.rot t).2.1 ≠ (TetvolCore.rot t).2.2 ∧ (TetvolCore.rot t).1 ≠ (TetvolCore.rot t).2.2 := by
  obtain ⟨a, b, c⟩ := t
  obtain ⟨h1, h2, h3⟩ := h
  simp only [TetvolCore.rot]
  simp only [ne_eq] at h1 h2 h3
  split_ifs <;> simp only [ne_eq] <;> omega

lemma rotNet_σ (N : Net ℕ) : (rotNet N).σ = N.σ := by
  simp only [Net.σ, rotNet, Finset.image_image]
  congr 1; funext t; exact tri_rot t

/-- **Storing the faces least-first keeps a 6-net a 6-net**, with the same complex and chain. -/
theorem IsNet.rotNet {N : Net ℕ} (hN : IsNet N) :
    IsNet (rotNet N) ∧ (rotNet N).σ = N.σ ∧ (rotNet N).chain = N.chain := by
  have hσ := rotNet_σ N
  have hinj : Set.InjOn TetvolCore.rot (N.faces : Set (ℕ × ℕ × ℕ)) := fun f hf g hg h =>
    hN.inj hf hg (by rw [← tri_rot f, h, tri_rot])
  have hch : (Tetvol.rotNet N).chain = N.chain := by
    simp only [Net.chain, Tetvol.rotNet]
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun f _ => ori_rot f
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hσ, hch⟩
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf
    exact distinct_rot (hN.distinct g hg)
  · intro f hf f' hf' h
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hf)
    obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hf')
    rw [tri_rot, tri_rot] at h
    rw [hN.inj hg hg' h]
  · rw [hσ]; exact hN.sphere
  · rw [hch]; exact hN.closed
  · intro v
    show ((Tetvol.rotNet N).σ.filter (v ∈ ·)).card ≤ 6
    rw [hσ]; exact hN.maxdeg v

lemma imgNet_σ (g : ℕ → ℕ) (N : Net ℕ) : (imgNet g N).σ = N.σ.image (Finset.image g) := by
  simp only [Net.σ, imgNet, Finset.image_image]
  congr 1; funext t; exact tri_map3 g t

lemma imgNet_verts (g : ℕ → ℕ) (N : Net ℕ) : (imgNet g N).verts = N.verts.image g := by
  ext y
  simp only [Net.verts, imgNet_σ, mem_vertsOf, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hy⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨x, ⟨s, hs, hx⟩, rfl⟩
  · rintro ⟨x, ⟨s, hs, hx⟩, rfl⟩
    exact ⟨_, ⟨s, hs, rfl⟩, Finset.mem_image_of_mem g hx⟩

/-- **A 6-net relabelled by a map injective on its vertices is a 6-net**, with as many vertices and the same
tetrahedral volume. -/
theorem IsNet.imgNet {N : Net ℕ} (hN : IsNet N) {g : ℕ → ℕ} (hg : Set.InjOn g N.verts) :
    IsNet (imgNet g N) ∧ (imgNet g N).verts.card = N.verts.card ∧ tetvol (imgNet g N) = tetvol N := by
  classical
  set h := Function.invFunOn g (N.verts : Set ℕ) with hh
  have hhg : ∀ x ∈ N.verts, h (g x) = x := fun x hx => hg.leftInvOn_invFunOn (Finset.mem_coe.2 hx)
  have hv := imgNet_verts g N
  have hI : IsNet (Tetvol.imgNet g N) := by
    refine IsNet.pullOn (f := h) ?_ hN ?_
    · rw [hv]
      intro y hy y' hy' hyy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy')
      rw [hhg x hx, hhg x' hx'] at hyy
      rw [hyy]
    · simp only [Tetvol.imgNet, Finset.image_image]
      symm
      convert Finset.image_id (s := N.faces) using 1
      refine Finset.image_congr fun x hx => ?_
      obtain ⟨h1, h2, h3⟩ := mem_verts_of_face (Finset.mem_coe.1 hx)
      simp only [Function.comp_apply, map3, hhg _ h1, hhg _ h2, hhg _ h3, id]
  refine ⟨hI, by rw [hv, Finset.card_image_of_injOn hg], ?_⟩
  exact (tetvol_eq_of_injOn hN hI hg (imgNet_σ g N).symm).symm

/-- two face sets with the same cyclic triangles have the same least-first faces -/
lemma image_rot_eq_of_cyc {A B : Finset (ℕ × ℕ × ℕ)}
    (hA : ∀ u ∈ A, u.1 ≠ u.2.1 ∧ u.2.1 ≠ u.2.2 ∧ u.1 ≠ u.2.2)
    (h : ∀ t, (∃ u ∈ A, CycR u t) ↔ (∃ u ∈ B, CycR u t)) : A.image TetvolCore.rot = B.image TetvolCore.rot := by
  ext t
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨u', hu', hc⟩ := (h u).1 ⟨u, hu, CycR.refl u⟩
    exact ⟨u', hu', rot_of_cycR (hA u hu) hc.symm⟩
  · rintro ⟨u', hu', rfl⟩
    obtain ⟨u, hu, hc⟩ := (h u').2 ⟨u', hu', CycR.refl u'⟩
    exact ⟨u, hu, (rot_of_cycR (hA u hu) hc).symm⟩

/-- **Transfer.** If, up to rotation, the faces of `M` are the images under `g` of the faces of a 6-net `N`, `g`
injective on the vertices of `N`, and `M` stores its faces least-first, then `M` is a 6-net with as many vertices
as `N` and the same tetrahedral volume. -/
theorem transfer {N M : Net ℕ} (hN : IsNet N) {g : ℕ → ℕ} (hg : Set.InjOn g N.verts)
    (hM : ∀ u ∈ M.faces, TetvolCore.rot u = u)
    (hcyc : ∀ t, (∃ u ∈ N.faces, CycR (map3 g u) t) ↔ (∃ u ∈ M.faces, CycR u t)) :
    IsNet M ∧ M.verts.card = N.verts.card ∧ tetvol M = tetvol N := by
  obtain ⟨hI, hc, ht⟩ := hN.imgNet hg
  have hdist : ∀ u ∈ (Tetvol.imgNet g N).faces, u.1 ≠ u.2.1 ∧ u.2.1 ≠ u.2.2 ∧ u.1 ≠ u.2.2 := hI.distinct
  have hMr : M.faces.image TetvolCore.rot = M.faces := by
    rw [Finset.image_congr (g := id) (fun u hu => hM u (Finset.mem_coe.1 hu)), Finset.image_id]
  have hF : M.faces = (Tetvol.imgNet g N).faces.image TetvolCore.rot := by
    rw [← hMr]
    refine (image_rot_eq_of_cyc hdist fun t => ?_).symm
    rw [← hcyc t]
    simp only [Tetvol.imgNet, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, h⟩; exact ⟨u, hu, h⟩
    · rintro ⟨u, hu, h⟩; exact ⟨_, ⟨u, hu, rfl⟩, h⟩
  have heq : M = rotNet (Tetvol.imgNet g N) := by
    cases M; exact congrArg Net.mk hF
  obtain ⟨hR, hσ, hch⟩ := hI.rotNet
  subst heq
  refine ⟨hR, ?_, ?_⟩
  · rw [← hc]; simp only [Net.verts, hσ]
  · rw [← ht, tetvol, tetvol, hch]

end Tetvol
