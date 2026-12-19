import Tetvol.Flatten
import Taut.Complex2

/-!
# 6-nets and their tetrahedral volume

A net is a finite set of oriented triangles (triples of vertices). `IsNet N` says: each triple has three distinct
vertices; no triangle is listed twice (in any order); the underlying triangles form a combinatorial 2-sphere
(taut's `IsSphere2`: pure, every edge in two faces, connected vertex links, connected, Euler characteristic 2); the
orientations are coherent (the boundary of the sum of the oriented triangles is zero); every vertex lies in at
most six triangles. The tetrahedral volume is taut's `Zvol` of the chain of the net; `tetvol_isLeast` shows it is
the least number of tetrahedra, counted with multiplicity, in an integer 3-chain on the net's own vertices whose
boundary is the net.
-/

namespace Tetvol
open Taut

variable {V : Type*} [LinearOrder V]
set_option linter.unusedSectionVars false

/-- a finite set of oriented triangles -/
structure Net (V : Type*) where
  faces : Finset (V × V × V)

/-- the vertex set of a triple -/
def tri (f : V × V × V) : Finset V := {f.1, f.2.1, f.2.2}

namespace Net

/-- the underlying unoriented triangles -/
def σ (N : Net V) : Finset (Finset V) := N.faces.image tri

/-- the 2-chain of the net: the sum of its oriented triangles -/
noncomputable def chain (N : Net V) : Chain V := ∑ f ∈ N.faces, ori f.1 f.2.1 f.2.2

/-- the vertices of the net -/
def verts (N : Net V) : Finset V := vertsOf N.σ

/-- the number of triangles at `v` (on a sphere, the number of edges at `v`) -/
def deg (N : Net V) (v : V) : ℕ := (N.σ.filter (v ∈ ·)).card

end Net

/-- a 6-net: a coherently oriented combinatorial 2-sphere with every degree at most 6 -/
structure IsNet (N : Net V) : Prop where
  distinct : ∀ f ∈ N.faces, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.1 ≠ f.2.2
  inj : Set.InjOn tri (N.faces : Set (V × V × V))
  sphere : IsSphere2 N.σ
  closed : bdry N.chain = 0
  maxdeg : ∀ v, N.deg v ≤ 6

/-- the tetrahedral volume -/
noncomputable def tetvol (N : Net V) : ℕ := Zvol N.chain

/-- the shortfall g = 2V - 10 - tetvol -/
noncomputable def shortfall (N : Net V) : ℤ := 2 * (N.verts.card : ℤ) - 10 - tetvol N

/-! ## Oriented triangles as signed simplices -/

lemma eq_single_of_support_subset {X : Chain V} {s : Finset V} (h : X.support ⊆ {s}) :
    X = Finsupp.single s (X s) := by
  ext u
  rw [Finsupp.single_apply]
  split
  · subst_vars; rfl
  · rename_i hsu
    exact Finsupp.notMem_support_iff.mp fun hu => hsu (Finset.mem_singleton.mp (h hu)).symm

lemma ori_eq_single (a b c : V) : ori a b c = Finsupp.single {a, b, c} (ori a b c {a, b, c}) :=
  eq_single_of_support_subset (support_ori a b c)

lemma natAbs_ori_apply {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (ori a b c {a, b, c}).natAbs = 1 := by
  have h := nrm_ori hab hac hbc
  rw [ori_eq_single a b c, nrm_single] at h
  exact h

lemma ori_apply_of_ne {a b c : V} {s : Finset V} (hs : s ≠ {a, b, c}) : ori a b c s = 0 := by
  rw [ori_eq_single a b c, Finsupp.single_eq_of_ne hs]

namespace Net

lemma chain_apply (N : Net V) (s : Finset V) :
    N.chain s = ∑ f ∈ N.faces, if tri f = s then ori f.1 f.2.1 f.2.2 s else 0 := by
  rw [chain, Finset.sum_apply']
  refine Finset.sum_congr rfl fun f _ => ?_
  split
  · rfl
  · rename_i h; exact ori_apply_of_ne (Ne.symm h)

lemma chain_apply_tri {N : Net V} (hN : Set.InjOn tri (N.faces : Set (V × V × V))) {f : V × V × V}
    (hf : f ∈ N.faces) : N.chain (tri f) = ori f.1 f.2.1 f.2.2 (tri f) := by
  rw [chain_apply, Finset.sum_eq_single_of_mem f hf]
  · rw [if_pos rfl]
  · intro g hg hgf
    rw [if_neg]; intro h; exact hgf (hN hg hf h)

lemma support_chain {N : Net V} (hd : ∀ f ∈ N.faces, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.1 ≠ f.2.2)
    (hN : Set.InjOn tri (N.faces : Set (V × V × V))) : N.chain.support = N.σ := by
  ext s
  rw [Finsupp.mem_support_iff, σ, Finset.mem_image]
  constructor
  · intro h
    by_contra hno
    push Not at hno
    apply h
    rw [chain_apply]
    exact Finset.sum_eq_zero fun f hf => if_neg (hno f hf)
  · rintro ⟨f, hf, rfl⟩
    rw [chain_apply_tri hN hf]
    obtain ⟨h1, h2, h3⟩ := hd f hf
    intro h0
    have := natAbs_ori_apply h1 h3 h2
    rw [tri] at h0
    rw [h0] at this
    exact zero_ne_one this

lemma vert_chain {N : Net V} (hd : ∀ f ∈ N.faces, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.1 ≠ f.2.2)
    (hN : Set.InjOn tri (N.faces : Set (V × V × V))) : vert N.chain = N.verts := by
  ext v; rw [mem_vert, verts, mem_vertsOf, support_chain hd hN]

lemma pure_chain {N : Net V} (hN : IsNet N) : Pure 3 N.chain := by
  intro s hs
  rw [support_chain hN.distinct hN.inj] at hs
  exact hN.sphere.pure s hs

end Net

lemma IsNet.verts_nonempty {N : Net V} (hN : IsNet N) : N.verts.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hσ : N.σ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro f hf
    have h3 := hN.sphere.pure f hf
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < f.card)
    have : v ∈ N.verts := mem_vertsOf.mpr ⟨f, hf, hv⟩
    rw [h] at this; exact Finset.notMem_empty v this
  have he := hN.sphere.euler
  rw [hσ] at he
  simp [edgesOf, vertsOf] at he

/-! ## The bridge: optimal fillings are tetrahedral and use only the vertices of the boundary -/

/-- For a closed pure 2-chain, some filling of least norm consists of tetrahedra on the vertices of the chain. -/
theorem exists_optimal_tet_fill {X : Chain V} (x : V) (hX : bdry X = 0) (hP : Pure 3 X) :
    ∃ M, bdry M = X ∧ nrm M = Zvol X ∧ Pure 4 M ∧ vert M ⊆ vert X := by
  obtain ⟨M, hM, hMn⟩ := exists_fill x hX
  have ht : IsTaut M := by rw [IsTaut, hM, hMn]
  have h4 : ∀ s ∈ M.support, s.card = 3 + 1 := ht.dim_pure (by rw [hM]; exact hP)
  refine ⟨M, hM, hMn, h4, ?_⟩
  have := ht.vert_subset (fun s hs => by rw [h4 s hs]; omega)
  rwa [hM] at this

/-- `Zvol X` is the least number of tetrahedra (with multiplicity) in an integer 3-chain on any vertex set `A`
containing the vertices of `X` whose boundary is `X`. -/
theorem Zvol_isLeast {X : Chain V} (x : V) (hX : bdry X = 0) (hP : Pure 3 X) {A : Finset V} (hA : vert X ⊆ A) :
    IsLeast {n | ∃ M : Chain V, SuppP (fun s => s.card = 4 ∧ s ⊆ A) M ∧ bdry M = X ∧ nrm M = n} (Zvol X) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨M, hM, hMn, h4, hv⟩ := exists_optimal_tet_fill x hX hP
    refine ⟨M, fun s hs => ⟨h4 s hs, fun v hv' => hA (hv (mem_vert.mpr ⟨s, hs, hv'⟩))⟩, hM, hMn⟩
  · rintro n ⟨M, -, hM, rfl⟩
    exact Zvol_le hM

/-- **Bridge.** The tetrahedral volume of a 6-net is the least number of tetrahedra, counted with multiplicity, in
an integer 3-chain on the vertices of the net whose boundary is the net. -/
theorem tetvol_isLeast {N : Net V} (hN : IsNet N) :
    IsLeast {n | ∃ M : Chain V, SuppP (fun s => s.card = 4 ∧ s ⊆ N.verts) M ∧ bdry M = N.chain ∧ nrm M = n}
      (tetvol N) := by
  obtain ⟨x, -⟩ := hN.verts_nonempty
  rw [tetvol]
  exact Zvol_isLeast x hN.closed (Net.pure_chain hN) (by rw [Net.vert_chain hN.distinct hN.inj])

end Tetvol
