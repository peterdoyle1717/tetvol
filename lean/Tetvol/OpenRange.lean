import Tetvol.Flatten
import Tetvol.NetFacts

/-!
# The reduction lemmas of the open range (notes/lean-spec-L4.md, stage a)

* `Zvol_flat_cone`: for a closed pure 2-chain `X`, a vertex `x` and a vertex `b` of the link of `x`, replacing the
  star of `x` by the cone from `b` over the link costs at most `deg x X - 2` tetrahedra and lowers the norm by at
  least two.
* **Lemma A.** A 6-net with at least 14 vertices and a vertex of degree 3 has shortfall at least 1.
* **Lemma B.** At least 15 vertices and two adjacent vertices of degree 4: shortfall at least 1.
* `IsNet.exists_star4`: the faces at a vertex of degree 4 are a coherently oriented 4-cycle (`Star4`).
* **Lemma F.** Flattening a vertex of degree 4 does not raise the shortfall (`tetvol_le_flatAt`,
  `shortfall_flatAt_le`).
* **Lemma P.** The two diagonals of the star are not both edges (`Star4.free_diag`); at a free diagonal the
  flattening is a 6-net (`isNet_flatAt`: Taut's flip theorem, then the separation cut at the new vertex of
  degree 3) on the other vertices (`verts_flatAt`), `p` and `q` losing one degree (`deg_flatAt`).
* **The reduction** (`reduction`): with at least 16 vertices and shortfall at most 0, minimum degree 5, or a
  flattening to a 6-net with one vertex fewer, minimum degree at least 4 and shortfall at most 0.
-/

namespace Tetvol
open Taut

variable {V : Type*} [LinearOrder V]
set_option linter.unusedSectionVars false

/-! ## Chain lemmas -/

lemma pure_lk {X : Chain V} (hP : Pure 3 X) (x : V) : Pure 2 (lk x X) := by
  intro u hu
  rw [Finsupp.mem_support_iff, lk_apply] at hu
  by_cases hxu : x ∈ u
  · rw [if_pos hxu] at hu; exact absurd rfl hu
  · rw [if_neg hxu] at hu
    have h : X (insert x u) ≠ 0 := by intro h0; apply hu; rw [h0, mul_zero]
    have hc : (insert x u).card = 3 := hP _ (Finsupp.mem_support_iff.mpr h)
    rw [Finset.card_insert_of_notMem hxu] at hc
    show u.card = 2
    omega

lemma bdry_lk_eq_zero {X : Chain V} (hX : bdry X = 0) (x : V) : bdry (lk x X) = 0 := by
  have h := lk_bdry x X
  rw [hX, map_zero] at h
  exact neg_eq_zero.mp h.symm

lemma vert_lk_subset (x : V) (X : Chain V) : vert (lk x X) ⊆ vert (nbhd x X) := by
  intro w hw
  obtain ⟨u, hu, hwu⟩ := mem_vert.mp hw
  rw [Finsupp.mem_support_iff, lk_apply] at hu
  by_cases hxu : x ∈ u
  · rw [if_pos hxu] at hu; exact absurd rfl hu
  · rw [if_neg hxu] at hu
    refine mem_vert.mpr ⟨insert x u, ?_, Finset.mem_insert_of_mem hwu⟩
    rw [Finsupp.mem_support_iff, nbhd_apply, if_pos (Finset.mem_insert_self x u)]
    intro h0; apply hu; rw [h0, mul_zero]

lemma vert_cone_subset (b : V) (Y : Chain V) : vert (cone b Y) ⊆ insert b (vert Y) := by
  intro w hw
  obtain ⟨s, hs, hws⟩ := mem_vert.mp hw
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (support_cone b Y hs)
  rcases Finset.mem_insert.mp hws with h | h
  · exact h ▸ Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (mem_vert.mpr ⟨t, ht, h⟩)

/-- in a closed pure 1-chain every vertex lies on at least two edges, counted with multiplicity -/
lemma two_le_deg_of_closed {L : Chain V} (hL : bdry L = 0) (hP : Pure 2 L) {b : V} (hb : b ∈ vert L) :
    2 ≤ deg b L := by
  have h0 : deg b L ≠ 0 := fun h => (deg_eq_zero_iff.mp h) hb
  by_contra hlt
  have h1 : nrm (nbhd b L) = 1 := by rw [← deg]; omega
  obtain ⟨s, c, hsc⟩ := nrm_eq_one h1
  have hc : c ≠ 0 := by
    rintro rfl; rw [Finsupp.single_zero] at hsc; rw [hsc, nrm_zero] at h1; exact zero_ne_one h1
  have hss : s ∈ (nbhd b L).support := by
    rw [hsc, Finsupp.support_single_ne_zero _ hc]; exact Finset.mem_singleton_self s
  have hbs : b ∈ s := by
    rw [Finsupp.mem_support_iff, nbhd_apply] at hss
    by_contra hn; rw [if_neg hn] at hss; exact hss rfl
  have hs2 : s.card = 2 := (SuppP.nbhd hP b) s hss
  have he1 : (s.erase b).card = 1 := by rw [Finset.card_erase_of_mem hbs, hs2]
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp he1
  have hub : u ≠ b := by
    intro h; have : u ∈ s.erase b := hu ▸ Finset.mem_singleton_self u
    rw [h] at this; exact Finset.notMem_erase b s this
  have hs : s = {b, u} := by rw [← hu, Finset.insert_erase hbs]
  have key := nbhd_bdry_nbhd b L
  rw [hL, nbhd_zero, hsc, bdry_single] at key
  have hv := congrArg (fun M : Chain V => M {b}) key
  simp only [nbhd_apply, Finset.mem_singleton_self, if_true, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.coe_zero, Pi.zero_apply, bdryGen_apply] at hv
  rw [hs, Finset.sum_pair (Ne.symm hub)] at hv
  have hbu : ({b, u} : Finset V).erase b = {u} := by
    rw [Finset.erase_insert (by simpa [eq_comm] using hub)]
  have hub' : ({b, u} : Finset V).erase u = {b} := by
    rw [Finset.pair_comm, Finset.erase_insert (by simpa [eq_comm] using Ne.symm hub)]
  rw [hbu, hub', if_neg (by simpa [eq_comm] using hub), if_pos rfl, zero_add] at hv
  exact mul_ne_zero hc (sgn_ne_zero u {b, u}) hv

/-- **The flat cone over a link.** -/
theorem Zvol_flat_cone {X : Chain V} (hX : bdry X = 0) (hP : Pure 3 X) {x b : V} (hb : b ∈ vert (lk x X)) :
    Zvol X + 2 ≤ deg x X + Zvol (X - nbhd x X + cone b (lk x X)) ∧
      nrm (X - nbhd x X + cone b (lk x X)) + 2 ≤ nrm X := by
  have hL : bdry (lk x X) = 0 := bdry_lk_eq_zero hX x
  have hD : bdry (cone b (lk x X)) = lk x X := by
    have h := bdry_cone_add_cone_bdry b (lk x X)
    rwa [hL, map_zero, add_zero] at h
  have hDx : cone x (bdry (cone b (lk x X))) = nbhd x X := by rw [hD, cone_lk]
  have h1 := Zvol_le_flat hX hDx
  have h2 := nrm_cone_add_deg b (lk x X)
  have h3 := two_le_deg_of_closed hL (pure_lk hP x) hb
  have h4 := nrm_lk x X
  have h5 := (subChain_nbhd x X).nrm_add_nrm_sub
  have h6 := nrm_add_le (X - nbhd x X) (cone b (lk x X))
  have h7 : deg x X = nrm (nbhd x X) := rfl
  constructor <;> omega

lemma pure_flat_cone {X : Chain V} (hP : Pure 3 X) (x b : V) :
    Pure 3 (X - nbhd x X + cone b (lk x X)) := by
  refine SuppP.add (SuppP.sub hP (SuppP.nbhd hP x)) ?_
  intro s hs
  rw [Finsupp.mem_support_iff, cone_apply] at hs
  by_cases hbs : b ∈ s
  · rw [if_pos hbs] at hs
    have h : lk x X (s.erase b) ≠ 0 := by intro h0; apply hs; rw [h0, mul_zero]
    have h2 : (s.erase b).card = 2 := pure_lk hP x (s.erase b) (Finsupp.mem_support_iff.mpr h)
    rw [Finset.card_erase_of_mem hbs] at h2
    have : 1 ≤ s.card := Finset.card_pos.mpr ⟨b, hbs⟩
    show s.card = 3
    omega
  · rw [if_neg hbs] at hs; exact absurd rfl hs

lemma bdry_flat_cone {X : Chain V} (hX : bdry X = 0) (x b : V) :
    bdry (X - nbhd x X + cone b (lk x X)) = 0 := by
  have hL : bdry (lk x X) = 0 := bdry_lk_eq_zero hX x
  have hD : bdry (cone b (lk x X)) = lk x X := by
    have h := bdry_cone_add_cone_bdry b (lk x X)
    rwa [hL, map_zero, add_zero] at h
  have h := bdry_cone_add_cone_bdry x (lk x X)
  rw [hL, map_zero, add_zero, cone_lk] at h
  rw [map_add, map_sub, hX, h, hD]
  abel

/-- the flattening does not touch vertices away from the closed star -/
lemma nbhd_flat_cone_of_notMem {X : Chain V} {x b w : V} (hw : w ∉ vert (nbhd x X))
    (hb : b ∈ vert (lk x X)) : nbhd w (X - nbhd x X + cone b (lk x X)) = nbhd w X := by
  have hwb : b ≠ w := fun h => hw (h ▸ vert_lk_subset x X hb)
  have hwL : w ∉ vert (lk x X) := fun h => hw (vert_lk_subset x X h)
  rw [nbhd_add, nbhd_sub, nbhd_eq_zero_iff.mpr hw, nbhd_cone_of_ne hwb, nbhd_eq_zero_iff.mpr hwL, map_zero,
    sub_zero, add_zero]

/-! ## Nets -/

namespace Net

lemma natAbs_chain_of_mem {N : Net V} (hN : IsNet N) {s : Finset V} (hs : s ∈ N.σ) :
    (N.chain s).natAbs = 1 := by
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨h1, h2, h3⟩ := hN.distinct f hf
  rw [chain_apply_tri hN.inj hf, tri]
  exact natAbs_ori_apply h1 h3 h2

lemma nrm_chain {N : Net V} (hN : IsNet N) : nrm N.chain = N.σ.card := by
  rw [nrm_eq_sum_subset (support_chain hN.distinct hN.inj).le, Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl fun s hs => natAbs_chain_of_mem hN hs

lemma deg_chain {N : Net V} (hN : IsNet N) (v : V) : Taut.deg v N.chain = N.deg v := by
  have hsub : (nbhd v N.chain).support ⊆ N.σ.filter (v ∈ ·) := by
    intro s hs
    rw [Finsupp.mem_support_iff, nbhd_apply] at hs
    by_cases hv : v ∈ s
    · rw [if_pos hv] at hs
      rw [Finset.mem_filter, ← support_chain hN.distinct hN.inj]
      exact ⟨Finsupp.mem_support_iff.mpr hs, hv⟩
    · rw [if_neg hv] at hs; exact absurd rfl hs
  rw [Taut.deg, nrm_eq_sum_subset hsub, Net.deg, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_filter] at hs
  rw [nbhd_apply, if_pos hs.2, natAbs_chain_of_mem hN hs.1]

lemma vert_nbhd_chain_subset {N : Net V} (hN : IsNet N) (x : V) :
    vert (nbhd x N.chain) ⊆ insert x (linkVerts N.σ x) := by
  intro w hw
  obtain ⟨s, hs, hws⟩ := mem_vert.mp hw
  rw [Finsupp.mem_support_iff, nbhd_apply] at hs
  by_cases hx : x ∈ s
  · rw [if_pos hx] at hs
    have hsσ : s ∈ N.σ := by rw [← support_chain hN.distinct hN.inj]; exact Finsupp.mem_support_iff.mpr hs
    by_cases hwx : w = x
    · exact hwx ▸ Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwx, ?_⟩)
      exact mem_vertsOf.mpr ⟨s, Finset.mem_filter.mpr ⟨hsσ, hx⟩, hws⟩
  · rw [if_neg hx] at hs; exact absurd rfl hs

end Net

/-- `Σ_v deg v + 12 = 6 V` on a 6-net -/
lemma IsNet.sum_deg_add {N : Net V} (hN : IsNet N) :
    ∑ v ∈ N.verts, N.deg v + 12 = 6 * N.verts.card := by
  have h1 := sum_incident_faces_eq_three_mul_card hN.sphere
  have h2 := two_mul_card_verts hN.sphere
  have h3 : ∑ v ∈ N.verts, N.deg v = ∑ v ∈ vertsOf N.σ, (N.σ.filter (fun f => v ∈ f)).card := rfl
  rw [h3, h1, Net.verts]; omega

/-- the vertices of degree less than 6 number at most `12 - Σ_{v ∈ T} (5 - deg v)` -/
lemma IsNet.card_lt6_add {N : Net V} (hN : IsNet N) {T : Finset V} (hT : T ⊆ N.verts) :
    (N.verts.filter (fun v => N.deg v < 6)).card + ∑ v ∈ T, (5 - N.deg v) ≤ 12 := by
  set A := N.verts.filter (fun v => N.deg v < 6)
  have hsum := hN.sum_deg_add
  have hmax : ∀ v, N.deg v ≤ 6 := hN.maxdeg
  -- Σ_v (6 - deg v) = 12
  have hdef : ∑ v ∈ N.verts, (6 - N.deg v) = 12 := by
    have : ∑ v ∈ N.verts, (6 - N.deg v) + ∑ v ∈ N.verts, N.deg v = ∑ v ∈ N.verts, 6 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (hmax v)
    rw [Finset.sum_const, smul_eq_mul] at this; omega
  have hA : ∑ v ∈ A, (6 - N.deg v) = 12 := by
    rw [← hdef, Finset.sum_filter_of_ne]; intro v _ h; by_contra hc; apply h; have := hmax v; omega
  have hA' : ∑ v ∈ A, (6 - N.deg v) = A.card + ∑ v ∈ A, (5 - N.deg v) := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have := (Finset.mem_filter.mp hv).2; omega
  have hTA : ∑ v ∈ T, (5 - N.deg v) ≤ ∑ v ∈ A, (5 - N.deg v) := by
    calc ∑ v ∈ T, (5 - N.deg v) = ∑ v ∈ T.filter (fun v => N.deg v < 6), (5 - N.deg v) := by
          rw [Finset.sum_filter_of_ne]; intro v _ h; by_contra hc; apply h; omega
      _ ≤ ∑ v ∈ A, (5 - N.deg v) := by
          apply Finset.sum_le_sum_of_subset
          intro v hv; rw [Finset.mem_filter] at hv ⊢; exact ⟨hT hv.1, hv.2⟩
  omega

/-- a vertex of degree 6 outside a given set `S`, when there are enough vertices -/
lemma IsNet.exists_deg6_notMem {N : Net V} (hN : IsNet N) {T S : Finset V} (hT : T ⊆ N.verts)
    (hS : (N.verts.filter (fun v => N.deg v = 6) ∩ S).card + 12 < N.verts.card + ∑ v ∈ T, (5 - N.deg v)) :
    ∃ w ∈ N.verts, N.deg w = 6 ∧ w ∉ S := by
  set B := N.verts.filter (fun v => N.deg v = 6)
  set A := N.verts.filter (fun v => N.deg v < 6)
  have hAB : A.card + B.card = N.verts.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext v; simp only [A, B, Finset.mem_union, Finset.mem_filter]
      have := hN.maxdeg v; constructor
      · rintro (h | h) <;> [exact h.1; exact h.1]
      · intro h; by_cases h6 : N.deg v = 6 <;> [exact Or.inr ⟨h, h6⟩; exact Or.inl ⟨h, by omega⟩]
    · rw [Finset.disjoint_filter]; intro v _ h1 h2; omega
  have h1 : A.card + ∑ v ∈ T, (5 - N.deg v) ≤ 12 := hN.card_lt6_add hT
  have h2 : (B \ S).card + (B ∩ S).card = B.card := Finset.card_sdiff_add_card_inter B S
  obtain ⟨w, hw⟩ : (B \ S).Nonempty := by rw [← Finset.card_pos]; omega
  rw [Finset.mem_sdiff, Finset.mem_filter] at hw
  exact ⟨w, hw.1.1, hw.1.2, hw.2⟩

/-- **Lemma A.** A 6-net with at least 14 vertices and a vertex of degree 3 has shortfall at least 1. -/
theorem one_le_shortfall_of_deg3 {N : Net V} (hN : IsNet N) (hV : 14 ≤ N.verts.card) {x : V}
    (hx : x ∈ N.verts) (h3 : N.deg x = 3) : 1 ≤ shortfall N := by
  set X := N.chain
  have hX : bdry X = 0 := hN.closed
  have hP : Pure 3 X := Net.pure_chain hN
  have hdx : deg x X = 3 := by rw [Net.deg_chain hN, h3]
  -- a vertex b of the link
  obtain ⟨b, hb⟩ : (vert (lk x X)).Nonempty := by
    have hL0 : lk x X ≠ 0 := by
      intro h; have := nrm_lk x X; rw [h, nrm_zero] at this; omega
    obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.mpr hL0
    have hu2 := pure_lk hP x u hu
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < u.card)
    exact ⟨b, mem_vert.mpr ⟨u, hu, hb⟩⟩
  obtain ⟨hZ, hn⟩ := Zvol_flat_cone hX hP hb
  set Y := X - nbhd x X + cone b (lk x X)
  -- a vertex w of degree 6 outside the closed star of x
  have hlink : (linkVerts N.σ x).card = 3 := by rw [← hN.deg_eq_card_link hx, h3]
  obtain ⟨w, hw, hw6, hwS⟩ := hN.exists_deg6_notMem (T := {x}) (S := insert x (linkVerts N.σ x))
    (Finset.singleton_subset_iff.mpr hx) (by
      rw [Finset.sum_singleton, h3]
      have : (N.verts.filter (fun v => N.deg v = 6) ∩ insert x (linkVerts N.σ x)).card ≤ 3 := by
        calc _ ≤ (linkVerts N.σ x).card := by
              apply Finset.card_le_card; intro v hv
              rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_insert] at hv
              rcases hv.2 with rfl | h
              · rw [h3] at hv; omega
              · exact h
          _ = 3 := hlink
      omega)
  have hwv : w ∉ vert (nbhd x X) := fun h => hwS (Net.vert_nbhd_chain_subset hN x h)
  have hdw : deg w Y = 6 := by rw [deg, nbhd_flat_cone_of_notMem hwv hb, ← deg, Net.deg_chain hN, hw6]
  have hY : bdry Y = 0 := bdry_flat_cone hX x b
  have hc := Zvol_add_deg_le w hY
  have hnX : nrm X = N.σ.card := Net.nrm_chain hN
  have h2 := two_mul_card_verts hN.sphere
  have hT : tetvol N = Zvol X := rfl
  rw [shortfall, hT]
  have : N.verts = vertsOf N.σ := rfl
  rw [this] at hV ⊢
  omega

/-! ## Lemma B -/

/-- two vertices of a net are adjacent: distinct and on a common triangle -/
def Net.Adj (N : Net V) (u v : V) : Prop := u ≠ v ∧ ∃ t ∈ N.σ, u ∈ t ∧ v ∈ t

namespace Net

lemma nrm_filter_chain {N : Net V} (hN : IsNet N) (P : Finset V → Prop) [DecidablePred P] :
    nrm (N.chain.filter P) = (N.σ.filter P).card := by
  have hsub : (N.chain.filter P).support ⊆ N.σ.filter P := by
    intro s hs
    rw [Finsupp.support_filter, Finset.mem_filter] at hs
    rw [Finset.mem_filter, ← support_chain hN.distinct hN.inj]; exact hs
  rw [nrm_eq_sum_subset hsub, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_filter] at hs
  rw [Finsupp.filter_apply, if_pos hs.2, natAbs_chain_of_mem hN hs.1]

lemma chain_ne_zero {N : Net V} (hN : IsNet N) {s : Finset V} (hs : s ∈ N.σ) : N.chain s ≠ 0 := by
  intro h; have := natAbs_chain_of_mem hN hs; rw [h] at this; exact absurd this (by decide)

end Net

/-- the triangles through an edge `{x,p}` of a net: exactly two, with distinct third vertices -/
lemma IsNet.two_faces {N : Net V} (hN : IsNet N) {x p : V} (hxp : N.Adj x p) :
    ∃ y₁ y₂, y₁ ≠ y₂ ∧ y₁ ≠ x ∧ y₁ ≠ p ∧ y₂ ≠ x ∧ y₂ ≠ p ∧ {x, p, y₁} ∈ N.σ ∧ {x, p, y₂} ∈ N.σ ∧
      (N.σ.filter (fun s => x ∈ s ∧ p ∈ s)).card = 2 := by
  obtain ⟨hne, t, ht, hxt, hpt⟩ := hxp
  have he2 : ({x, p} : Finset V).card = 2 := Finset.card_pair hne
  have hmem : ({x, p} : Finset V) ∈ edgesOf N.σ :=
    mem_edgesOf.mpr ⟨t, ht, Finset.insert_subset hxt (Finset.singleton_subset_iff.mpr hpt), he2⟩
  have hdeg := hN.sphere.closed _ hmem
  have hfe : N.σ.filter (fun s => x ∈ s ∧ p ∈ s) = N.σ.filter (fun f => ({x, p} : Finset V) ⊆ f) := by
    ext s; simp [Finset.insert_subset_iff]
  rw [edgeDeg, ← hfe] at hdeg
  obtain ⟨t₁, t₂, h12, hpair⟩ := Finset.card_eq_two.mp hdeg
  have m1 : t₁ ∈ N.σ.filter (fun s => x ∈ s ∧ p ∈ s) := hpair ▸ Finset.mem_insert_self _ _
  have m2 : t₂ ∈ N.σ.filter (fun s => x ∈ s ∧ p ∈ s) := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [Finset.mem_filter] at m1 m2
  have third : ∀ u ∈ N.σ, x ∈ u → p ∈ u → ∃ y, y ≠ x ∧ y ≠ p ∧ u = {x, p, y} := by
    intro u hu hxu hpu
    obtain ⟨z, hz, rfl⟩ := exists_third (Finset.insert_subset hxu (Finset.singleton_subset_iff.mpr hpu)) he2
      (hN.sphere.pure u hu)
    refine ⟨z, ?_, ?_, ?_⟩
    · intro h; exact hz (h ▸ Finset.mem_insert_self _ _)
    · intro h; exact hz (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  obtain ⟨y₁, hy1x, hy1p, rfl⟩ := third t₁ m1.1 m1.2.1 m1.2.2
  obtain ⟨y₂, hy2x, hy2p, rfl⟩ := third t₂ m2.1 m2.2.1 m2.2.2
  refine ⟨y₁, y₂, ?_, hy1x, hy1p, hy2x, hy2p, m1.1, m2.1, hdeg⟩
  rintro rfl; exact h12 rfl

set_option maxHeartbeats 1000000 in
/-- **Lemma B.** A 6-net with at least 15 vertices and two adjacent vertices of degree 4 has shortfall at
least 1. -/
theorem one_le_shortfall_of_adj_deg4 {N : Net V} (hN : IsNet N) (hV : 15 ≤ N.verts.card) {x p : V}
    (hx : x ∈ N.verts) (hp : p ∈ N.verts) (hxp : N.Adj x p) (h4x : N.deg x = 4) (h4p : N.deg p = 4) :
    1 ≤ shortfall N := by
  classical
  set X := N.chain with hXdef
  have hX : bdry X = 0 := hN.closed
  have hP : Pure 3 X := Net.pure_chain hN
  have hsupp : X.support = N.σ := Net.support_chain hN.distinct hN.inj
  have hxp' : x ≠ p := hxp.1
  obtain ⟨y, y₂, hyy, hyx, hyp, hy2x, hy2p, hty, hty2, hedge⟩ := hN.two_faces hxp
  -- step 1: flatten x, coning its link from y
  have hyL : y ∈ vert (lk x X) := by
    refine mem_vert.mpr ⟨{p, y}, ?_, Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩
    rw [Finsupp.mem_support_iff, lk_apply, if_neg (by simp [hxp', hyx.symm])]
    have : insert x ({p, y} : Finset V) = {x, p, y} := rfl
    rw [this]; exact mul_ne_zero (sgn_ne_zero _ _) (Net.chain_ne_zero hN hty)
  obtain ⟨hZ1, hn1⟩ := Zvol_flat_cone hX hP hyL
  set L := lk x X with hLdef
  set Y₁ := X - nbhd x X + cone y L with hY1def
  have hY1 : bdry Y₁ = 0 := bdry_flat_cone hX x y
  have hP1 : Pure 3 Y₁ := pure_flat_cone hP x y
  have hdx : deg x X = 4 := by rw [Net.deg_chain hN, h4x]
  -- the faces at p
  have hfp : (N.σ.filter (fun s => p ∈ s)).card = 4 := h4p
  have hpx : (N.σ.filter (fun s => p ∈ s ∧ x ∈ s)).card = 2 := by
    rw [← hedge]; congr 1; ext s; simp [and_comm]
  have hpy : (N.σ.filter (fun s => p ∈ s ∧ y ∈ s)).card = 2 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := hN.two_faces (x := p) (p := y)
      ⟨hyp.symm, {x, p, y}, hty, by simp, by simp⟩
    exact h
  have hpxy : (N.σ.filter (fun s => (p ∈ s ∧ x ∈ s) ∧ y ∈ s)).card = 1 := by
    rw [Finset.card_eq_one]; refine ⟨{x, p, y}, ?_⟩
    ext s; simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hs, ⟨hps, hxs⟩, hys⟩
      have h3 := hN.sphere.pure s hs
      have hsub : ({x, p, y} : Finset V) ⊆ s := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> assumption
      have hc : ({x, p, y} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hxp', hyx.symm]), Finset.card_pair hyp.symm]
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    · rintro rfl; exact ⟨hty, ⟨by simp, by simp⟩, by simp⟩
  have hpnot : (N.σ.filter (fun s => (p ∈ s ∧ ¬ x ∈ s) ∧ ¬ y ∈ s)).card = 1 := by
    set A := N.σ.filter (fun s => p ∈ s) with hA
    have eX : A.filter (fun s => x ∈ s) = N.σ.filter (fun s => p ∈ s ∧ x ∈ s) := by
      ext s; simp only [hA, Finset.mem_filter]; tauto
    have eY : A.filter (fun s => y ∈ s) = N.σ.filter (fun s => p ∈ s ∧ y ∈ s) := by
      ext s; simp only [hA, Finset.mem_filter]; tauto
    have eXY : N.σ.filter (fun s => p ∈ s ∧ x ∈ s) ∩ N.σ.filter (fun s => p ∈ s ∧ y ∈ s) =
        N.σ.filter (fun s => (p ∈ s ∧ x ∈ s) ∧ y ∈ s) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
    have eN : A \ (A.filter (fun s => x ∈ s) ∪ A.filter (fun s => y ∈ s)) =
        N.σ.filter (fun s => (p ∈ s ∧ ¬ x ∈ s) ∧ ¬ y ∈ s) := by
      ext s; simp only [hA, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]; tauto
    have hU := Finset.card_union_add_card_inter (A.filter (fun s => x ∈ s)) (A.filter (fun s => y ∈ s))
    have hsub : A.filter (fun s => x ∈ s) ∪ A.filter (fun s => y ∈ s) ⊆ A :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hD := Finset.card_sdiff_of_subset hsub
    rw [eX, eY, eXY, hpx, hpy, hpxy] at hU
    rw [eX, eY] at hD
    rw [← eN, eX, eY, hD, hfp]; omega
  -- a face at p avoiding x and y survives in Y₁
  obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp (by omega : 0 < (N.σ.filter (fun s => (p ∈ s ∧ ¬ x ∈ s) ∧ ¬ y ∈ s)).card)
  rw [Finset.mem_filter] at hs₀
  obtain ⟨hs₀σ, ⟨hps₀, hxs₀⟩, hys₀⟩ := hs₀
  have hY1s₀ : Y₁ s₀ ≠ 0 := by
    rw [hY1def, Finsupp.add_apply, Finsupp.sub_apply, nbhd_apply, if_neg hxs₀, cone_apply, if_neg hys₀]
    simpa using Net.chain_ne_zero hN hs₀σ
  obtain ⟨b', hb'⟩ : ∃ b', b' ∈ vert (lk p Y₁) := by
    have h3 := hN.sphere.pure s₀ hs₀σ
    have he : (s₀.erase p).card = 2 := by rw [Finset.card_erase_of_mem hps₀, h3]
    obtain ⟨b', hb'⟩ := Finset.card_pos.mp (by omega : 0 < (s₀.erase p).card)
    refine ⟨b', mem_vert.mpr ⟨s₀.erase p, ?_, hb'⟩⟩
    rw [Finsupp.mem_support_iff, lk_apply, if_neg (Finset.notMem_erase p s₀), Finset.insert_erase hps₀]
    exact mul_ne_zero (sgn_ne_zero _ _) hY1s₀
  -- the degree of p after step 1 is at most 3
  have hdp : deg p Y₁ ≤ 3 := by
    have hsplit : nbhd p Y₁ = X.filter (fun s => p ∈ s ∧ ¬ x ∈ s) + cone y (nbhd p L) := by
      rw [hY1def, nbhd_add, nbhd_sub, nbhd_cone_of_ne hyp]
      congr 1; ext s; simp only [nbhd_apply, Finsupp.sub_apply, Finsupp.filter_apply]
      by_cases h1 : p ∈ s <;> by_cases h2 : x ∈ s <;> simp [h1, h2]
    have hA : nrm (X.filter (fun s => p ∈ s ∧ ¬ x ∈ s)) = 2 := by
      rw [Net.nrm_filter_chain hN]
      have e1 : N.σ.filter (fun s => p ∈ s ∧ ¬ x ∈ s) = N.σ.filter (fun s => p ∈ s) \ N.σ.filter (fun s => p ∈ s ∧ x ∈ s) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
      have e2 : N.σ.filter (fun s => p ∈ s ∧ x ∈ s) ⊆ N.σ.filter (fun s => p ∈ s) := by
        intro s; simp only [Finset.mem_filter]; tauto
      rw [e1, Finset.card_sdiff_of_subset e2, hfp, hpx]
    have hM : nrm (nbhd p L) = 2 := by
      rw [hLdef, ← lk_nbhd_of_ne hxp', nrm_lk, deg, nbhd_nbhd_eq_filter, Net.nrm_filter_chain hN, ← hpx]
      congr 1; ext s; simp [and_comm]
    have hyM : y ∈ vert (nbhd p L) := by
      refine mem_vert.mpr ⟨{p, y}, ?_, by simp⟩
      rw [Finsupp.mem_support_iff, nbhd_apply, if_pos (by simp)]
      obtain ⟨u, hu, hyu⟩ := mem_vert.mp hyL
      rw [hLdef, lk_apply, if_neg (by simp [hxp', hyx.symm])]
      have : insert x ({p, y} : Finset V) = {x, p, y} := rfl
      rw [this]; exact mul_ne_zero (sgn_ne_zero _ _) (Net.chain_ne_zero hN hty)
    have hc := nrm_cone_add_deg y (nbhd p L)
    have hd : deg y (nbhd p L) ≠ 0 := fun h => (deg_eq_zero_iff.mp h) hyM
    have := nrm_add_le (X.filter (fun s => p ∈ s ∧ ¬ x ∈ s)) (cone y (nbhd p L))
    rw [deg, hsplit]; omega
  -- step 2: flatten p in Y₁
  obtain ⟨hZ2, hn2⟩ := Zvol_flat_cone hY1 hP1 hb'
  set Y₂ := Y₁ - nbhd p Y₁ + cone b' (lk p Y₁) with hY2def
  have hY2 : bdry Y₂ = 0 := bdry_flat_cone hY1 p b'
  -- a vertex of degree 6 away from both stars
  have hlx : (linkVerts N.σ x).card = 4 := by rw [← hN.deg_eq_card_link hx, h4x]
  have hlp : (linkVerts N.σ p).card = 4 := by rw [← hN.deg_eq_card_link hp, h4p]
  have hmemL : ∀ {u v w : V}, {u, v, w} ∈ N.σ → v ≠ u → v ∈ linkVerts N.σ u := by
    intro u v w h hvu
    exact Finset.mem_erase.mpr ⟨hvu, mem_vertsOf.mpr ⟨_, Finset.mem_filter.mpr ⟨h, by simp⟩, by simp⟩⟩
  have hpLx : p ∈ linkVerts N.σ x := hmemL hty hxp'.symm
  have hxLp : x ∈ linkVerts N.σ p := hmemL (show {p, x, y} ∈ N.σ by rw [show ({p, x, y} : Finset V) = {x, p, y} by
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]; exact hty) hxp'
  have hyLx : y ∈ linkVerts N.σ x := hmemL (show {x, y, p} ∈ N.σ by rw [show ({x, y, p} : Finset V) = {x, p, y} by
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]; exact hty) hyx
  have hy2Lx : y₂ ∈ linkVerts N.σ x := hmemL (show {x, y₂, p} ∈ N.σ by rw [show ({x, y₂, p} : Finset V) = {x, p, y₂} by
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]; exact hty2) hy2x
  have hyLp : y ∈ linkVerts N.σ p := hmemL (show {p, y, x} ∈ N.σ by rw [show ({p, y, x} : Finset V) = {x, p, y} by
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]; exact hty) hyp
  have hy2Lp : y₂ ∈ linkVerts N.σ p := hmemL (show {p, y₂, x} ∈ N.σ by rw [show ({p, y₂, x} : Finset V) = {x, p, y₂} by
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]; exact hty2) hy2p
  set S := insert x (linkVerts N.σ x) ∪ insert p (linkVerts N.σ p) with hSdef
  have hBS : (N.verts.filter (fun v => N.deg v = 6) ∩ S).card ≤ 4 := by
    have hsub : N.verts.filter (fun v => N.deg v = 6) ∩ S ⊆
        ((linkVerts N.σ x).erase p ∪ (linkVerts N.σ p).erase x) := by
      intro v hv
      rw [Finset.mem_inter, Finset.mem_filter] at hv
      obtain ⟨⟨_, h6⟩, hvS⟩ := hv
      have hvx : v ≠ x := by rintro rfl; omega
      have hvp : v ≠ p := by rintro rfl; omega
      rw [hSdef, Finset.mem_union, Finset.mem_insert, Finset.mem_insert] at hvS
      rw [Finset.mem_union, Finset.mem_erase, Finset.mem_erase]
      rcases hvS with (h | h) | (h | h)
      · exact absurd h hvx
      · exact Or.inl ⟨hvp, h⟩
      · exact absurd h hvp
      · exact Or.inr ⟨hvx, h⟩
    have hinter : ({y, y₂} : Finset V) ⊆ (linkVerts N.σ x).erase p ∩ (linkVerts N.σ p).erase x := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rw [Finset.mem_inter, Finset.mem_erase, Finset.mem_erase]
      rcases hv with rfl | rfl
      · exact ⟨⟨hyp, hyLx⟩, ⟨hyx, hyLp⟩⟩
      · exact ⟨⟨hy2p, hy2Lx⟩, ⟨hy2x, hy2Lp⟩⟩
    have c1 := Finset.card_le_card hsub
    have c2 := Finset.card_union_add_card_inter ((linkVerts N.σ x).erase p) ((linkVerts N.σ p).erase x)
    have c3 := Finset.card_le_card hinter
    rw [Finset.card_pair hyy] at c3
    rw [Finset.card_erase_of_mem hpLx, hlx] at c2
    rw [Finset.card_erase_of_mem hxLp, hlp] at c2
    omega
  have hT : ({x, p} : Finset V) ⊆ N.verts := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl | rfl <;> assumption
  obtain ⟨w, hw, hw6, hwS⟩ := hN.exists_deg6_notMem hT (S := S) (by
    rw [Finset.sum_pair hxp', h4x, h4p]; omega)
  have hwx : w ∉ vert (nbhd x X) := fun h =>
    hwS (Finset.mem_union_left _ (Net.vert_nbhd_chain_subset hN x h))
  have hwp : w ∉ vert (nbhd p X) := fun h =>
    hwS (Finset.mem_union_right _ (Net.vert_nbhd_chain_subset hN p h))
  have hw1 : nbhd w Y₁ = nbhd w X := nbhd_flat_cone_of_notMem hwx hyL
  have hwp1 : w ∉ vert (nbhd p Y₁) := by
    intro h
    obtain ⟨s, hs, hws⟩ := mem_vert.mp h
    rw [Finsupp.mem_support_iff, nbhd_apply] at hs
    by_cases hps : p ∈ s
    · rw [if_pos hps, hY1def, Finsupp.add_apply, Finsupp.sub_apply] at hs
      by_cases h1 : X s = 0
      · by_cases h2 : nbhd x X s = 0
        · rw [h1, h2, sub_zero, zero_add] at hs
          have : w ∈ vert (cone y L) := mem_vert.mpr ⟨s, Finsupp.mem_support_iff.mpr hs, hws⟩
          rcases Finset.mem_insert.mp (vert_cone_subset y L this) with h3 | h3
          · exact hwx (h3 ▸ vert_lk_subset x X hyL)
          · exact hwx (vert_lk_subset x X h3)
        · exact hwx (mem_vert.mpr ⟨s, Finsupp.mem_support_iff.mpr h2, hws⟩)
      · refine hwp (mem_vert.mpr ⟨s, ?_, hws⟩)
        rw [Finsupp.mem_support_iff, nbhd_apply, if_pos hps]; exact h1
    · rw [if_neg hps] at hs; exact hs rfl
  have hw2 : nbhd w Y₂ = nbhd w X := by rw [hY2def, nbhd_flat_cone_of_notMem hwp1 hb', hw1]
  have hdw : deg w Y₂ = 6 := by rw [deg, hw2, ← deg, Net.deg_chain hN, hw6]
  have hc := Zvol_add_deg_le w hY2
  have hnX : nrm X = N.σ.card := Net.nrm_chain hN
  have h2 := two_mul_card_verts hN.sphere
  have hTv : tetvol N = Zvol X := rfl
  rw [shortfall, hTv]
  have : N.verts = vertsOf N.σ := rfl
  rw [this] at hV ⊢
  omega

/-! ## The star of a degree-4 vertex; the flattening; Lemma F -/

/-- the star of `x` is the four triangles `(x,y,p), (x,p,z), (x,z,q), (x,q,y)` (as a chain identity, so independent
of how the faces are stored), the five vertices distinct -/
def Star4 (N : Net V) (x y p z q : V) : Prop :=
  (x ≠ y ∧ x ≠ p ∧ x ≠ z ∧ x ≠ q ∧ y ≠ p ∧ y ≠ z ∧ y ≠ q ∧ p ≠ z ∧ p ≠ q ∧ z ≠ q) ∧
    nbhd x N.chain = ori x y p + ori x p z + ori x z q + ori x q y

/-- the flattening of `N` at `x` along the diagonal `yz`: the faces not at `x`, and `(y,p,z)`, `(y,z,q)` -/
def Net.flatAt (N : Net V) (x y p z q : V) : Net V :=
  ⟨N.faces.filter (fun f => x ∉ tri f) ∪ {(y, p, z), (y, z, q)}⟩

lemma finset_ne_of_mem {s t : Finset V} {a : V} (ha : a ∈ s) (hb : a ∉ t) : s ≠ t := fun h => hb (h ▸ ha)

lemma nbhd_finset_sum {ι : Type*} (x : V) (S : Finset ι) (F : ι → Chain V) :
    nbhd x (∑ i ∈ S, F i) = ∑ i ∈ S, nbhd x (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [nbhd_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, nbhd_add, ih]

lemma Net.nbhd_chain_eq (N : Net V) (x : V) :
    nbhd x N.chain = ∑ f ∈ N.faces.filter (fun f => x ∈ tri f), ori f.1 f.2.1 f.2.2 := by
  rw [Net.chain, nbhd_finset_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [nbhd_ori]
  simp only [tri, Finset.mem_insert, Finset.mem_singleton]

lemma Net.chain_sub_nbhd (N : Net V) (x : V) :
    N.chain - nbhd x N.chain = ∑ f ∈ N.faces.filter (fun f => x ∉ tri f), ori f.1 f.2.1 f.2.2 := by
  rw [Net.nbhd_chain_eq, Net.chain, ← Finset.sum_filter_add_sum_filter_not N.faces (fun f => x ∈ tri f)]
  abel

/-- the four triangles of a `Star4` are faces -/
lemma Star4.mem_σ {N : Net V} (hN : IsNet N) {x y p z q : V} (h : Star4 N x y p z q) :
    {x, y, p} ∈ N.σ ∧ {x, p, z} ∈ N.σ ∧ {x, z, q} ∈ N.σ ∧ {x, q, y} ∈ N.σ := by
  obtain ⟨⟨hxy, hxp, hxz, hxq, hyp, hyz, hyq, hpz, hpq, hzq⟩, hS⟩ := h
  have key : ∀ s : Finset V, x ∈ s → N.chain s = (ori x y p + ori x p z + ori x z q + ori x q y) s := by
    intro s hs; rw [← hS, nbhd_apply, if_pos hs]
  have mem : ∀ s : Finset V, x ∈ s → N.chain s ≠ 0 → s ∈ N.σ := by
    intro s _ h0; rw [← Net.support_chain hN.distinct hN.inj]; exact Finsupp.mem_support_iff.mpr h0
  have nz : ∀ {a b c : V}, a ≠ b → a ≠ c → b ≠ c → ori a b c {a, b, c} ≠ 0 := by
    intro a b c h1 h2 h3 h0; have := natAbs_ori_apply h1 h2 h3; rw [h0] at this; exact absurd this (by decide)
  simp only [Finsupp.add_apply] at key
  have z0 : ∀ {a b c : V} {s : Finset V} (w : V), w ∈ s → w ≠ a → w ≠ b → w ≠ c → ori a b c s = 0 := by
    intro a b c s w hw ha hb hc
    exact ori_apply_of_ne (finset_ne_of_mem hw (by simp [ha, hb, hc]))
  refine ⟨mem _ (by simp) ?_, mem _ (by simp) ?_, mem _ (by simp) ?_, mem _ (by simp) ?_⟩
  · rw [key _ (by simp), z0 (a := x) (b := p) (c := z) y (by simp) hxy.symm hyp hyz,
      z0 (a := x) (b := z) (c := q) y (by simp) hxy.symm hyz hyq,
      z0 (a := x) (b := q) (c := y) p (by simp) hxp.symm hpq hyp.symm]
    simpa using nz hxy hxp hyp
  · rw [key _ (by simp), z0 (a := x) (b := y) (c := p) z (by simp) hxz.symm hyz.symm hpz.symm,
      z0 (a := x) (b := z) (c := q) p (by simp) hxp.symm hpz hpq,
      z0 (a := x) (b := q) (c := y) p (by simp) hxp.symm hpq hyp.symm]
    simpa using nz hxp hxz hpz
  · rw [key _ (by simp), z0 (a := x) (b := y) (c := p) q (by simp) hxq.symm hyq.symm hpq.symm,
      z0 (a := x) (b := p) (c := z) q (by simp) hxq.symm hpq.symm hzq.symm,
      z0 (a := x) (b := q) (c := y) z (by simp) hxz.symm hzq hyz.symm]
    simpa using nz hxz hxq hzq
  · rw [key _ (by simp), z0 (a := x) (b := y) (c := p) q (by simp) hxq.symm hyq.symm hpq.symm,
      z0 (a := x) (b := p) (c := z) y (by simp) hxy.symm hyp hyz,
      z0 (a := x) (b := z) (c := q) y (by simp) hxy.symm hyz hyq]
    simpa using nz hxq hxy hyq.symm

/-- if a flattening is a net, its chain is the chain-level flattening -/
theorem Net.chain_flatAt {N : Net V} (hN : IsNet N) {x y p z q : V} (h : Star4 N x y p z q)
    (hF : IsNet (N.flatAt x y p z q)) :
    (N.flatAt x y p z q).chain = N.chain - nbhd x N.chain + ori y p z + ori y z q := by
  classical
  obtain ⟨m1, m2, m3, m4⟩ := Star4.mem_σ hN h
  obtain ⟨⟨hxy, hxp, hxz, hxq, hyp, hyz, hyq, hpz, hpq, hzq⟩, _⟩ := h
  set R := N.faces.filter (fun f => x ∉ tri f) with hR
  -- a kept face cannot be a new triangle: the edge yp (resp. zq) would lie on one triangle only
  have only_one : ∀ {a b c : V}, {x, a, b} ∈ N.σ → x ∉ ({a, b, c} : Finset V) → a ≠ b →
      c ∉ ({x, a, b} : Finset V) → (∃ f ∈ R, tri f = {a, b, c}) →
      (∀ g ∈ ({(y, p, z), (y, z, q)} : Finset (V × V × V)), a ∈ tri g → b ∈ tri g → tri g = {a, b, c}) → False := by
    intro a b c hxab hx hab hc ⟨f, hfR, hf⟩ hnew
    rw [hR, Finset.mem_filter] at hfR
    have habc : ({a, b, c} : Finset V) ∈ N.σ := hf ▸ Finset.mem_image_of_mem tri hfR.1
    have he : ({a, b} : Finset V) ∈ edgesOf N.σ :=
      mem_edgesOf.mpr ⟨_, habc, by intro v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
        Finset.card_pair hab⟩
    have h2 := hN.sphere.closed _ he
    -- in N the two triangles on ab are xab and abc
    have hxab_ne : ({x, a, b} : Finset V) ≠ {a, b, c} := finset_ne_of_mem (by simp) hx
    have hN2 : N.σ.filter (fun f => ({a, b} : Finset V) ⊆ f) = {{x, a, b}, {a, b, c}} := by
      apply Finset.eq_of_subset_of_card_le
      · intro s hs
        rw [Finset.mem_filter] at hs
        by_contra hno
        have hsub : ({{x, a, b}, {a, b, c}, s} : Finset (Finset V)) ⊆ N.σ.filter (fun f => ({a, b} : Finset V) ⊆ f) := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rw [Finset.mem_filter]
          rcases ht with rfl | rfl | rfl
          · exact ⟨hxab, by intro v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
          · exact ⟨habc, by intro v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
          · exact hs
        have := Finset.card_le_card hsub
        rw [edgeDeg] at h2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hno
        rw [Finset.card_insert_of_notMem (by simp [hxab_ne, Ne.symm hno.1]),
          Finset.card_pair (Ne.symm hno.2)] at this
        omega
      · rw [Finset.card_pair hxab_ne]; rw [edgeDeg] at h2; omega
    -- in the flattening only abc
    have he' : ({a, b} : Finset V) ∈ edgesOf (N.flatAt x y p z q).σ := by
      refine mem_edgesOf.mpr ⟨{a, b, c}, ?_, by intro v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
        Finset.card_pair hab⟩
      rw [Net.σ, Net.flatAt, Finset.mem_image]
      exact ⟨f, Finset.mem_union_left _ (by rw [Finset.mem_filter]; exact hfR), hf⟩
    have h2' := hF.sphere.closed _ he'
    rw [edgeDeg] at h2'
    have hsub : (N.flatAt x y p z q).σ.filter (fun f => ({a, b} : Finset V) ⊆ f) ⊆ {{a, b, c}} := by
      intro s hs
      rw [Finset.mem_filter, Net.σ, Net.flatAt, Finset.mem_image] at hs
      obtain ⟨⟨g, hg, rfl⟩, hsub⟩ := hs
      have ha : a ∈ tri g := hsub (by simp)
      have hb : b ∈ tri g := hsub (by simp)
      rw [Finset.mem_union, Finset.mem_filter] at hg
      rcases hg with ⟨hgN, hxg⟩ | hg
      · have : tri g ∈ N.σ.filter (fun f => ({a, b} : Finset V) ⊆ f) :=
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem tri hgN, hsub⟩
        rw [hN2, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h
        · exact absurd (h ▸ (by simp : x ∈ ({x, a, b} : Finset V))) hxg
        · exact Finset.mem_singleton.mpr h
      · exact Finset.mem_singleton.mpr (hnew g hg ha hb)
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    omega
  have hn1 : (y, p, z) ∉ R := by
    intro hm
    refine only_one (a := y) (b := p) (c := z) (by
        rw [show ({x, y, p} : Finset V) = {x, y, p} from rfl]; exact m1)
      (by simp [hxy, hxp, hxz]) hyp (by simp [hxz.symm, hyz.symm, hpz.symm]) ⟨_, hm, rfl⟩ ?_
    intro g hg ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · rfl
    · simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with h | h | h
      · exact absurd h hyp.symm
      · exact absurd h hpz
      · exact absurd h hpq
  have hn2 : (y, z, q) ∉ R := by
    intro hm
    have m3' : ({x, z, q} : Finset V) ∈ N.σ := m3
    refine only_one (a := z) (b := q) (c := y) m3' (by simp [hxy, hxz, hxq]) hzq
      (by simp [hxy.symm, hyz, hyq]) ⟨_, hm, (by
        simp only [tri]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)⟩ ?_
    intro g hg ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with h | h | h
      · exact absurd h hyq.symm
      · exact absurd h hpq.symm
      · exact absurd h hzq.symm
    · simp only [tri]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hdisj : Disjoint R {(y, p, z), (y, z, q)} := by
    rw [Finset.disjoint_right]; intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact hn1
    · exact hn2
  have hne : (y, p, z) ≠ (y, z, q) := by intro h; simp only [Prod.mk.injEq] at h; exact hpz h.2.1
  rw [Net.chain, Net.flatAt, Finset.sum_union hdisj, Finset.sum_pair hne, ← Net.chain_sub_nbhd]
  abel

/-- **Lemma F.** Flattening a vertex of degree 4 does not raise `g`. -/
theorem tetvol_le_flatAt {N : Net V} (hN : IsNet N) {x y p z q : V} (h : Star4 N x y p z q)
    (hF : IsNet (N.flatAt x y p z q)) : tetvol N ≤ 2 + tetvol (N.flatAt x y p z q) := by
  obtain ⟨⟨hxy, hxp, hxz, hxq, hyp, hyz, hyq, hpz, hpq, hzq⟩, hS⟩ := h
  have hZ := Zvol_deg4 hxy hxp hxz hxq hyp hyz hyq hpz hpq hzq hN.closed (Net.pure_chain hN) hS
  rw [tetvol, tetvol, Net.chain_flatAt hN ⟨⟨hxy, hxp, hxz, hxq, hyp, hyz, hyq, hpz, hpq, hzq⟩, hS⟩ hF, hZ,
    add_assoc (N.chain - nbhd x N.chain)]
  exact Nat.add_le_add_left (min_le_left _ _) 2

theorem shortfall_flatAt_le {N : Net V} (hN : IsNet N) {x y p z q : V} (h : Star4 N x y p z q)
    (hF : IsNet (N.flatAt x y p z q)) (hc : (N.flatAt x y p z q).verts.card + 1 = N.verts.card) :
    shortfall (N.flatAt x y p z q) ≤ shortfall N := by
  have := tetvol_le_flatAt hN h hF
  rw [shortfall, shortfall, ← hc]; push_cast; omega

/-! ## The star of a vertex of degree 4 is a 4-cycle -/

lemma tri132 (a b c : V) : ({a, b, c} : Finset V) = {a, c, b} := by rw [Finset.pair_comm]

/-- a face at `x` is `{x, u, v}` -/
lemma IsNet.face_eq {N : Net V} (hN : IsNet N) {t : Finset V} {x : V} (ht : t ∈ N.σ) (hx : x ∈ t) :
    ∃ u v, u ≠ x ∧ v ≠ x ∧ u ≠ v ∧ t = {x, u, v} := by
  have h3 := hN.sphere.pure t ht
  have h2 : (t.erase x).card = 2 := by rw [Finset.card_erase_of_mem hx, h3]
  obtain ⟨u, v, huv, he⟩ := Finset.card_eq_two.mp h2
  have hu : u ∈ t.erase x := by rw [he]; simp
  have hv : v ∈ t.erase x := by rw [he]; simp
  refine ⟨u, v, (Finset.mem_erase.mp hu).1, (Finset.mem_erase.mp hv).1, huv, ?_⟩
  rw [← Finset.insert_erase hx, he]

/-- the faces of a net at the edge `xy` of a face `{x, y, p}`: it and exactly one other, `{x, y, q}` -/
lemma IsNet.other_face {N : Net V} (hN : IsNet N) {x y p : V} (hxy : x ≠ y) (hpx : p ≠ x) (hpy : p ≠ y)
    (h : {x, y, p} ∈ N.σ) :
    ∃ q, q ≠ x ∧ q ≠ y ∧ q ≠ p ∧ {x, y, q} ∈ N.σ ∧
      ∀ t ∈ N.σ, x ∈ t → y ∈ t → t = {x, y, p} ∨ t = {x, y, q} := by
  obtain ⟨y₁, y₂, h12, h1x, h1y, h2x, h2y, m1, m2, hc⟩ := hN.two_faces ⟨hxy, _, h, by simp, by simp⟩
  have hne : ({x, y, y₁} : Finset V) ≠ {x, y, y₂} :=
    finset_ne_of_mem (a := y₁) (by simp) (by simp [h1x, h1y, h12])
  have hall : ∀ t ∈ N.σ, x ∈ t → y ∈ t → t = {x, y, y₁} ∨ t = {x, y, y₂} := by
    intro t ht hxt hyt
    have hsub : N.σ.filter (fun s => x ∈ s ∧ y ∈ s) = {{x, y, y₁}, {x, y, y₂}} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rw [Finset.mem_filter]; rcases hs with rfl | rfl
        · exact ⟨m1, by simp, by simp⟩
        · exact ⟨m2, by simp, by simp⟩
      · exact le_of_eq (by rw [hc, Finset.card_pair hne])
    have : t ∈ N.σ.filter (fun s => x ∈ s ∧ y ∈ s) := Finset.mem_filter.mpr ⟨ht, hxt, hyt⟩
    rw [hsub] at this; simpa using this
  have key : ∀ {a b : V}, a ≠ x → a ≠ y → ({x, y, a} : Finset V) = {x, y, b} → a = b := by
    intro a b hax hay he
    have : a ∈ ({x, y, b} : Finset V) := he ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h
    · exact absurd h hax
    · exact absurd h hay
    · exact h
  rcases hall _ h (by simp) (by simp) with hp | hp
  · have := key hpx hpy hp; subst this
    exact ⟨y₂, h2x, h2y, Ne.symm h12, m2, fun t ht hxt hyt => hall t ht hxt hyt⟩
  · have := key hpx hpy hp; subst this
    exact ⟨y₁, h1x, h1y, h12, m1, fun t ht hxt hyt => (hall t ht hxt hyt).symm⟩

/-- the four triangles of a star are distinct -/
lemma star4_sets_ne {x y p z q : V} (hxy : x ≠ y) (hxp : x ≠ p) (hxz : x ≠ z) (hxq : x ≠ q) (hyp : y ≠ p)
    (hyz : y ≠ z) (hyq : y ≠ q) (hpz : p ≠ z) (hpq : p ≠ q) (hzq : z ≠ q) :
    ({x, y, p} : Finset V) ∉ ({{x, p, z}, {x, z, q}, {x, q, y}} : Finset (Finset V)) ∧
      ({x, p, z} : Finset V) ∉ ({{x, z, q}, {x, q, y}} : Finset (Finset V)) ∧
      ({x, z, q} : Finset V) ≠ {x, q, y} := by
  have n3 : ∀ {a b c d : V}, a ≠ b → a ≠ c → a ≠ d → a ∉ ({b, c, d} : Finset V) := by
    intro a b c d h1 h2 h3; simp [h1, h2, h3]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨⟨finset_ne_of_mem (a := y) (by simp) (n3 hxy.symm hyp hyz),
      finset_ne_of_mem (a := y) (by simp) (n3 hxy.symm hyz hyq),
      finset_ne_of_mem (a := p) (by simp) (n3 hxp.symm hpq hyp.symm)⟩,
    ⟨finset_ne_of_mem (a := p) (by simp) (n3 hxp.symm hpz hpq),
      finset_ne_of_mem (a := p) (by simp) (n3 hxp.symm hpq hyp.symm)⟩,
    finset_ne_of_mem (a := z) (by simp) (n3 hxz.symm hzq hyz.symm)⟩

/-- the faces at a vertex of degree 4 form a 4-cycle `y p z q` around it -/
lemma IsNet.star4_faces {N : Net V} (hN : IsNet N) {x : V} (hx : x ∈ N.verts) (h4 : N.deg x = 4) :
    ∃ y p z q, (x ≠ y ∧ x ≠ p ∧ x ≠ z ∧ x ≠ q ∧ y ≠ p ∧ y ≠ z ∧ y ≠ q ∧ p ≠ z ∧ p ≠ q ∧ z ≠ q) ∧
      N.σ.filter (x ∈ ·) = {{x, y, p}, {x, p, z}, {x, z, q}, {x, q, y}} := by
  set L := linkVerts N.σ x with hLdef
  have hL : L.card = 4 := by rw [hLdef, ← hN.deg_eq_card_link hx, h4]
  have hF : (N.σ.filter (x ∈ ·)).card = 4 := h4
  have lv : ∀ {t : Finset V}, t ∈ N.σ → x ∈ t → ∀ {v : V}, v ∈ t → v ≠ x → v ∈ L := by
    intro t ht hxt v hv hvx
    exact Finset.mem_erase.mpr ⟨hvx, mem_vertsOf.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hxt⟩, hv⟩⟩
  have five : ∀ {a b c d e : V}, a ∈ L → b ∈ L → c ∈ L → d ∈ L → e ∈ L → a ≠ b → a ≠ c → a ≠ d → a ≠ e →
      b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e → False := by
    intro a b c d e ha hb hc hd he hab hac had hae hbc hbd hbe hcd hce hde
    have hsub : ({a, b, c, d, e} : Finset V) ⊆ L := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hae]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe]), Finset.card_insert_of_notMem (by simp [hcd, hce]),
      Finset.card_pair hde] at this
    omega
  obtain ⟨t0, ht0⟩ := Finset.card_pos.mp (by omega : 0 < (N.σ.filter (x ∈ ·)).card)
  rw [Finset.mem_filter] at ht0
  obtain ⟨y, p, hyx, hpx, hyp, rfl⟩ := hN.face_eq ht0.1 ht0.2
  have mA : ({x, y, p} : Finset V) ∈ N.σ := ht0.1
  obtain ⟨q, hqx, hqy, hqp, mB, fB⟩ := hN.other_face hyx.symm hpx hyp.symm mA
  obtain ⟨z, hzx, hzp, hzy, mC, fC⟩ := hN.other_face hpx.symm hyx hyp (by rw [tri132]; exact mA)
  obtain ⟨w, hwx, hwq, hwy, mD, fD⟩ := hN.other_face hqx.symm hyx hqy.symm (by rw [tri132]; exact mB)
  have yL : y ∈ L := lv mA (by simp) (by simp) hyx
  have pL : p ∈ L := lv mA (by simp) (by simp) hpx
  have qL : q ∈ L := lv mB (by simp) (by simp) hqx
  have zL : z ∈ L := lv mC (by simp) (by simp) hzx
  have wL : w ∈ L := lv mD (by simp) (by simp) hwx
  have m3 : ∀ {a b c d : V}, a ∈ ({b, c, d} : Finset V) → a ≠ b → a ≠ c → a = d := by
    intro a b c d h h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · exact absurd h h1
    · exact absurd h h2
    · exact h
  have n3 : ∀ {a b c d : V}, a ≠ b → a ≠ c → a ≠ d → a ∉ ({b, c, d} : Finset V) := by
    intro a b c d h1 h2 h3; simp [h1, h2, h3]
  -- z ≠ q: otherwise the faces at x would be only xyp, xyq, xpq
  have hzq : z ≠ q := by
    intro hzq
    have hwp : w = p := by
      rcases fD _ mC (by simp) (by rw [hzq]; simp) with h | h
      · have : p ∈ ({x, q, y} : Finset V) := by rw [← h]; simp
        exact absurd this (n3 hpx (Ne.symm hqp) hyp.symm)
      · have : w ∈ ({x, p, z} : Finset V) := by rw [h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h1 | h1 | h1
        · exact absurd h1 hwx
        · exact h1
        · exact absurd (h1.trans hzq) hwq
    have known : ∀ t ∈ N.σ, x ∈ t → t ≠ {x, y, p} → t ≠ {x, y, q} → t ≠ {x, p, z} →
        y ∉ t ∧ p ∉ t ∧ q ∉ t := by
      intro t ht hxt h1 h2 h3
      refine ⟨fun hy => ?_, fun hp => ?_, fun hq => ?_⟩
      · rcases fB t ht hxt hy with h | h
        · exact h1 h
        · exact h2 h
      · rcases fC t ht hxt hp with h | h
        · exact h1 (h.trans (tri132 x p y))
        · exact h3 h
      · rcases fD t ht hxt hq with h | h
        · exact h2 (h.trans (tri132 x q y))
        · apply h3; rw [h, hwp, ← hzq]; exact tri132 x z p
    have hsub : N.σ.filter (x ∈ ·) ⊆ {{x, y, p}, {x, y, q}, {x, p, z}} := by
      intro t ht
      rw [Finset.mem_filter] at ht
      by_contra hno
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hno
      obtain ⟨hy, hp, hq⟩ := known t ht.1 ht.2 hno.1 hno.2.1 hno.2.2
      obtain ⟨u, v, hux, hvx, huv, rfl⟩ := hN.face_eq ht.1 ht.2
      have uL := lv ht.1 ht.2 (v := u) (by simp) hux
      have vL := lv ht.1 ht.2 (v := v) (by simp) hvx
      have hu : u ≠ y ∧ u ≠ p ∧ u ≠ q :=
        ⟨fun h => hy (by rw [← h]; simp), fun h => hp (by rw [← h]; simp), fun h => hq (by rw [← h]; simp)⟩
      have hv : v ≠ y ∧ v ≠ p ∧ v ≠ q :=
        ⟨fun h => hy (by rw [← h]; simp), fun h => hp (by rw [← h]; simp), fun h => hq (by rw [← h]; simp)⟩
      exact five yL pL qL uL vL hyp (Ne.symm hqy) (Ne.symm hu.1) (Ne.symm hv.1) (Ne.symm hqp) (Ne.symm hu.2.1)
        (Ne.symm hv.2.1) (Ne.symm hu.2.2) (Ne.symm hv.2.2) huv
    have := Finset.card_le_card hsub
    have h3 : ({{x, y, p}, {x, y, q}, {x, p, z}} : Finset (Finset V)).card ≤ 3 := Finset.card_le_three
    omega
  have hwp : w ≠ p := by
    intro hwp
    rcases fC _ mD (by simp) (by rw [hwp]; simp) with h | h
    · exact n3 hqx hqp hqy (by rw [← h]; simp)
    · exact n3 hqx hqp (Ne.symm hzq) (by rw [← h]; simp)
  have hwz : w = z := by
    by_contra hwz
    exact five yL pL qL zL wL hyp (Ne.symm hqy) (Ne.symm hzy) (Ne.symm hwy) (Ne.symm hqp) (Ne.symm hzp)
      (Ne.symm hwp) (Ne.symm hzq) (Ne.symm hwq) (Ne.symm hwz)
  rw [hwz] at mD
  obtain ⟨e1, e2, e3⟩ := star4_sets_ne (x := x) hyx.symm hpx.symm hzx.symm hqx.symm hyp hzy.symm hqy.symm hzp.symm
    hqp.symm hzq
  refine ⟨y, p, z, q, ⟨hyx.symm, hpx.symm, hzx.symm, hqx.symm, hyp, hzy.symm, hqy.symm, hzp.symm, hqp.symm, hzq⟩, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rw [Finset.mem_filter]
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨mA, by simp⟩
    · exact ⟨mC, by simp⟩
    · exact ⟨by rw [tri132]; exact mD, by simp⟩
    · exact ⟨by rw [tri132]; exact mB, by simp⟩
  · have hc4 : ({{x, y, p}, {x, p, z}, {x, z, q}, {x, q, y}} : Finset (Finset V)).card = 4 := by
      rw [Finset.card_insert_of_notMem e1, Finset.card_insert_of_notMem e2, Finset.card_pair e3]
    omega

/-- `single {a,b,c} k` is a multiple of `ori a b c` with the same absolute coefficient -/
lemma single_eq_smul_ori {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (k : ℤ) :
    ∃ e : ℤ, e.natAbs = k.natAbs ∧ Finsupp.single ({a, b, c} : Finset V) k = e • ori a b c := by
  obtain ⟨u, hu1, hori⟩ : ∃ u : ℤ, u.natAbs = 1 ∧ ori a b c = Finsupp.single {a, b, c} u :=
    ⟨_, natAbs_ori_apply hab hac hbc, ori_eq_single a b c⟩
  refine ⟨k * u, by rw [Int.natAbs_mul, hu1, mul_one], ?_⟩
  rw [hori, Finsupp.smul_single, smul_eq_mul, mul_assoc]
  rcases Int.natAbs_eq u with h | h <;> rw [hu1] at h <;> rw [h] <;> simp

/-- **The star of a vertex of degree 4.** -/
theorem IsNet.exists_star4 {N : Net V} (hN : IsNet N) {x : V} (hx : x ∈ N.verts) (h4 : N.deg x = 4) :
    ∃ y p z q, Star4 N x y p z q := by
  obtain ⟨y, p, z, q, hd, hF⟩ := hN.star4_faces hx h4
  obtain ⟨hxy, hxp, hxz, hxq, hyp, hyz, hyq, hpz, hpq, hzq⟩ := hd
  obtain ⟨e1, e2, e3⟩ := star4_sets_ne hxy hxp hxz hxq hyp hyz hyq hpz hpq hzq
  have mem : ∀ s ∈ ({{x, y, p}, {x, p, z}, {x, z, q}, {x, q, y}} : Finset (Finset V)), s ∈ N.σ ∧ x ∈ s :=
    fun s hs => by rw [← hF] at hs; exact Finset.mem_filter.mp hs
  have hsupp : (nbhd x N.chain).support ⊆ {{x, y, p}, {x, p, z}, {x, z, q}, {x, q, y}} := by
    intro s hs
    rw [← hF, Finset.mem_filter]
    have h1 := Finsupp.mem_support_iff.mp hs
    rw [nbhd_apply] at h1
    split_ifs at h1 with hxs
    · exact ⟨by rw [← Net.support_chain hN.distinct hN.inj]; exact Finsupp.mem_support_iff.mpr h1, hxs⟩
    · exact absurd rfl h1
  have hexp : nbhd x N.chain = ∑ s ∈ ({{x, y, p}, {x, p, z}, {x, z, q}, {x, q, y}} : Finset (Finset V)),
      Finsupp.single s (N.chain s) := by
    conv_lhs => rw [← Finsupp.sum_single (nbhd x N.chain)]
    rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ => Finsupp.single_zero _)]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [nbhd_apply, if_pos (mem s hs).2]
  have n1 : ∀ s ∈ ({{x, y, p}, {x, p, z}, {x, z, q}, {x, q, y}} : Finset (Finset V)), (N.chain s).natAbs = 1 :=
    fun s hs => Net.natAbs_chain_of_mem hN (mem s hs).1
  obtain ⟨α, hα, eA⟩ := single_eq_smul_ori hxy hxp hyp (N.chain {x, y, p})
  obtain ⟨β, hβ, eB⟩ := single_eq_smul_ori hxp hxz hpz (N.chain {x, p, z})
  obtain ⟨γ, hγ, eC⟩ := single_eq_smul_ori hxz hxq hzq (N.chain {x, z, q})
  obtain ⟨δ, hδ, eD⟩ := single_eq_smul_ori hxq hxy (Ne.symm hyq) (N.chain {x, q, y})
  rw [n1 _ (by simp)] at hα hβ hγ hδ
  have hN4 : nbhd x N.chain = α • ori x y p + β • ori x p z + γ • ori x z q + δ • ori x q y := by
    rw [hexp, Finset.sum_insert e1, Finset.sum_insert e2, Finset.sum_pair e3, eA, eB, eC, eD]; abel
  -- the link of x is closed, which forces the four signs to agree
  have hlk : bdry (lk x N.chain) = 0 := bdry_lk_eq_zero hN.closed x
  rw [← lk_nbhd_self, hN4] at hlk
  simp only [map_add, map_smul, lk_ori_self hxy hxp, lk_ori_self hxp hxz, lk_ori_self hxz hxq,
    lk_ori_self hxq hxy, bdry_edg] at hlk
  have ey := DFunLike.congr_fun hlk {y}
  have ep := DFunLike.congr_fun hlk {p}
  have ez := DFunLike.congr_fun hlk {z}
  simp [Finsupp.single_apply, Finset.singleton_inj, hyp, hyz, hyq, hpz, hpq, hzq, hyp.symm, hyz.symm, hyq.symm,
    hpz.symm, hpq.symm, hzq.symm] at ey ep ez
  rcases Int.natAbs_eq α with h | h <;> rw [hα] at h
  · refine ⟨y, p, z, q, ⟨hxy, hxp, hxz, hxq, hyp, hyz, hyq, hpz, hpq, hzq⟩, ?_⟩
    have hb : β = 1 := by omega
    have hc : γ = 1 := by omega
    have hd : δ = 1 := by omega
    rw [hN4, h, hb, hc, hd]; simp
  · refine ⟨y, q, z, p, ⟨hxy, hxq, hxz, hxp, hyq, hyz, hyp, Ne.symm hzq, hpq.symm, hpz.symm⟩, ?_⟩
    have hb : β = -1 := by omega
    have hc : γ = -1 := by omega
    have hd : δ = -1 := by omega
    rw [hN4, h, hb, hc, hd, ori_swap23 x q y, ori_swap23 x z q, ori_swap23 x p z, ori_swap23 x y p]
    simp only [Nat.cast_one, neg_smul, one_smul]; abel

/-! ## Lemma P: a free diagonal -/

/-- **Lemma P (free diagonal).** At a vertex of degree 4 with star `y p z q`, the diagonals `yz` and `pq` are not
both edges (else the cut along the non-face triangle `xyz` would put `p` and `q` on opposite sides). -/
theorem Star4.free_diag {N : Net V} (hN : IsNet N) {x y p z q : V} (h : Star4 N x y p z q) :
    ¬ N.Adj y z ∨ ¬ N.Adj p q := by
  classical
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  obtain ⟨hyz', hpq'⟩ := hc
  obtain ⟨m1, m2, m3, m4⟩ := Star4.mem_σ hN h
  obtain ⟨⟨hxy, hxp, hxz, hxq, hyp, hyz, hyq, hpz, hpq, hzq⟩, _⟩ := h
  have hσ := hN.sphere
  have m4' : ({x, y, q} : Finset V) ∈ N.σ := by rw [tri132]; exact m4
  obtain ⟨q', hq'x, hq'y, hq'p, mq', fq'⟩ := hN.other_face hxy hxp.symm hyp.symm m1
  have hqq' : ({x, y, q} : Finset V) = {x, y, q'} := by
    rcases fq' _ m4' (by simp) (by simp) with h1 | h1
    · exact absurd (show q ∈ ({x, y, p} : Finset V) by rw [← h1]; simp) (by simp [hxq.symm, hyq.symm, hpq.symm])
    · exact h1
  have huniq : ∀ f ∈ N.σ, ({x, y} : Finset V) ⊆ f → f = {x, y, p} ∨ f = {x, q, y} := by
    intro f hf hsub
    rcases fq' f hf (hsub (by simp)) (hsub (by simp)) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by rw [h1, ← hqq', tri132])
  -- the cut along γ = xyz
  have hγ3 : ({x, y, z} : Finset V).card = 3 := Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have hγe : ({x, y, z} : Finset V).powersetCard 2 ⊆ edgesOf N.σ := by
    intro e he
    rw [Finset.mem_powersetCard] at he
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he.2
    have ha : a ∈ ({x, y, z} : Finset V) := he.1 (by simp)
    have hb : b ∈ ({x, y, z} : Finset V) := he.1 (by simp)
    suffices hh : ∃ t ∈ N.σ, a ∈ t ∧ b ∈ t by
      obtain ⟨t, ht, hat, hbt⟩ := hh
      refine mem_edgesOf.mpr ⟨t, ht, ?_, Finset.card_pair hab⟩
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption
    obtain ⟨_, t, ht, hyt, hzt⟩ := hyz'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hab
      | (refine ⟨_, m1, ?_, ?_⟩ <;> simp <;> done)
      | (refine ⟨_, m2, ?_, ?_⟩ <;> simp <;> done)
      | exact ⟨t, ht, hyt, hzt⟩
      | exact ⟨t, ht, hzt, hyt⟩
  have hγσ : ({x, y, z} : Finset V) ∉ N.σ := by
    intro hm
    rcases huniq _ hm (by intro v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) with h1 | h1
    · exact absurd (show z ∈ ({x, y, p} : Finset V) by rw [← h1]; simp) (by simp [hxz.symm, hyz.symm, hpz.symm])
    · exact absurd (show z ∈ ({x, q, y} : Finset V) by rw [← h1]; simp) (by simp [hxz.symm, hzq, hyz.symm])
  obtain ⟨W, hW⟩ := exists_cut hσ hγ3 hγe
  have hpγ : p ∉ ({x, y, z} : Finset V) := by simp [hxp.symm, hyp.symm, hpz]
  have hqγ : q ∉ ({x, y, z} : Finset V) := by simp [hxq.symm, hyq.symm, hzq.symm]
  obtain ⟨_, t, ht, hpt, hqt⟩ := hpq'
  have e1 : W ⟨{x, y, p}, m1⟩ = W ⟨t, ht⟩ :=
    W_const_at hσ hW hpγ (f := ⟨{x, y, p}, m1⟩) (g := ⟨t, ht⟩) (show p ∈ ({x, y, p} : Finset V) by simp) hpt
  have e2 : W ⟨{x, q, y}, m4⟩ = W ⟨t, ht⟩ :=
    W_const_at hσ hW hqγ (f := ⟨{x, q, y}, m4⟩) (g := ⟨t, ht⟩) (show q ∈ ({x, q, y} : Finset V) by simp) hqt
  have hexy : ({x, y} : Finset V) ∈ edgesOf N.σ :=
    mem_edgesOf.mpr ⟨_, m1, by intro v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
      Finset.card_pair hxy⟩
  have hne : ({x, y, p} : Finset V) ≠ {x, q, y} :=
    finset_ne_of_mem (a := p) (by simp) (by simp [hxp.symm, hpq, hyp.symm])
  have hpar := edge_cut_parity hW hexy m1 m4 hne
    (by intro v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    (by intro v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) huniq
  rw [if_pos (by intro v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto), e1, e2] at hpar
  have c2 : ∀ a : ZMod 2, a + a ≠ 1 := by decide
  exact c2 _ hpar

/-! ## Lemma P: the flattening at a free diagonal is a net -/

/-- a 3-subset of a 4-set omits one element -/
lemma sub4 {a b c d : V} {s : Finset V} (hs : s ⊆ {a, b, c, d}) (h3 : s.card = 3)
    (h4 : ({a, b, c, d} : Finset V).card = 4) :
    s = {b, c, d} ∨ s = {a, c, d} ∨ s = {a, b, d} ∨ s = {a, b, c} := by
  obtain ⟨w, hw, hws⟩ : ∃ w ∈ ({a, b, c, d} : Finset V), w ∉ s := by
    by_contra hno; push_neg at hno
    have := Finset.card_le_card (show ({a, b, c, d} : Finset V) ⊆ s from hno); omega
  have sub : ∀ T : Finset V, (∀ v ∈ ({a, b, c, d} : Finset V), v ≠ w → v ∈ T) → T.card ≤ 3 → s = T := by
    intro T hT hT3
    apply Finset.eq_of_subset_of_card_le _ (by omega)
    intro v hv; exact hT v (hs hv) (fun h => hws (h ▸ hv))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · left; apply sub _ _ Finset.card_le_three; intro v hv hvw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢; tauto
  · right; left; apply sub _ _ Finset.card_le_three; intro v hv hvw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢; tauto
  · right; right; left; apply sub _ _ Finset.card_le_three; intro v hv hvw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢; tauto
  · right; right; right; apply sub _ _ Finset.card_le_three; intro v hv hvw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢; tauto

/-- the cone from `y` over the faces of a closed chain not at `y` fills it -/
lemma bdry_cone_off {X : Chain V} (hX : bdry X = 0) (y : V) : bdry (cone y (X - nbhd y X)) = X := by
  have hL : bdry (lk y X) = 0 := bdry_lk_eq_zero hX y
  have hN : bdry (nbhd y X) = lk y X := by
    rw [← cone_lk, bdry_cone, hL, map_zero, sub_zero]
  rw [bdry_cone, map_sub, hX, hN, zero_sub, map_neg, cone_lk]; abel

/-- **The flip.** At a vertex `x` of degree 4 with star `y p z q` and `yz` not an edge, replacing the faces
`xyp, xpz` by `xyz, ypz` gives a 2-sphere (Taut's flip theorem, for the filling by the cone from `y` and its
tetrahedron `xypz`). -/
theorem isSphere2_flip {N : Net V} (hN : IsNet N) {x y p z q : V} (h : Star4 N x y p z q) (hyz : ¬ N.Adj y z) :
    IsSphere2 ((N.σ \ {{x, y, p}, {x, p, z}}) ∪ {{x, y, z}, {y, p, z}}) := by
  classical
  obtain ⟨m1, m2, m3, m4⟩ := Star4.mem_σ hN h
  obtain ⟨⟨hxy, hxp, hxz, hxq, hyp, hyz', hyq, hpz, hpq, hzq⟩, _⟩ := h
  have hMX : bdry (cone y (N.chain - nbhd y N.chain)) = N.chain := bdry_cone_off hN.closed y
  have hsuppX : N.chain.support = N.σ := Net.support_chain hN.distinct hN.inj
  have hU : UnitOn (bdry (cone y (N.chain - nbhd y N.chain))) N.σ := by
    rw [hMX]; refine ⟨hsuppX, fun s hs => ?_⟩
    have := Net.natAbs_chain_of_mem hN hs
    rcases Int.natAbs_eq (N.chain s) with h1 | h1 <;> rw [this] at h1 <;> simp [h1]
  have noyz : ∀ s ∈ N.σ, y ∈ s → z ∈ s → False := fun s hs hy hz => hyz ⟨hyz', s, hs, hy, hz⟩
  have he4 : ({x, y, p, z} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxp, hxz]), Finset.card_insert_of_notMem (by simp [hyp, hyz']),
      Finset.card_pair hpz]
  have sub3 : ∀ {a b c : V}, a ∈ ({x, y, p, z} : Finset V) → b ∈ ({x, y, p, z} : Finset V) →
      c ∈ ({x, y, p, z} : Finset V) → ({a, b, c} : Finset V) ⊆ {x, y, p, z} := by
    intro a b c ha hb hc v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have c3 : ∀ {a b c : V}, a ≠ b → a ≠ c → b ≠ c → ({a, b, c} : Finset V).card = 3 :=
    fun h1 h2 h3 => Finset.card_eq_three.mpr ⟨_, _, _, h1, h2, h3, rfl⟩
  set M := cone y (N.chain - nbhd y N.chain) with hMdef
  have hshared : sharedFaces M {x, y, p, z} = {{x, y, p}, {x, p, z}} := by
    rw [sharedFaces, hMX, hsuppX]
    ext s
    simp only [tetFaces, Finset.mem_inter, Finset.mem_powersetCard, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hse, hs3⟩, hsσ⟩
      rcases sub4 hse hs3 he4 with rfl | rfl | rfl | rfl
      · exact (noyz _ hsσ (by simp) (by simp)).elim
      · right; rfl
      · exact (noyz _ hsσ (by simp) (by simp)).elim
      · left; rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨sub3 (by simp) (by simp) (by simp), c3 hxy hxp hyp⟩, m1⟩
      · exact ⟨⟨sub3 (by simp) (by simp) (by simp), c3 hxp hxz hpz⟩, m2⟩
  have hey : ({x, y, p, z} : Finset V) = insert y {x, p, z} := by
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hMT : ∀ {T : Finset V}, M T ≠ 0 → y ∈ T ∧ T.erase y ∈ N.σ ∧ y ∉ T.erase y := by
    intro T hT
    rw [hMdef, cone_apply] at hT
    split_ifs at hT with hyT
    · refine ⟨hyT, ?_, Finset.notMem_erase y T⟩
      have h2 : (N.chain - nbhd y N.chain) (T.erase y) ≠ 0 := fun h0 => hT (by rw [h0, mul_zero])
      rw [Finsupp.sub_apply, nbhd_apply, if_neg (Finset.notMem_erase y T), sub_zero] at h2
      rw [← hsuppX]; exact Finsupp.mem_support_iff.mpr h2
    · exact absurd rfl hT
  have hMe : M {x, y, p, z} ≠ 0 := by
    rw [hMdef, cone_apply, if_pos (by simp), hey, Finset.erase_insert (by simp [hxy.symm, hyp, hyz']), Finsupp.sub_apply,
      nbhd_apply, if_neg (by simp [hxy.symm, hyp, hyz']), sub_zero]
    exact mul_ne_zero (sgn_ne_zero _ _) (Net.chain_ne_zero hN m2)
  -- only the tetrahedron xypz of M has the shared faces
  have only : ∀ s ∈ ({{x, y, p}, {x, p, z}} : Finset (Finset V)), ∀ T, M T ≠ 0 → s ⊆ T → T = {x, y, p, z} := by
    intro s hs T hT hsT
    obtain ⟨hyT, hfσ, _⟩ := hMT hT
    have hT' : T = insert y (T.erase y) := (Finset.insert_erase hyT).symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · -- s = xyp: the face T.erase y contains x and p but not y, so it is xpz
      have hxf : x ∈ T.erase y := Finset.mem_erase.mpr ⟨hxy, hsT (by simp)⟩
      have hpf : p ∈ T.erase y := Finset.mem_erase.mpr ⟨hyp.symm, hsT (by simp)⟩
      obtain ⟨z', -, -, -, mz', fz'⟩ := hN.other_face hxp hxy.symm hyp (by rw [tri132]; exact m1)
      have hzz : ({x, p, z} : Finset V) = {x, p, z'} := by
        rcases fz' _ m2 (by simp) (by simp) with h1 | h1
        · exact absurd (show z ∈ ({x, p, y} : Finset V) by rw [← h1]; simp) (by simp [hxz.symm, hpz.symm, hyz'.symm])
        · exact h1
      rcases fz' _ hfσ hxf hpf with h1 | h1
      · exact absurd (show y ∈ T.erase y by rw [h1]; simp) (Finset.notMem_erase y T)
      · rw [hT', h1, ← hzz, ← hey]
    · -- s = xpz ⊆ T, y ∉ s: T.erase y = xpz
      have hsub : ({x, p, z} : Finset V) ⊆ T.erase y := by
        intro v hv
        refine Finset.mem_erase.mpr ⟨?_, hsT hv⟩
        rintro rfl; simp [hxy.symm, hyp, hyz'] at hv
      have h3 : (T.erase y).card = 3 := hN.sphere.pure _ hfσ
      have := Finset.eq_of_subset_of_card_le hsub (by rw [h3, c3 hxp hxz hpz])
      rw [hT', ← this, ← hey]
  have heli : EligibleTet M {x, y, p, z} := by
    refine ⟨he4, Finsupp.mem_support_iff.mpr hMe, by rw [hshared, Finset.card_pair (finset_ne_of_mem (a := y)
      (by simp) (by simp [hxy.symm, hyp, hyz']))], fun s hs => ?_⟩
    rw [hshared] at hs
    have hsplit : M = Finsupp.single {x, y, p, z} (M {x, y, p, z}) + (M - Finsupp.single {x, y, p, z} (M {x, y, p, z})) :=
      by abel
    rw [tetContribution]
    conv_lhs => rw [hsplit]
    rw [map_add, Finsupp.add_apply, add_eq_left, bdry_apply_eq_sum]
    refine Finset.sum_eq_zero fun T hT => ?_
    rw [Finsupp.mem_support_iff] at hT
    by_cases hg : bdryGen T s = 0
    · rw [hg, mul_zero]
    · exfalso
      obtain ⟨w, hw, hsw⟩ := exists_facet_of_bdryGen_ne_zero hg
      have hsT : s ⊆ T := hsw ▸ Finset.erase_subset w T
      by_cases hTe : T = {x, y, p, z}
      · apply hT; rw [hTe, Finsupp.sub_apply, Finsupp.single_eq_same, sub_self]
      · have hMT0 : M T ≠ 0 := by
          intro h0; apply hT; rw [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hTe), h0, sub_zero]
        exact hTe (only s hs T hMT0 hsT)
  have hexp : exposedFaces M {x, y, p, z} = {{x, y, z}, {y, p, z}} := by
    rw [exposedFaces, hshared]
    ext s
    simp only [tetFaces, Finset.mem_sdiff, Finset.mem_powersetCard, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hse, hs3⟩, hn⟩
      rcases sub4 hse hs3 he4 with rfl | rfl | rfl | rfl
      · right; rfl
      · exact absurd (Or.inr rfl) hn
      · left; rfl
      · exact absurd (Or.inl rfl) hn
    · rintro (rfl | rfl)
      · refine ⟨⟨sub3 (by simp) (by simp) (by simp), c3 hxy hxz hyz'⟩, ?_⟩
        rintro (h1 | h1)
        · exact absurd (show z ∈ ({x, y, p} : Finset V) by rw [← h1]; simp) (by simp [hxz.symm, hyz'.symm, hpz.symm])
        · exact absurd (show y ∈ ({x, p, z} : Finset V) by rw [← h1]; simp) (by simp [hxy.symm, hyp, hyz'])
      · refine ⟨⟨sub3 (by simp) (by simp) (by simp), c3 hyp hyz' hpz⟩, ?_⟩
        rintro (h1 | h1)
        · exact absurd (show z ∈ ({x, y, p} : Finset V) by rw [← h1]; simp) (by simp [hxz.symm, hyz'.symm, hpz.symm])
        · exact absurd (show y ∈ ({x, p, z} : Finset V) by rw [← h1]; simp) (by simp [hxy.symm, hyp, hyz'])
  have hf : ({x, y, z} : Finset V) ≠ {y, p, z} := finset_ne_of_mem (a := x) (by simp) (by simp [hxy, hxp, hxz])
  have hNoFlip : ¬ FlipEdgePresent N.σ {x, y, z} {y, p, z} := by
    intro hfl
    obtain ⟨t, ht, hsub, -⟩ := mem_edgesOf.mp hfl
    exact noyz t ht (hsub (by simp)) (hsub (by simp))
  have := isSphere2_flipBoundary_of_eligible hN.sphere hU heli hexp hf hNoFlip
  rwa [hshared, hexp] at this

/-- the faces at `x` are exactly the four of its star -/
lemma Star4.faces_at {N : Net V} (hN : IsNet N) {x y p z q : V} (h : Star4 N x y p z q) :
    N.σ.filter (x ∈ ·) = {{x, y, p}, {x, p, z}, {x, z, q}, {x, q, y}} := by
  obtain ⟨m1, m2, m3, m4⟩ := Star4.mem_σ hN h
  ext f
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hf, hxf⟩
    by_contra hno
    simp only [not_or] at hno
    have h0 := Net.chain_ne_zero hN hf
    have := DFunLike.congr_fun h.2 f
    rw [nbhd_apply, if_pos hxf, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      ori_apply_of_ne hno.1, ori_apply_of_ne hno.2.1, ori_apply_of_ne hno.2.2.1, ori_apply_of_ne hno.2.2.2] at this
    simp only [add_zero] at this
    exact h0 this
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨m1, by simp⟩
    · exact ⟨m2, by simp⟩
    · exact ⟨m3, by simp⟩
    · exact ⟨m4, by simp⟩

/-- the triangles of the flattening -/
lemma Net.flatAt_σ (N : Net V) (x y p z q : V) :
    (N.flatAt x y p z q).σ = N.σ.filter (x ∉ ·) ∪ {{y, p, z}, {y, z, q}} := by
  ext g
  rw [Net.σ, Finset.mem_image, Finset.mem_union, Finset.mem_filter, Net.σ, Finset.mem_image]
  simp only [Net.flatAt, Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨f, (⟨hf, hx⟩ | rfl | rfl), rfl⟩
    · exact Or.inl ⟨⟨f, hf, rfl⟩, hx⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (⟨⟨f, hf, rfl⟩, hx⟩ | rfl | rfl)
    · exact ⟨f, Or.inl ⟨hf, hx⟩, rfl⟩
    · exact ⟨(y, p, z), Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨(y, z, q), Or.inr (Or.inr rfl), rfl⟩

/-- the degree in the flattening: faces at `v` lost from the star, gained from the two new triangles -/
lemma flat_deg_add {N : Net V} (hN : IsNet N) {x y p z q : V} (h : Star4 N x y p z q) (hyz : ¬ N.Adj y z)
    (v : V) :
    (N.flatAt x y p z q).deg v +
        (({{x, y, p}, {x, p, z}, {x, z, q}, {x, q, y}} : Finset (Finset V)).filter (v ∈ ·)).card =
      N.deg v + (({{y, p, z}, {y, z, q}} : Finset (Finset V)).filter (v ∈ ·)).card := by
  classical
  have hyz' : y ≠ z := h.1.2.2.2.2.2.1
  have hdisj : Disjoint (N.σ.filter (x ∉ ·)) {{y, p, z}, {y, z, q}} := by
    rw [Finset.disjoint_right]; intro g hg hgσ
    rw [Finset.mem_filter] at hgσ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact hyz ⟨hyz', _, hgσ.1, by simp, by simp⟩
    · exact hyz ⟨hyz', _, hgσ.1, by simp, by simp⟩
  have hsplit : N.σ.filter (v ∈ ·) = (N.σ.filter (x ∉ ·)).filter (v ∈ ·) ∪ (N.σ.filter (x ∈ ·)).filter (v ∈ ·) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_union]; tauto
  have hd2 : Disjoint ((N.σ.filter (x ∉ ·)).filter (v ∈ ·)) ((N.σ.filter (x ∈ ·)).filter (v ∈ ·)) := by
    rw [Finset.disjoint_left]; intro s h1 h2
    simp only [Finset.mem_filter] at h1 h2; exact h1.1.2 h2.1.2
  have e1 : N.deg v = ((N.σ.filter (x ∉ ·)).filter (v ∈ ·)).card + ((N.σ.filter (x ∈ ·)).filter (v ∈ ·)).card := by
    rw [Net.deg, hsplit, Finset.card_union_of_disjoint hd2]
  have e2 : (N.flatAt x y p z q).deg v =
      ((N.σ.filter (x ∉ ·)).filter (v ∈ ·)).card + (({{y, p, z}, {y, z, q}} : Finset (Finset V)).filter (v ∈ ·)).card := by
    rw [Net.deg, Net.flatAt_σ, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  rw [e1, e2, ← Star4.faces_at hN h]; omega

/-- the counts of `flat_deg_add` -/
lemma star_counts {x y p z q : V} (hxy : x ≠ y) (hxp : x ≠ p) (hxz : x ≠ z) (hxq : x ≠ q) (hyp : y ≠ p)
    (hyz : y ≠ z) (hyq : y ≠ q) (hpz : p ≠ z) (hpq : p ≠ q) (hzq : z ≠ q) (v : V) :
    (({{y, p, z}, {y, z, q}} : Finset (Finset V)).filter (v ∈ ·)).card ≤
        (({{x, y, p}, {x, p, z}, {x, z, q}, {x, q, y}} : Finset (Finset V)).filter (v ∈ ·)).card ∧
      (v ≠ x → v ≠ p → v ≠ q → (({{x, y, p}, {x, p, z}, {x, z, q}, {x, q, y}} : Finset (Finset V)).filter (v ∈ ·)).card =
        (({{y, p, z}, {y, z, q}} : Finset (Finset V)).filter (v ∈ ·)).card) ∧
      (v = p ∨ v = q → (({{x, y, p}, {x, p, z}, {x, z, q}, {x, q, y}} : Finset (Finset V)).filter (v ∈ ·)).card =
        (({{y, p, z}, {y, z, q}} : Finset (Finset V)).filter (v ∈ ·)).card + 1) := by
  classical
  obtain ⟨e1, e2, e3⟩ := star4_sets_ne hxy hxp hxz hxq hyp hyz hyq hpz hpq hzq
  have hne : ({y, p, z} : Finset V) ≠ {y, z, q} := finset_ne_of_mem (a := p) (by simp) (by simp [hyp.symm, hpz, hpq])
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_insert e1, Finset.sum_insert e2, Finset.sum_pair e3,
    Finset.sum_pair hne]
  by_cases hvx : v = x
  · subst hvx; simp [hxy, hxp, hxz, hxq]
  by_cases hvy : v = y
  · subst hvy; simp [hxy.symm, hyp, hyz, hyq, hvx]
  by_cases hvp : v = p
  · subst hvp; simp [hxp.symm, hyp.symm, hpz, hpq]
  by_cases hvz : v = z
  · subst hvz; simp [hxz.symm, hyz.symm, hpz.symm, hzq]
  by_cases hvq : v = q
  · subst hvq; simp [hxq.symm, hyq.symm, hpq.symm, hzq.symm]
  simp [hvx, hvy, hvp, hvz, hvq]

/-- **Lemma P (the flattening is a sphere).** -/
theorem isSphere2_flatAt {N : Net V} (hN : IsNet N) {x y p z q : V} (h : Star4 N x y p z q) (hyz : ¬ N.Adj y z) :
    IsSphere2 (N.flatAt x y p z q).σ := by
  classical
  have hF := Star4.faces_at hN h
  have h1 := isSphere2_flip hN h hyz
  obtain ⟨m1, m2, m3, m4⟩ := Star4.mem_σ hN h
  obtain ⟨⟨hxy, hxp, hxz, hxq, hyp, hyz', hyq, hpz, hpq, hzq⟩, _⟩ := h
  have noyz : ∀ s ∈ N.σ, y ∈ s → z ∈ s → False := fun s hs hy hz => hyz ⟨hyz', s, hs, hy, hz⟩
  set σ1 := (N.σ \ {{x, y, p}, {x, p, z}}) ∪ {{x, y, z}, {y, p, z}} with hσ1
  have at1 : ∀ f ∈ σ1, x ∈ f → f = {x, y, z} ∨ f = {x, z, q} ∨ f = {x, q, y} := by
    intro f hf hxf
    rw [hσ1, Finset.mem_union, Finset.mem_sdiff] at hf
    rcases hf with ⟨hfσ, hn⟩ | hf
    · have : f ∈ N.σ.filter (x ∈ ·) := Finset.mem_filter.mpr ⟨hfσ, hxf⟩
      rw [hF] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this hn
      tauto
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · exact Or.inl rfl
      · exfalso; simp [hxy, hxp, hxz] at hxf
  have mxyz : ({x, y, z} : Finset V) ∈ σ1 := by rw [hσ1]; simp
  have kept : ∀ {f : Finset V}, f ∈ N.σ → q ∈ f → f ∈ σ1 := by
    intro f hf hqf
    rw [hσ1, Finset.mem_union, Finset.mem_sdiff]; left; refine ⟨hf, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · rw [h'] at hqf; simp [hxq.symm, hyq.symm, hpq.symm] at hqf
    · rw [h'] at hqf; simp [hxq.symm, hpq.symm, hzq.symm] at hqf
  have mxzq : ({x, z, q} : Finset V) ∈ σ1 := kept m3 (by simp)
  have mxqy : ({x, q, y} : Finset V) ∈ σ1 := kept m4 (by simp)
  have inγ : ∀ f ∈ σ1, x ∈ f → ∀ v ∈ f, v ≠ x → v ∈ ({y, z, q} : Finset V) := by
    intro f hf hxf v hv hvx
    rcases at1 f hf hxf with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢ <;>
      tauto
  have hexF : ∀ e : Finset V, e ⊆ {y, z, q} → e.card = 2 → ∃ F ∈ σ1, x ∈ F ∧ e ⊆ F := by
    intro e heγ he2
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he2
    have ha : a ∈ ({y, z, q} : Finset V) := heγ (by simp)
    have hb : b ∈ ({y, z, q} : Finset V) := heγ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hab
      | (refine ⟨_, mxyz, ?_, Finset.insert_subset ?_ (Finset.singleton_subset_iff.mpr ?_)⟩ <;> simp <;> done)
      | (refine ⟨_, mxzq, ?_, Finset.insert_subset ?_ (Finset.singleton_subset_iff.mpr ?_)⟩ <;> simp <;> done)
      | (refine ⟨_, mxqy, ?_, Finset.insert_subset ?_ (Finset.singleton_subset_iff.mpr ?_)⟩ <;> simp <;> done)
  have uniqx : ∀ {e f : Finset V}, e.card = 2 → x ∉ e → f ∈ σ1 → x ∈ f → e ⊆ f → f = insert x e := by
    intro e f he2 hxe hf hxf hef
    symm; apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hxf hef)
    rw [h1.pure f hf, Finset.card_insert_of_notMem hxe, he2]
  let W0 : C2 σ1 := fun f => if x ∈ (f : Finset V) then 1 else 0
  have hbd : bd2 σ1 W0 = gammaChain σ1 {y, z, q} := by
    funext ⟨e, he⟩
    obtain ⟨f₁, hf1, f₂, hf2, hne, hs1, hs2, huniq⟩ := exists_two_faces h1.toClosedSurface he
    obtain ⟨-, -, -, he2⟩ := mem_edgesOf.mp he
    rw [bd2_at_edge W0 he hf1 hf2 hne hs1 hs2 huniq]
    show (if x ∈ f₁ then (1 : ZMod 2) else 0) + (if x ∈ f₂ then 1 else 0) = if e ⊆ {y, z, q} then 1 else 0
    by_cases hxe : x ∈ e
    · rw [if_pos (hs1 hxe), if_pos (hs2 hxe), if_neg (fun hs => by
        have := hs hxe; simp [hxy, hxz, hxq] at this)]; decide
    · by_cases heγ : e ⊆ {y, z, q}
      · rw [if_pos heγ]
        obtain ⟨F, hF1, hxF, heF⟩ := hexF e heγ he2
        have both : ¬ (x ∈ f₁ ∧ x ∈ f₂) := fun hh =>
          hne ((uniqx he2 hxe hf1 hh.1 hs1).trans (uniqx he2 hxe hf2 hh.2 hs2).symm)
        rcases huniq F hF1 heF with rfl | rfl
        · rw [if_pos hxF, if_neg (fun h2 => both ⟨hxF, h2⟩)]; decide
        · rw [if_pos hxF, if_neg (fun h2 => both ⟨h2, hxF⟩)]; decide
      · rw [if_neg heγ]
        have n1 : x ∉ f₁ := fun hx => heγ (fun v hv => inγ f₁ hf1 hx v (hs1 hv) (fun h' => hxe (h' ▸ hv)))
        have n2 : x ∉ f₂ := fun hx => heγ (fun v hv => inγ f₂ hf2 hx v (hs2 hv) (fun h' => hxe (h' ▸ hv)))
        rw [if_neg n1, if_neg n2]; decide
  have hγ3 : ({y, z, q} : Finset V).card = 3 := Finset.card_eq_three.mpr ⟨y, z, q, hyz', hyq, hzq, rfl⟩
  have hγe : ({y, z, q} : Finset V).powersetCard 2 ⊆ edgesOf σ1 := by
    intro e he
    rw [Finset.mem_powersetCard] at he
    obtain ⟨F, hF1, -, heF⟩ := hexF e he.1 he.2
    exact mem_edgesOf.mpr ⟨F, hF1, heF, he.2⟩
  have hγσ : ({y, z, q} : Finset V) ∉ σ1 := by
    intro hm
    rw [hσ1, Finset.mem_union, Finset.mem_sdiff] at hm
    rcases hm with ⟨hm, -⟩ | hm
    · exact noyz _ hm (by simp) (by simp)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm
      · exact absurd (show x ∈ ({y, z, q} : Finset V) by rw [hm]; simp) (by simp [hxy, hxz, hxq])
      · exact absurd (show p ∈ ({y, z, q} : Finset V) by rw [hm]; simp) (by simp [hyp.symm, hpz, hpq])
  have hcut := isSphere2_cut h1 hγ3 hγe hγσ (bd2_W_add_one h1 hbd)
  have hcs : cutSet σ1 (W0 + fun _ => 1) = σ1.filter (x ∉ ·) := by
    ext g
    rw [mem_cutSet, Finset.mem_filter]
    constructor
    · rintro ⟨hg, hW⟩
      refine ⟨hg, fun hx => ?_⟩
      have h' : (if x ∈ g then (1 : ZMod 2) else 0) + 1 = 1 := hW
      rw [if_pos hx] at h'; exact absurd h' (by decide)
    · rintro ⟨hg, hx⟩
      refine ⟨hg, ?_⟩
      show (if x ∈ g then (1 : ZMod 2) else 0) + 1 = 1
      rw [if_neg hx]; decide
  rw [hcs] at hcut
  have hσ' : (N.flatAt x y p z q).σ = insert {y, z, q} (σ1.filter (x ∉ ·)) := by
    rw [Net.flatAt_σ]
    ext g
    simp only [hσ1, Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_sdiff]
    constructor
    · rintro (⟨hg, hx⟩ | rfl | rfl)
      · right; refine ⟨Or.inl ⟨hg, ?_⟩, hx⟩
        rintro (rfl | rfl) <;> simp at hx
      · right; exact ⟨Or.inr (Or.inr rfl), by simp [hxy, hxp, hxz]⟩
      · left; rfl
    · rintro (rfl | ⟨(⟨hg, -⟩ | rfl | rfl), hx⟩)
      · right; right; rfl
      · left; exact ⟨hg, hx⟩
      · simp at hx
      · right; left; rfl
  rw [hσ']; exact hcut

/-- the chain of the flattening (no net hypothesis on the flattening) -/
lemma Net.chain_flatAt' {N : Net V} (hN : IsNet N) {x y p z q : V} (h : Star4 N x y p z q) (hyz : ¬ N.Adj y z) :
    (N.flatAt x y p z q).chain = N.chain - nbhd x N.chain + ori y p z + ori y z q := by
  classical
  have hyz' : y ≠ z := h.1.2.2.2.2.2.1
  have hpz : p ≠ z := h.1.2.2.2.2.2.2.2.1
  have hR : ∀ f ∈ N.faces.filter (fun f => x ∉ tri f), tri f ≠ {y, p, z} ∧ tri f ≠ {y, z, q} := by
    intro f hf
    rw [Finset.mem_filter] at hf
    have hσf : tri f ∈ N.σ := Finset.mem_image_of_mem tri hf.1
    refine ⟨fun h' => hyz ⟨hyz', _, hσf, by rw [h']; simp, by rw [h']; simp⟩,
      fun h' => hyz ⟨hyz', _, hσf, by rw [h']; simp, by rw [h']; simp⟩⟩
  have hdisj : Disjoint (N.faces.filter (fun f => x ∉ tri f)) {(y, p, z), (y, z, q)} := by
    rw [Finset.disjoint_right]; intro g hg hgR
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact (hR _ hgR).1 rfl
    · exact (hR _ hgR).2 rfl
  have hne : (y, p, z) ≠ (y, z, q) := by intro h'; simp only [Prod.mk.injEq] at h'; exact hpz h'.2.1
  rw [Net.chain, Net.flatAt, Finset.sum_union hdisj, Finset.sum_pair hne, ← Net.chain_sub_nbhd]
  abel

/-- **Lemma P.** At a vertex of degree 4 with star `y p z q` and `yz` not an edge, the flattening is a net. -/
theorem isNet_flatAt {N : Net V} (hN : IsNet N) {x y p z q : V} (h : Star4 N x y p z q) (hyz : ¬ N.Adj y z) :
    IsNet (N.flatAt x y p z q) := by
  classical
  have hsph := isSphere2_flatAt hN h hyz
  have hch := Net.chain_flatAt' hN h hyz
  have hdeg := flat_deg_add hN h hyz
  obtain ⟨⟨hxy, hxp, hxz, hxq, hyp, hyz', hyq, hpz, hpq, hzq⟩, hS⟩ := h
  refine ⟨?_, ?_, hsph, ?_, ?_⟩
  · intro f hf
    simp only [Net.flatAt, Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with ⟨hf, -⟩ | rfl | rfl
    · exact hN.distinct f hf
    · exact ⟨hyp, hpz, hyz'⟩
    · exact ⟨hyz', hzq, hyq⟩
  · intro f hf g hg hfg
    simp only [Net.flatAt, Finset.coe_union, Finset.coe_filter, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_union, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hf hg
    have kept_ne : ∀ {f : V × V × V}, f ∈ N.faces → tri f ≠ {y, p, z} ∧ tri f ≠ {y, z, q} := by
      intro f hf
      have hσf : tri f ∈ N.σ := Finset.mem_image_of_mem tri hf
      exact ⟨fun h' => hyz ⟨hyz', _, hσf, by rw [h']; simp, by rw [h']; simp⟩,
        fun h' => hyz ⟨hyz', _, hσf, by rw [h']; simp, by rw [h']; simp⟩⟩
    have new_ne : ({y, p, z} : Finset V) ≠ {y, z, q} :=
      finset_ne_of_mem (a := p) (by simp) (by simp [hyp.symm, hpz, hpq])
    rcases hf with ⟨hf, -⟩ | rfl | rfl <;> rcases hg with ⟨hg, -⟩ | rfl | rfl
    · exact hN.inj hf hg hfg
    · exact absurd hfg (kept_ne hf).1
    · exact absurd hfg (kept_ne hf).2
    · exact absurd hfg.symm (kept_ne hg).1
    · rfl
    · exact absurd hfg new_ne
    · exact absurd hfg.symm (kept_ne hg).2
    · exact absurd hfg.symm new_ne
    · rfl
  · rw [hch, map_add, map_add, map_sub, hN.closed, hS]
    simp only [map_add, bdry_ori]
    rw [edg_anti q y]; abel
  · intro v
    have h1 := hdeg v
    have h2 := (star_counts hxy hxp hxz hxq hyp hyz' hyq hpz hpq hzq v).1
    have h3 := hN.maxdeg v
    omega

/-- the vertices of the flattening: all but `x` -/
theorem verts_flatAt {N : Net V} (hN : IsNet N) {x y p z q : V} (h : Star4 N x y p z q) :
    (N.flatAt x y p z q).verts = N.verts.erase x := by
  classical
  obtain ⟨m1, m2, m3, m4⟩ := Star4.mem_σ hN h
  have hF := Star4.faces_at hN h
  obtain ⟨⟨hxy, hxp, hxz, hxq, -, -, -, -, -, -⟩, -⟩ := h
  ext v
  rw [Net.verts, Net.verts, Finset.mem_erase, mem_vertsOf, mem_vertsOf, Net.flatAt_σ]
  constructor
  · rintro ⟨f, hf, hvf⟩
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with ⟨hf, hx⟩ | rfl | rfl
    · exact ⟨fun h' => hx (h' ▸ hvf), f, hf, hvf⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hvf
      rcases hvf with rfl | rfl | rfl
      · exact ⟨hxy.symm, _, m1, by simp⟩
      · exact ⟨hxp.symm, _, m1, by simp⟩
      · exact ⟨hxz.symm, _, m2, by simp⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hvf
      rcases hvf with rfl | rfl | rfl
      · exact ⟨hxy.symm, _, m1, by simp⟩
      · exact ⟨hxz.symm, _, m2, by simp⟩
      · exact ⟨hxq.symm, _, m3, by simp⟩
  · rintro ⟨hvx, f, hf, hvf⟩
    by_cases hxf : x ∈ f
    · have : f ∈ N.σ.filter (x ∈ ·) := Finset.mem_filter.mpr ⟨hf, hxf⟩
      rw [hF] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      have hv4 : v = y ∨ v = p ∨ v = z ∨ v = q := by
        rcases this with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hvf <;> tauto
      have n1 : ({y, p, z} : Finset V) ∈ N.σ.filter (x ∉ ·) ∪ {{y, p, z}, {y, z, q}} := by simp
      have n2 : ({y, z, q} : Finset V) ∈ N.σ.filter (x ∉ ·) ∪ {{y, p, z}, {y, z, q}} := by simp
      rcases hv4 with h' | h' | h' | h' <;> rw [h']
      · exact ⟨_, n1, by simp⟩
      · exact ⟨_, n1, by simp⟩
      · exact ⟨_, n1, by simp⟩
      · exact ⟨_, n2, by simp⟩
    · exact ⟨f, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf, hxf⟩), hvf⟩

/-- the degrees of the flattening: `p` and `q` lose one, the others are unchanged -/
theorem deg_flatAt {N : Net V} (hN : IsNet N) {x y p z q : V} (h : Star4 N x y p z q) (hyz : ¬ N.Adj y z) :
    (∀ v, v ≠ x → v ≠ p → v ≠ q → (N.flatAt x y p z q).deg v = N.deg v) ∧
      (N.flatAt x y p z q).deg p + 1 = N.deg p ∧ (N.flatAt x y p z q).deg q + 1 = N.deg q := by
  have hdeg := flat_deg_add hN h hyz
  obtain ⟨⟨hxy, hxp, hxz, hxq, hyp, hyz', hyq, hpz, hpq, hzq⟩, -⟩ := h
  have hc := star_counts hxy hxp hxz hxq hyp hyz' hyq hpz hpq hzq
  refine ⟨fun v h1 h2 h3 => ?_, ?_, ?_⟩
  · have := hdeg v; have := (hc v).2.1 h1 h2 h3; omega
  · have := hdeg p; have := (hc p).2.2 (Or.inl rfl); omega
  · have := hdeg q; have := (hc q).2.2 (Or.inr rfl); omega

/-- the star read from `p` -/
lemma Star4.rotate {N : Net V} {x y p z q : V} (h : Star4 N x y p z q) : Star4 N x p z q y := by
  obtain ⟨⟨hxy, hxp, hxz, hxq, hyp, hyz, hyq, hpz, hpq, hzq⟩, hS⟩ := h
  exact ⟨⟨hxp, hxz, hxq, hxy, hpz, hpq, hyp.symm, hzq, hyz.symm, hyq.symm⟩, by rw [hS]; abel⟩

/-- **The reduction.** A 6-net with at least 16 vertices and `g ≤ 0` has minimum degree 5, or a vertex `x` of
degree 4, all of whose neighbours have degree at least 5, with a star `y p z q` whose diagonal `yz` is not an
edge; flattening there gives a 6-net with one vertex fewer, minimum degree at least 4 and `g ≤ 0`. -/
theorem reduction {N : Net V} (hN : IsNet N) (hV : 16 ≤ N.verts.card) (hg : shortfall N ≤ 0) :
    (∀ v ∈ N.verts, 5 ≤ N.deg v) ∨
      ∃ x y p z q, Star4 N x y p z q ∧ ¬ N.Adj y z ∧ (∀ u, N.Adj x u → 5 ≤ N.deg u) ∧
        IsNet (N.flatAt x y p z q) ∧ (N.flatAt x y p z q).verts.card + 1 = N.verts.card ∧
        (∀ v ∈ (N.flatAt x y p z q).verts, 4 ≤ (N.flatAt x y p z q).deg v) ∧
        shortfall (N.flatAt x y p z q) ≤ 0 := by
  have ge4 : ∀ v ∈ N.verts, 4 ≤ N.deg v := by
    intro v hv
    have h3 : 3 ≤ N.deg v := by rw [hN.deg_eq_card_link hv]; exact three_le_card_linkVerts hN.sphere hv
    by_contra hlt
    have := one_le_shortfall_of_deg3 hN (by omega) hv (by omega)
    omega
  by_cases hall : ∀ v ∈ N.verts, 5 ≤ N.deg v
  · exact Or.inl hall
  right
  push_neg at hall
  obtain ⟨x, hx, hx4'⟩ := hall
  have hx4 : N.deg x = 4 := by have := ge4 x hx; omega
  have adjv : ∀ {u}, N.Adj x u → u ∈ N.verts := fun ⟨_, t, ht, _, hut⟩ => mem_vertsOf.mpr ⟨t, ht, hut⟩
  have nb5 : ∀ u, N.Adj x u → 5 ≤ N.deg u := by
    intro u hu
    have hu' := adjv hu
    have := ge4 u hu'
    by_contra hlt
    have := one_le_shortfall_of_adj_deg4 hN (by omega) hx hu' hu hx4 (by omega)
    omega
  obtain ⟨y₀, p₀, z₀, q₀, hs₀⟩ := hN.exists_star4 hx hx4
  obtain ⟨y, p, z, q, hs, hfree⟩ : ∃ y p z q, Star4 N x y p z q ∧ ¬ N.Adj y z := by
    rcases Star4.free_diag hN hs₀ with h1 | h1
    · exact ⟨y₀, p₀, z₀, q₀, hs₀, h1⟩
    · exact ⟨p₀, z₀, q₀, y₀, hs₀.rotate, h1⟩
  have hF := isNet_flatAt hN hs hfree
  have hvs := verts_flatAt hN hs
  obtain ⟨m1, -, -, m4⟩ := Star4.mem_σ hN hs
  have hcard : (N.flatAt x y p z q).verts.card + 1 = N.verts.card := by
    rw [hvs, Finset.card_erase_of_mem hx]
    have : 0 < N.verts.card := Finset.card_pos.mpr ⟨x, hx⟩
    omega
  obtain ⟨hd1, hdp, hdq⟩ := deg_flatAt hN hs hfree
  have hxp : x ≠ p := hs.1.2.1
  have hxq : x ≠ q := hs.1.2.2.2.1
  have ap : N.Adj x p := ⟨hxp, _, m1, by simp, by simp⟩
  have aq : N.Adj x q := ⟨hxq, _, m4, by simp, by simp⟩
  refine ⟨x, y, p, z, q, hs, hfree, nb5, hF, hcard, fun v hv => ?_,
    le_trans (shortfall_flatAt_le hN hs hF hcard) hg⟩
  rw [hvs, Finset.mem_erase] at hv
  by_cases hvp : v = p
  · subst hvp; have := nb5 _ ap; omega
  by_cases hvq : v = q
  · subst hvq; have := nb5 _ aq; omega
  rw [hd1 v hv.1 hvp hvq]; exact ge4 v hv.2

end Tetvol
