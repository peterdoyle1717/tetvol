import Tetvol.Basic

/-!
# Transport of chains along a relabelling (spec L3, M1)

For `e : V ≃ W` between linearly ordered types, `relabel e` sends the generator `[s]` (the simplex `s` with its
increasing orientation) to `psgn e s • [e '' s]`, where `psgn e s = (-1)^#{(a,b) ∈ s², a < b, e b < e a}` is the
sign of the permutation comparing the two orders. It commutes with `bdry`, preserves the L¹ norm, and so preserves
`Zvol`.
-/

namespace Tetvol
open Taut

set_option linter.unusedSectionVars false

variable {V W : Type*} [LinearOrder V] [LinearOrder W]

/-- the number of pairs of `s` whose order `e` reverses -/
def inv (e : V ≃ W) (s : Finset V) : ℕ := ((s ×ˢ s).filter fun p => p.1 < p.2 ∧ e p.2 < e p.1).card

/-- the sign comparing the order of `s` with the order of its image -/
def psgn (e : V ≃ W) (s : Finset V) : ℤ := (-1) ^ inv e s

lemma psgn_mul_self (e : V ≃ W) (s : Finset V) : psgn e s * psgn e s = 1 := by
  simp only [psgn, ← pow_add]
  exact Even.neg_one_pow ⟨_, rfl⟩

/-- the pairs of `s` that `e` reverses and that contain `x` -/
def disc (e : V ≃ W) (x : V) (s : Finset V) : ℕ :=
  (s.filter fun y => (y < x ∧ e x < e y) ∨ (x < y ∧ e y < e x)).card

lemma inv_insert (e : V ≃ W) {x : V} {t : Finset V} (hx : x ∉ t) :
    inv e (insert x t) = inv e t + disc e x t := by
  unfold inv disc
  have hsplit : (insert x t ×ˢ insert x t).filter (fun p : V × V => p.1 < p.2 ∧ e p.2 < e p.1) =
      (t ×ˢ t).filter (fun p : V × V => p.1 < p.2 ∧ e p.2 < e p.1) ∪
      ((t.filter fun y => y < x ∧ e x < e y).image (fun y => (y, x)) ∪
        (t.filter fun y => x < y ∧ e y < e x).image (fun y => (x, y))) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hab, heab⟩
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd hab (lt_irrefl _)
      · exact Or.inr (Or.inr ⟨b, ⟨hb, hab, heab⟩, rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨a, ⟨ha, hab, heab⟩, rfl, rfl⟩)
      · exact Or.inl ⟨⟨ha, hb⟩, hab, heab⟩
    · rintro (⟨⟨ha, hb⟩, hab, heab⟩ | ⟨y, ⟨hy, h1, h2⟩, rfl, rfl⟩ | ⟨y, ⟨hy, h1, h2⟩, rfl, rfl⟩)
      · exact ⟨⟨Or.inr ha, Or.inr hb⟩, hab, heab⟩
      · exact ⟨⟨Or.inr hy, Or.inl rfl⟩, h1, h2⟩
      · exact ⟨⟨Or.inl rfl, Or.inr hy⟩, h1, h2⟩
  rw [hsplit, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
    Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), Finset.filter_or,
    Finset.card_union_of_disjoint]
  · rw [Finset.disjoint_filter]; intro y _ h1 h2; exact absurd (h1.1.trans h2.1) (lt_irrefl _)
  · rw [Finset.disjoint_left]; rintro _ h1 h2
    simp only [Finset.mem_image, Finset.mem_filter] at h1 h2
    obtain ⟨y, ⟨hy, -⟩, rfl⟩ := h1; obtain ⟨z, ⟨hz, h⟩, hz'⟩ := h2
    cases hz'; exact absurd h.1 (lt_irrefl _)
  · rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at h1 h2
    rcases h2 with ⟨y, -, h⟩ | ⟨y, -, h⟩ <;> simp only [Prod.mk.injEq] at h
    · exact hx (h.2 ▸ h1.1.2)
    · exact hx (h.1 ▸ h1.1.1)

lemma card_lt_split (e : V ≃ W) (x : V) (t : Finset V) (hx : x ∉ t) :
    (t.filter (· < x)).card = (t.filter fun y => y < x ∧ e y < e x).card +
      (t.filter fun y => y < x ∧ e x < e y).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hy, hyx⟩
      have hne : e y ≠ e x := fun h => hx (e.injective h ▸ hy)
      rcases hne.lt_or_gt with h | h
      · exact Or.inl ⟨hy, hyx, h⟩
      · exact Or.inr ⟨hy, hyx, h⟩
    · rintro (⟨hy, hyx, -⟩ | ⟨hy, hyx, -⟩) <;> exact ⟨hy, hyx⟩
  · rw [Finset.disjoint_filter]; intro y _ h1 h2; exact absurd (h1.2.trans h2.2) (lt_irrefl _)

lemma card_elt_split (e : V ≃ W) (x : V) (t : Finset V) (hx : x ∉ t) :
    (t.filter fun y => e y < e x).card = (t.filter fun y => y < x ∧ e y < e x).card +
      (t.filter fun y => x < y ∧ e y < e x).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hy, h⟩
      have hne : y ≠ x := fun h' => hx (h' ▸ hy)
      rcases hne.lt_or_gt with h' | h'
      · exact Or.inl ⟨hy, h', h⟩
      · exact Or.inr ⟨hy, h', h⟩
    · rintro (⟨hy, -, h⟩ | ⟨hy, -, h⟩) <;> exact ⟨hy, h⟩
  · rw [Finset.disjoint_filter]; intro y _ h1 h2; exact absurd (h1.1.trans h2.1) (lt_irrefl _)

lemma disc_split (e : V ≃ W) (x : V) (t : Finset V) :
    disc e x t = (t.filter fun y => y < x ∧ e x < e y).card + (t.filter fun y => x < y ∧ e y < e x).card := by
  unfold disc; rw [Finset.filter_or, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_filter]; intro y _ h1 h2; exact absurd (h1.1.trans h2.1) (lt_irrefl _)

lemma cnt_map (e : V ≃ W) (x : V) (t : Finset V) :
    cnt (e x) (t.map e.toEmbedding) = (t.filter fun y => e y < e x).card := by
  unfold cnt; rw [Finset.filter_map, Finset.card_map]; rfl

/-- the parity identity behind `bdry ∘ relabel = relabel ∘ bdry` -/
lemma sgn_mul_sgn_map (e : V ≃ W) {x : V} {t : Finset V} (hx : x ∉ t) :
    sgn x t * sgn (e x) (t.map e.toEmbedding) = (-1) ^ disc e x t := by
  unfold sgn; rw [← pow_add, cnt_map, cnt, card_lt_split e x t hx, card_elt_split e x t hx, disc_split]
  have : ∀ a b c : ℕ, (-1 : ℤ) ^ (a + b + (a + c)) = (-1) ^ (b + c) := by
    intro a b c; rw [show a + b + (a + c) = (b + c) + 2 * a by ring, pow_add, pow_mul]; simp
  exact this _ _ _

lemma psgn_insert (e : V ≃ W) {x : V} {t : Finset V} (hx : x ∉ t) :
    psgn e (insert x t) = psgn e t * (-1) ^ disc e x t := by
  rw [psgn, psgn, inv_insert e hx, pow_add]

/-- the boundary sign identity: for `x ∈ s`,
`sgn x s · psgn (s ∖ x) = psgn s · sgn (e x) (e '' s)` -/
lemma sgn_psgn_erase (e : V ≃ W) {x : V} {s : Finset V} (hx : x ∈ s) :
    sgn x s * psgn e (s.erase x) = psgn e s * sgn (e x) (s.map e.toEmbedding) := by
  have hxt : x ∉ s.erase x := Finset.notMem_erase x s
  have e1 : sgn x s = sgn x (s.erase x) := (sgn_erase_self x s).symm
  have e2 : psgn e s = psgn e (s.erase x) * (-1) ^ disc e x (s.erase x) := by
    conv_lhs => rw [← Finset.insert_erase hx]
    exact psgn_insert e hxt
  have e3 : sgn (e x) (s.map e.toEmbedding) = sgn (e x) ((s.erase x).map e.toEmbedding) := by
    rw [Finset.map_erase]; exact (sgn_erase_self (e x) _).symm
  have h := sgn_mul_sgn_map e hxt
  have hp : sgn (e x) ((s.erase x).map e.toEmbedding) * sgn (e x) ((s.erase x).map e.toEmbedding) = 1 :=
    sgn_mul_self _ _
  rw [e1, e2, e3, ← h]
  linear_combination (-(sgn x (s.erase x) * psgn e (s.erase x))) * hp

lemma inv_symm (e : V ≃ W) (s : Finset V) : inv e.symm (s.map e.toEmbedding) = inv e s := by
  unfold inv
  refine Finset.card_nbij' (fun p => (e.symm p.2, e.symm p.1)) (fun q => (e q.2, e q.1)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product, Finset.mem_map,
      Equiv.coe_toEmbedding] at h ⊢
    obtain ⟨⟨⟨a', ha', rfl⟩, ⟨b', hb', rfl⟩⟩, h1, h2⟩ := h
    simp only [Equiv.symm_apply_apply] at h2 ⊢
    exact ⟨⟨hb', ha'⟩, h2, h1⟩
  · rintro ⟨a, b⟩ h
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product, Finset.mem_map,
      Equiv.coe_toEmbedding] at h ⊢
    obtain ⟨⟨ha, hb⟩, h1, h2⟩ := h
    simp only [Equiv.symm_apply_apply]
    exact ⟨⟨⟨b, hb, rfl⟩, ⟨a, ha, rfl⟩⟩, h2, h1⟩
  · rintro ⟨a, b⟩ _; simp
  · rintro ⟨a, b⟩ _; simp

lemma psgn_symm (e : V ≃ W) (s : Finset V) : psgn e.symm (s.map e.toEmbedding) = psgn e s := by
  rw [psgn, psgn, inv_symm]

/-- relabelling of one generator -/
noncomputable def relabelGen (e : V ≃ W) (s : Finset V) : Chain W :=
  psgn e s • Finsupp.single (s.map e.toEmbedding) 1

/-- relabelling of chains -/
noncomputable def relabel (e : V ≃ W) : Chain V →ₗ[ℤ] Chain W :=
  Finsupp.lsum ℤ fun s => LinearMap.toSpanSingleton ℤ (Chain W) (relabelGen e s)

@[simp] lemma relabel_single (e : V ≃ W) (s : Finset V) (c : ℤ) :
    relabel e (Finsupp.single s c) = c • relabelGen e s := by
  simp [relabel, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]

lemma relabel_bdryGen (e : V ≃ W) (s : Finset V) :
    relabel e (bdryGen s) = psgn e s • bdryGen (s.map e.toEmbedding) := by
  unfold bdryGen
  rw [map_sum, Finset.smul_sum, Finset.sum_map]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [map_zsmul, relabel_single, relabelGen, smul_smul, smul_smul, mul_one, smul_smul, sgn_psgn_erase e hx,
    Finset.map_erase]
  rfl

theorem bdry_relabel (e : V ≃ W) (X : Chain V) : bdry (relabel e X) = relabel e (bdry X) := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single s c =>
    rw [relabel_single, bdry_single, map_zsmul, relabelGen, map_zsmul, bdry_single, one_smul,
      map_zsmul, relabel_bdryGen]

lemma map_symm_map (e : V ≃ W) (t : Finset W) : (t.map e.symm.toEmbedding).map e.toEmbedding = t := by
  ext w; simp

lemma map_map_symm (e : V ≃ W) (s : Finset V) : (s.map e.toEmbedding).map e.symm.toEmbedding = s := by
  ext v; simp

/-- the coefficients of a relabelled chain -/
lemma relabel_apply (e : V ≃ W) (X : Chain V) (t : Finset W) :
    relabel e X t = psgn e (t.map e.symm.toEmbedding) * X (t.map e.symm.toEmbedding) := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, Finsupp.add_apply, ha, hb, Finsupp.add_apply]; ring
  | single s c =>
    rw [relabel_single, relabelGen, smul_smul, Finsupp.smul_apply, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : s.map e.toEmbedding = t
    · subst h; rw [if_pos rfl, map_map_symm, if_pos rfl]; simp [mul_comm]
    · rw [if_neg h, if_neg]; · simp
      intro h'; exact h (by rw [h', map_symm_map])

lemma natAbs_psgn (e : V ≃ W) (s : Finset V) : (psgn e s).natAbs = 1 := by
  simp [psgn, Int.natAbs_pow]

theorem nrm_relabel (e : V ≃ W) (X : Chain V) : nrm (relabel e X) = nrm X := by
  unfold nrm
  refine Finset.sum_nbij' (fun t => t.map e.symm.toEmbedding) (fun s => s.map e.toEmbedding) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finsupp.mem_support_iff, relabel_apply] at ht
    show _ ∈ X.support
    rw [Finsupp.mem_support_iff]; intro h0; exact ht (by rw [h0, mul_zero])
  · intro s hs
    rw [Finsupp.mem_support_iff] at hs
    show _ ∈ (relabel e X).support
    rw [Finsupp.mem_support_iff, relabel_apply, map_map_symm]
    intro h0; rcases mul_eq_zero.mp h0 with h | h
    · have := natAbs_psgn e s; rw [h] at this; simp at this
    · exact hs h
  · intro t _; exact map_symm_map e t
  · intro s _; exact map_map_symm e s
  · intro t _; rw [relabel_apply, Int.natAbs_mul, natAbs_psgn, one_mul]

lemma Zvol_relabel_le (e : V ≃ W) (X : Chain V) : Zvol (relabel e X) ≤ Zvol X := by
  by_cases hne : {n | ∃ M : Chain V, bdry M = X ∧ nrm M = n}.Nonempty
  · obtain ⟨M, hM, hn⟩ := Nat.sInf_mem hne
    calc Zvol (relabel e X) ≤ nrm (relabel e M) := Zvol_le (by rw [bdry_relabel, hM])
      _ = Zvol X := by rw [nrm_relabel]; exact hn
  · have h0 : Zvol X = 0 := by
      unfold Zvol; rw [Set.not_nonempty_iff_eq_empty.mp hne, Nat.sInf_empty]
    by_contra hlt
    have hne' : {n | ∃ M : Chain W, bdry M = relabel e X ∧ nrm M = n}.Nonempty := by
      by_contra h
      apply hlt; unfold Zvol; rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty]; exact Nat.zero_le _
    obtain ⟨_, M, hM, -⟩ := hne'
    apply hne
    refine ⟨nrm (relabel e.symm M), relabel e.symm M, ?_, rfl⟩
    rw [bdry_relabel, hM]
    ext s; rw [relabel_apply, relabel_apply]
    simp only [Equiv.symm_symm]
    rw [map_map_symm, psgn_symm, ← mul_assoc, psgn_mul_self, one_mul]

lemma relabel_symm_relabel (e : V ≃ W) (X : Chain V) : relabel e.symm (relabel e X) = X := by
  ext s; rw [relabel_apply, relabel_apply]
  simp only [Equiv.symm_symm]
  rw [map_map_symm, psgn_symm, ← mul_assoc, psgn_mul_self, one_mul]

theorem Zvol_relabel (e : V ≃ W) (X : Chain V) : Zvol (relabel e X) = Zvol X := by
  refine le_antisymm (Zvol_relabel_le e X) ?_
  have h := Zvol_relabel_le e.symm (relabel e X)
  rwa [relabel_symm_relabel] at h

lemma relabel_coneGen (e : V ≃ W) (x : V) (s : Finset V) :
    relabel e (coneGen x s) = cone (e x) (relabelGen e s) := by
  unfold coneGen relabelGen
  by_cases hx : x ∈ s
  · rw [if_pos hx, map_zero, map_zsmul, cone_single, coneGen, if_pos (by simpa using hx), smul_zero, smul_zero]
  · rw [if_neg hx, map_zsmul, relabel_single, relabelGen, map_zsmul, cone_single, one_smul, coneGen,
      if_neg (by simpa using hx), smul_smul, smul_smul, mul_one, smul_smul, Finset.map_insert, psgn_insert e hx]
    have h := sgn_mul_sgn_map e hx
    have hs : sgn x s * sgn x s = 1 := sgn_mul_self _ _
    congr 1
    rw [← h]
    linear_combination (psgn e s * sgn (e x) (s.map e.toEmbedding)) * hs

theorem relabel_cone (e : V ≃ W) (x : V) (Y : Chain V) : relabel e (cone x Y) = cone (e x) (relabel e Y) := by
  induction Y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single s c => rw [cone_single, map_zsmul, relabel_coneGen, relabel_single, map_zsmul]

theorem relabel_ori (e : V ≃ W) (a b c : V) : relabel e (ori a b c) = ori (e a) (e b) (e c) := by
  rw [ori, ori, relabel_cone, relabel_cone, relabel_single, relabelGen, one_smul]
  have : psgn e {c} = 1 := by
    rw [psgn, inv, Finset.singleton_product_singleton, Finset.filter_singleton, if_neg (by simp)]; rfl
  rw [this, one_smul]; rfl

/-! ## Nets -/

/-- the oriented image of a net under `e` -/
def Net.imageBy (e : V ≃ W) (N : Net V) : Net W := ⟨N.faces.image fun f => (e f.1, e f.2.1, e f.2.2)⟩

/-- the image with every face reversed -/
def Net.imageRev (e : V ≃ W) (N : Net V) : Net W := ⟨N.faces.image fun f => (e f.1, e f.2.2, e f.2.1)⟩

lemma image_inj (e : V ≃ W) : Function.Injective fun f : V × V × V => (e f.1, e f.2.1, e f.2.2) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h; rfl

lemma imageRev_inj (e : V ≃ W) : Function.Injective fun f : V × V × V => (e f.1, e f.2.2, e f.2.1) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h; rfl

theorem chain_imageBy (e : V ≃ W) (N : Net V) : (N.imageBy e).chain = relabel e N.chain := by
  unfold Net.chain Net.imageBy
  rw [Finset.sum_image (fun x _ y _ h => image_inj e h), map_sum]
  exact Finset.sum_congr rfl fun f _ => (relabel_ori e _ _ _).symm

theorem chain_imageRev (e : V ≃ W) (N : Net V) : (N.imageRev e).chain = - relabel e N.chain := by
  unfold Net.chain Net.imageRev
  rw [Finset.sum_image (fun x _ y _ h => imageRev_inj e h), map_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun f _ => by rw [relabel_ori, ori_swap23]

theorem tetvol_imageBy (e : V ≃ W) (N : Net V) : tetvol (N.imageBy e) = tetvol N := by
  rw [tetvol, tetvol, chain_imageBy, Zvol_relabel]

theorem tetvol_imageRev (e : V ≃ W) (N : Net V) : tetvol (N.imageRev e) = tetvol N := by
  rw [tetvol, tetvol, chain_imageRev, Zvol_neg, Zvol_relabel]

lemma tri_imageBy (e : V ≃ W) (f : V × V × V) :
    tri (e f.1, e f.2.1, e f.2.2) = (tri f).map e.toEmbedding := by
  simp [tri, Finset.map_insert, Finset.map_singleton]

lemma tri_imageRev (e : V ≃ W) (f : V × V × V) :
    tri (e f.1, e f.2.2, e f.2.1) = (tri f).map e.toEmbedding := by
  simp only [tri, Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding]
  rw [Finset.pair_comm]

lemma verts_card_imageBy (e : V ≃ W) (N : Net V) : (N.imageBy e).verts.card = N.verts.card := by
  have : (N.imageBy e).verts = N.verts.map e.toEmbedding := by
    ext w
    simp only [Net.verts, vertsOf, Net.σ, Net.imageBy, Finset.mem_biUnion, Finset.mem_image, id,
      Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, hw⟩
      rw [tri_imageBy, Finset.mem_map] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      exact ⟨v, ⟨tri f, ⟨f, hf, rfl⟩, hv⟩, rfl⟩
    · rintro ⟨v, ⟨_, ⟨f, hf, rfl⟩, hv⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, by rw [tri_imageBy]; exact Finset.mem_map_of_mem _ hv⟩
  rw [this, Finset.card_map]

lemma verts_card_imageRev (e : V ≃ W) (N : Net V) : (N.imageRev e).verts.card = N.verts.card := by
  have : (N.imageRev e).verts = N.verts.map e.toEmbedding := by
    ext w
    simp only [Net.verts, vertsOf, Net.σ, Net.imageRev, Finset.mem_biUnion, Finset.mem_image, id,
      Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, hw⟩
      rw [tri_imageRev, Finset.mem_map] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      exact ⟨v, ⟨tri f, ⟨f, hf, rfl⟩, hv⟩, rfl⟩
    · rintro ⟨v, ⟨_, ⟨f, hf, rfl⟩, hv⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, by rw [tri_imageRev]; exact Finset.mem_map_of_mem _ hv⟩
  rw [this, Finset.card_map]

theorem shortfall_imageBy (e : V ≃ W) (N : Net V) : shortfall (N.imageBy e) = shortfall N := by
  rw [shortfall, shortfall, verts_card_imageBy, tetvol_imageBy]

theorem shortfall_imageRev (e : V ≃ W) (N : Net V) : shortfall (N.imageRev e) = shortfall N := by
  rw [shortfall, shortfall, verts_card_imageRev, tetvol_imageRev]

/-! ## Tests of the sign -/

/-- a transposition of two vertices of a triangle reverses its sign; a 3-cycle (even) keeps it -/
example : psgn (Equiv.swap (0 : Fin 4) 1) {0, 1, 2} = -1 := by decide
example : psgn (Equiv.swap (0 : Fin 4) 3) {1, 2, 3} = 1 := by decide
example : psgn ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap 1 2)) {0, 1, 2} = 1 := by decide

end Tetvol
