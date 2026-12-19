import Tetvol.OpenRange

/-!
# Flattening a vertex of degree 3 (notes/lean-spec-L3-M3-locality.md §6)

At a vertex `x` whose faces are a coherently oriented triangle `a b c` (`Star3`), the flattening `N.flat3 x a b c`
drops the three faces at `x` and adds `(a, b, c)`. When `{a, b, c}` is not already a face it is a 6-net
(`isNet_flat3`: the separation cut along the non-face triangle `abc`, the side away from `x`) on the other
vertices (`verts_flat3`), with chain `N.chain - nbhd x N.chain + ori a b c` (`chain_flat3`), and `a`, `b`, `c`
each lose one degree, the other degrees unchanged (`deg_flat3`).
-/

namespace Tetvol
open Taut

variable {V : Type*} [LinearOrder V]
set_option linter.unusedSectionVars false

/-- the faces at `x` are a coherently oriented triangle `a b c` -/
def Star3 (N : Net V) (x a b c : V) : Prop :=
  (x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧
    nbhd x N.chain = ori x a b + ori x b c + ori x c a

/-- the flattening of `N` at a vertex `x` of degree 3: the faces not at `x`, and `(a, b, c)` -/
def Net.flat3 (N : Net V) (x a b c : V) : Net V :=
  ⟨N.faces.filter (fun f => x ∉ tri f) ∪ {(a, b, c)}⟩

/-- the three triangles of a `Star3` are faces -/
lemma Star3.mem_σ {N : Net V} (hN : IsNet N) {x a b c : V} (h : Star3 N x a b c) :
    {x, a, b} ∈ N.σ ∧ {x, b, c} ∈ N.σ ∧ {x, c, a} ∈ N.σ := by
  obtain ⟨⟨hxa, hxb, hxc, hab, hac, hbc⟩, hS⟩ := h
  have key : ∀ s : Finset V, x ∈ s → N.chain s = (ori x a b + ori x b c + ori x c a) s := by
    intro s hs; rw [← hS, nbhd_apply, if_pos hs]
  have mem : ∀ s : Finset V, x ∈ s → N.chain s ≠ 0 → s ∈ N.σ := by
    intro s _ h0; rw [← Net.support_chain hN.distinct hN.inj]; exact Finsupp.mem_support_iff.mpr h0
  have nz : ∀ {a b c : V}, a ≠ b → a ≠ c → b ≠ c → ori a b c {a, b, c} ≠ 0 := by
    intro a b c h1 h2 h3 h0; have := natAbs_ori_apply h1 h2 h3; rw [h0] at this; exact absurd this (by decide)
  simp only [Finsupp.add_apply] at key
  have z0 : ∀ {a b c : V} {s : Finset V} (w : V), w ∈ s → w ≠ a → w ≠ b → w ≠ c → ori a b c s = 0 := by
    intro a b c s w hw ha hb hc
    exact ori_apply_of_ne (finset_ne_of_mem hw (by simp [ha, hb, hc]))
  refine ⟨mem _ (by simp) ?_, mem _ (by simp) ?_, mem _ (by simp) ?_⟩
  · rw [key _ (by simp), z0 (a := x) (b := b) (c := c) a (by simp) hxa.symm hab hac,
      z0 (a := x) (b := c) (c := a) b (by simp) hxb.symm hbc hab.symm]
    simpa using nz hxa hxb hab
  · rw [key _ (by simp), z0 (a := x) (b := a) (c := b) c (by simp) hxc.symm hac.symm hbc.symm,
      z0 (a := x) (b := c) (c := a) b (by simp) hxb.symm hbc hab.symm]
    simpa using nz hxb hxc hbc
  · rw [key _ (by simp), z0 (a := x) (b := a) (c := b) c (by simp) hxc.symm hac.symm hbc.symm,
      z0 (a := x) (b := b) (c := c) a (by simp) hxa.symm hab hac]
    simpa using nz hxc hxa hac.symm

/-- the faces at `x` are exactly the three of its star -/
lemma Star3.faces_at {N : Net V} (hN : IsNet N) {x a b c : V} (h : Star3 N x a b c) :
    N.σ.filter (x ∈ ·) = {{x, a, b}, {x, b, c}, {x, c, a}} := by
  obtain ⟨m1, m2, m3⟩ := Star3.mem_σ hN h
  ext f
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hf, hxf⟩
    by_contra hno
    simp only [not_or] at hno
    have h0 := Net.chain_ne_zero hN hf
    have := DFunLike.congr_fun h.2 f
    rw [nbhd_apply, if_pos hxf, Finsupp.add_apply, Finsupp.add_apply,
      ori_apply_of_ne hno.1, ori_apply_of_ne hno.2.1, ori_apply_of_ne hno.2.2] at this
    simp only [add_zero] at this
    exact h0 this
  · rintro (rfl | rfl | rfl)
    · exact ⟨m1, by simp⟩
    · exact ⟨m2, by simp⟩
    · exact ⟨m3, by simp⟩

/-- the triangles of the flattening -/
lemma Net.flat3_σ (N : Net V) (x a b c : V) :
    (N.flat3 x a b c).σ = N.σ.filter (x ∉ ·) ∪ {{a, b, c}} := by
  ext g
  rw [Net.σ, Finset.mem_image, Finset.mem_union, Finset.mem_filter, Net.σ, Finset.mem_image]
  simp only [Net.flat3, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨f, (⟨hf, hx⟩ | rfl), rfl⟩
    · exact Or.inl ⟨⟨f, hf, rfl⟩, hx⟩
    · exact Or.inr rfl
  · rintro (⟨⟨f, hf, rfl⟩, hx⟩ | rfl)
    · exact ⟨f, Or.inl ⟨hf, hx⟩, rfl⟩
    · exact ⟨(a, b, c), Or.inr rfl, rfl⟩

/-- **The flattening is a sphere**: the side of the cut along the non-face triangle `abc` away from `x`. -/
theorem isSphere2_flat3 {N : Net V} (hN : IsNet N) {x a b c : V} (h : Star3 N x a b c)
    (habc : ({a, b, c} : Finset V) ∉ N.σ) : IsSphere2 (N.flat3 x a b c).σ := by
  classical
  have hF := Star3.faces_at hN h
  have h1 := hN.sphere
  obtain ⟨m1, m2, m3⟩ := Star3.mem_σ hN h
  obtain ⟨⟨hxa, hxb, hxc, hab, hac, hbc⟩, _⟩ := h
  have at1 : ∀ f ∈ N.σ, x ∈ f → f = {x, a, b} ∨ f = {x, b, c} ∨ f = {x, c, a} := by
    intro f hf hxf
    have : f ∈ N.σ.filter (x ∈ ·) := Finset.mem_filter.mpr ⟨hf, hxf⟩
    rw [hF] at this
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  have inγ : ∀ f ∈ N.σ, x ∈ f → ∀ v ∈ f, v ≠ x → v ∈ ({a, b, c} : Finset V) := by
    intro f hf hxf v hv hvx
    rcases at1 f hf hxf with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢ <;>
      tauto
  have hexF : ∀ e : Finset V, e ⊆ {a, b, c} → e.card = 2 → ∃ F ∈ N.σ, x ∈ F ∧ e ⊆ F := by
    intro e heγ he2
    obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp he2
    have hu : u ∈ ({a, b, c} : Finset V) := heγ (by simp)
    have hw : w ∈ ({a, b, c} : Finset V) := heγ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
    rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
      first
      | exact absurd rfl huw
      | (refine ⟨_, m1, ?_, Finset.insert_subset ?_ (Finset.singleton_subset_iff.mpr ?_)⟩ <;> simp <;> done)
      | (refine ⟨_, m2, ?_, Finset.insert_subset ?_ (Finset.singleton_subset_iff.mpr ?_)⟩ <;> simp <;> done)
      | (refine ⟨_, m3, ?_, Finset.insert_subset ?_ (Finset.singleton_subset_iff.mpr ?_)⟩ <;> simp <;> done)
  have uniqx : ∀ {e f : Finset V}, e.card = 2 → x ∉ e → f ∈ N.σ → x ∈ f → e ⊆ f → f = insert x e := by
    intro e f he2 hxe hf hxf hef
    symm; apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hxf hef)
    rw [h1.pure f hf, Finset.card_insert_of_notMem hxe, he2]
  let W0 : C2 N.σ := fun f => if x ∈ (f : Finset V) then 1 else 0
  have hbd : bd2 N.σ W0 = gammaChain N.σ {a, b, c} := by
    funext ⟨e, he⟩
    obtain ⟨f₁, hf1, f₂, hf2, hne, hs1, hs2, huniq⟩ := exists_two_faces h1.toClosedSurface he
    obtain ⟨-, -, -, he2⟩ := mem_edgesOf.mp he
    rw [bd2_at_edge W0 he hf1 hf2 hne hs1 hs2 huniq]
    show (if x ∈ f₁ then (1 : ZMod 2) else 0) + (if x ∈ f₂ then 1 else 0) = if e ⊆ {a, b, c} then 1 else 0
    by_cases hxe : x ∈ e
    · rw [if_pos (hs1 hxe), if_pos (hs2 hxe), if_neg (fun hs => by
        have := hs hxe; simp [hxa, hxb, hxc] at this)]; decide
    · by_cases heγ : e ⊆ {a, b, c}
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
  have hγ3 : ({a, b, c} : Finset V).card = 3 := Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hγe : ({a, b, c} : Finset V).powersetCard 2 ⊆ edgesOf N.σ := by
    intro e he
    rw [Finset.mem_powersetCard] at he
    obtain ⟨F, hF1, -, heF⟩ := hexF e he.1 he.2
    exact mem_edgesOf.mpr ⟨F, hF1, heF, he.2⟩
  have hcut := isSphere2_cut h1 hγ3 hγe habc (bd2_W_add_one h1 hbd)
  have hcs : cutSet N.σ (W0 + fun _ => 1) = N.σ.filter (x ∉ ·) := by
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
  rw [Net.flat3_σ, Finset.union_comm, ← Finset.insert_eq]
  exact hcut

/-- the chain of the flattening -/
theorem chain_flat3 {N : Net V} (hN : IsNet N) {x a b c : V} (h : Star3 N x a b c)
    (habc : ({a, b, c} : Finset V) ∉ N.σ) :
    (N.flat3 x a b c).chain = N.chain - nbhd x N.chain + ori a b c := by
  classical
  have hdisj : Disjoint (N.faces.filter (fun f => x ∉ tri f)) {(a, b, c)} := by
    rw [Finset.disjoint_singleton_right]; intro hm
    rw [Finset.mem_filter] at hm
    exact habc (Finset.mem_image_of_mem tri hm.1)
  rw [Net.chain, Net.flat3, Finset.sum_union hdisj, Finset.sum_singleton, ← Net.chain_sub_nbhd]

/-- the counts of `flat3_deg_add` -/
lemma star3_counts {x a b c : V} (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (v : V) :
    (({{a, b, c}} : Finset (Finset V)).filter (v ∈ ·)).card ≤
        (({{x, a, b}, {x, b, c}, {x, c, a}} : Finset (Finset V)).filter (v ∈ ·)).card ∧
      (v ≠ x → v ≠ a → v ≠ b → v ≠ c →
        (({{x, a, b}, {x, b, c}, {x, c, a}} : Finset (Finset V)).filter (v ∈ ·)).card =
          (({{a, b, c}} : Finset (Finset V)).filter (v ∈ ·)).card) ∧
      (v = a ∨ v = b ∨ v = c → (({{x, a, b}, {x, b, c}, {x, c, a}} : Finset (Finset V)).filter (v ∈ ·)).card =
        (({{a, b, c}} : Finset (Finset V)).filter (v ∈ ·)).card + 1) := by
  classical
  have e1 : ({x, a, b} : Finset V) ∉ ({{x, b, c}, {x, c, a}} : Finset (Finset V)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨finset_ne_of_mem (a := a) (by simp) (by simp [hxa.symm, hab, hac]),
      finset_ne_of_mem (a := b) (by simp) (by simp [hxb.symm, hbc, hab.symm])⟩
  have e2 : ({x, b, c} : Finset V) ≠ {x, c, a} :=
    finset_ne_of_mem (a := b) (by simp) (by simp [hxb.symm, hbc, hab.symm])
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_insert e1, Finset.sum_pair e2, Finset.sum_singleton]
  by_cases hvx : v = x
  · subst hvx; simp [hxa, hxb, hxc]
  by_cases hva : v = a
  · subst hva; simp [hxa.symm, hab, hac]
  by_cases hvb : v = b
  · subst hvb; simp [hxb.symm, hab.symm, hbc]
  by_cases hvc : v = c
  · subst hvc; simp [hxc.symm, hac.symm, hbc.symm]
  simp [hvx, hva, hvb, hvc]

/-- the degree in the flattening: faces at `v` lost from the star, gained from the new triangle -/
lemma flat3_deg_add {N : Net V} (hN : IsNet N) {x a b c : V} (h : Star3 N x a b c)
    (habc : ({a, b, c} : Finset V) ∉ N.σ) (v : V) :
    (N.flat3 x a b c).deg v + (({{x, a, b}, {x, b, c}, {x, c, a}} : Finset (Finset V)).filter (v ∈ ·)).card =
      N.deg v + (({{a, b, c}} : Finset (Finset V)).filter (v ∈ ·)).card := by
  classical
  have hdisj : Disjoint (N.σ.filter (x ∉ ·)) {{a, b, c}} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_filter]; exact fun hm => habc hm.1
  have hsplit : N.σ.filter (v ∈ ·) = (N.σ.filter (x ∉ ·)).filter (v ∈ ·) ∪ (N.σ.filter (x ∈ ·)).filter (v ∈ ·) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_union]; tauto
  have hd2 : Disjoint ((N.σ.filter (x ∉ ·)).filter (v ∈ ·)) ((N.σ.filter (x ∈ ·)).filter (v ∈ ·)) := by
    rw [Finset.disjoint_left]; intro s h1 h2
    simp only [Finset.mem_filter] at h1 h2; exact h1.1.2 h2.1.2
  have e1 : N.deg v = ((N.σ.filter (x ∉ ·)).filter (v ∈ ·)).card + ((N.σ.filter (x ∈ ·)).filter (v ∈ ·)).card := by
    rw [Net.deg, hsplit, Finset.card_union_of_disjoint hd2]
  have e2 : (N.flat3 x a b c).deg v =
      ((N.σ.filter (x ∉ ·)).filter (v ∈ ·)).card + (({{a, b, c}} : Finset (Finset V)).filter (v ∈ ·)).card := by
    rw [Net.deg, Net.flat3_σ, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  rw [e1, e2, ← Star3.faces_at hN h]; omega

/-- **Degrees.** `a`, `b`, `c` each lose one; the degrees of the other vertices other than `x` are unchanged. -/
theorem deg_flat3 {N : Net V} (hN : IsNet N) {x a b c : V} (h : Star3 N x a b c)
    (habc : ({a, b, c} : Finset V) ∉ N.σ) :
    (∀ v, v ≠ x → v ≠ a → v ≠ b → v ≠ c → (N.flat3 x a b c).deg v = N.deg v) ∧
      (N.flat3 x a b c).deg a + 1 = N.deg a ∧ (N.flat3 x a b c).deg b + 1 = N.deg b ∧
      (N.flat3 x a b c).deg c + 1 = N.deg c := by
  have hdeg := flat3_deg_add hN h habc
  obtain ⟨⟨hxa, hxb, hxc, hab, hac, hbc⟩, -⟩ := h
  have hc := star3_counts hxa hxb hxc hab hac hbc
  refine ⟨fun v h1 h2 h3 h4 => ?_, ?_, ?_, ?_⟩
  · have := hdeg v; have := (hc v).2.1 h1 h2 h3 h4; omega
  · have := hdeg a; have := (hc a).2.2 (Or.inl rfl); omega
  · have := hdeg b; have := (hc b).2.2 (Or.inr (Or.inl rfl)); omega
  · have := hdeg c; have := (hc c).2.2 (Or.inr (Or.inr rfl)); omega

/-- no degree goes up -/
theorem deg_flat3_le {N : Net V} (hN : IsNet N) {x a b c : V} (h : Star3 N x a b c)
    (habc : ({a, b, c} : Finset V) ∉ N.σ) (v : V) : (N.flat3 x a b c).deg v ≤ N.deg v := by
  have hdeg := flat3_deg_add hN h habc v
  obtain ⟨⟨hxa, hxb, hxc, hab, hac, hbc⟩, -⟩ := h
  have := (star3_counts hxa hxb hxc hab hac hbc v).1
  omega

/-- **The flattening of a vertex of degree 3 is a 6-net** when `abc` is not already a face. -/
theorem isNet_flat3 {N : Net V} (hN : IsNet N) {x a b c : V} (h : Star3 N x a b c)
    (habc : ({a, b, c} : Finset V) ∉ N.σ) : IsNet (N.flat3 x a b c) := by
  classical
  have hsph := isSphere2_flat3 hN h habc
  have hch := chain_flat3 hN h habc
  have hle := deg_flat3_le hN h habc
  obtain ⟨⟨hxa, hxb, hxc, hab, hac, hbc⟩, hS⟩ := h
  refine ⟨?_, ?_, hsph, ?_, fun v => (hle v).trans (hN.maxdeg v)⟩
  · intro f hf
    simp only [Net.flat3, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at hf
    rcases hf with ⟨hf, -⟩ | rfl
    · exact hN.distinct f hf
    · exact ⟨hab, hbc, hac⟩
  · intro f hf g hg hfg
    simp only [Net.flat3, Finset.coe_union, Finset.coe_filter, Finset.coe_singleton,
      Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff] at hf hg
    have kept_ne : ∀ {f : V × V × V}, f ∈ N.faces → tri f ≠ {a, b, c} := fun hf h' =>
      habc (h' ▸ Finset.mem_image_of_mem tri hf)
    rcases hf with ⟨hf, -⟩ | rfl <;> rcases hg with ⟨hg, -⟩ | rfl
    · exact hN.inj hf hg hfg
    · exact absurd hfg (kept_ne hf)
    · exact absurd hfg.symm (kept_ne hg)
    · rfl
  · rw [hch, map_add, map_sub, hN.closed, hS]
    simp only [map_add, bdry_ori]
    rw [edg_anti c a]; abel

/-- the vertices of the flattening: all but `x` -/
theorem verts_flat3 {N : Net V} (hN : IsNet N) {x a b c : V} (h : Star3 N x a b c) :
    (N.flat3 x a b c).verts = N.verts.erase x := by
  classical
  obtain ⟨m1, m2, m3⟩ := Star3.mem_σ hN h
  have hF := Star3.faces_at hN h
  obtain ⟨⟨hxa, hxb, hxc, -, -, -⟩, -⟩ := h
  ext v
  rw [Net.verts, Net.verts, Finset.mem_erase, mem_vertsOf, mem_vertsOf, Net.flat3_σ]
  constructor
  · rintro ⟨f, hf, hvf⟩
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at hf
    rcases hf with ⟨hf, hx⟩ | rfl
    · exact ⟨fun h' => hx (h' ▸ hvf), f, hf, hvf⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hvf
      rcases hvf with rfl | rfl | rfl
      · exact ⟨hxa.symm, _, m1, by simp⟩
      · exact ⟨hxb.symm, _, m1, by simp⟩
      · exact ⟨hxc.symm, _, m2, by simp⟩
  · rintro ⟨hvx, f, hf, hvf⟩
    by_cases hxf : x ∈ f
    · have : f ∈ N.σ.filter (x ∈ ·) := Finset.mem_filter.mpr ⟨hf, hxf⟩
      rw [hF] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      have hv3 : v = a ∨ v = b ∨ v = c := by
        rcases this with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hvf <;> tauto
      have n1 : ({a, b, c} : Finset V) ∈ N.σ.filter (x ∉ ·) ∪ {{a, b, c}} := by simp
      refine ⟨_, n1, ?_⟩
      rcases hv3 with rfl | rfl | rfl <;> simp
    · exact ⟨f, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf, hxf⟩), hvf⟩

end Tetvol
