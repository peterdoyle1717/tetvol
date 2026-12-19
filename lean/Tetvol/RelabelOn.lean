import Tetvol.Relabel
import Tetvol.IsoFacts
import Taut.Homology2

/-!
# Transport of chains along a map injective on the vertices (spec L3, M1)

For `f : V → W`, `relabelOn f` sends the generator `[s]` to `psgnOn f s • [f '' s]` when `f` is injective on `s`, and
to `0` otherwise (`psgnOn f s = (-1)^#{(a,b) ∈ s², a < b, f b < f a}`). On chains whose vertices `f` keeps apart it
commutes with `bdry` and preserves the norm and `Zvol`. For two nets related by `NetIso` along `f`, the transported
chain of the first is `±` the chain of the second (coherence and dual connectivity), so their tetvols agree.
-/

namespace Tetvol
open Taut Classical

set_option linter.unusedSectionVars false

variable {V W : Type*} [LinearOrder V] [LinearOrder W]

/-- the number of pairs of `s` whose order `f` reverses -/
def invOn (f : V → W) (s : Finset V) : ℕ := ((s ×ˢ s).filter fun p => p.1 < p.2 ∧ f p.2 < f p.1).card

/-- the sign comparing the order of `s` with the order of its image -/
def psgnOn (f : V → W) (s : Finset V) : ℤ := (-1) ^ invOn f s

lemma psgnOn_mul_self (f : V → W) (s : Finset V) : psgnOn f s * psgnOn f s = 1 := by
  simp only [psgnOn, ← pow_add]
  exact Even.neg_one_pow ⟨_, rfl⟩

/-- the pairs of `s` that `f` reverses and that contain `x` -/
def discOn (f : V → W) (x : V) (s : Finset V) : ℕ :=
  (s.filter fun y => (y < x ∧ f x < f y) ∨ (x < y ∧ f y < f x)).card

lemma invOn_insert (f : V → W) {x : V} {t : Finset V} (hx : x ∉ t) :
    invOn f (insert x t) = invOn f t + discOn f x t := by
  unfold invOn discOn
  have hsplit : (insert x t ×ˢ insert x t).filter (fun p : V × V => p.1 < p.2 ∧ f p.2 < f p.1) =
      (t ×ˢ t).filter (fun p : V × V => p.1 < p.2 ∧ f p.2 < f p.1) ∪
      ((t.filter fun y => y < x ∧ f x < f y).image (fun y => (y, x)) ∪
        (t.filter fun y => x < y ∧ f y < f x).image (fun y => (x, y))) := by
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

lemma card_lt_splitOn (f : V → W) (x : V) (t : Finset V) (hne : ∀ y ∈ t, f y ≠ f x) :
    (t.filter (· < x)).card = (t.filter fun y => y < x ∧ f y < f x).card +
      (t.filter fun y => y < x ∧ f x < f y).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hy, hyx⟩
      rcases (hne y hy).lt_or_gt with h | h
      · exact Or.inl ⟨hy, hyx, h⟩
      · exact Or.inr ⟨hy, hyx, h⟩
    · rintro (⟨hy, hyx, -⟩ | ⟨hy, hyx, -⟩) <;> exact ⟨hy, hyx⟩
  · rw [Finset.disjoint_filter]; intro y _ h1 h2; exact absurd (h1.2.trans h2.2) (lt_irrefl _)

lemma card_elt_splitOn (f : V → W) (x : V) (t : Finset V) (hx : x ∉ t) :
    (t.filter fun y => f y < f x).card = (t.filter fun y => y < x ∧ f y < f x).card +
      (t.filter fun y => x < y ∧ f y < f x).card := by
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

lemma discOn_split (f : V → W) (x : V) (t : Finset V) :
    discOn f x t = (t.filter fun y => y < x ∧ f x < f y).card + (t.filter fun y => x < y ∧ f y < f x).card := by
  unfold discOn; rw [Finset.filter_or, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_filter]; intro y _ h1 h2; exact absurd (h1.1.trans h2.1) (lt_irrefl _)

lemma cnt_image (f : V → W) (x : V) (t : Finset V) (hf : Set.InjOn f t) :
    cnt (f x) (t.image f) = (t.filter fun y => f y < f x).card := by
  unfold cnt; rw [Finset.filter_image, Finset.card_image_of_injOn (hf.mono fun y hy => (Finset.mem_filter.mp hy).1)]

lemma sgn_mul_sgn_image (f : V → W) {x : V} {t : Finset V} (hx : x ∉ t) (hf : Set.InjOn f (insert x t : Finset V)) :
    sgn x t * sgn (f x) (t.image f) = (-1) ^ discOn f x t := by
  have ht : Set.InjOn f (t : Set V) := hf.mono (by simp)
  have hne : ∀ y ∈ t, f y ≠ f x := fun y hy h =>
    hx (hf (by simp [hy]) (by simp) h ▸ hy)
  unfold sgn; rw [← pow_add, cnt_image f x t ht, cnt, card_lt_splitOn f x t hne, card_elt_splitOn f x t hx,
    discOn_split]
  have : ∀ a b c : ℕ, (-1 : ℤ) ^ (a + b + (a + c)) = (-1) ^ (b + c) := by
    intro a b c; rw [show a + b + (a + c) = (b + c) + 2 * a by ring, pow_add, pow_mul]; simp
  exact this _ _ _

lemma psgnOn_insert (f : V → W) {x : V} {t : Finset V} (hx : x ∉ t) :
    psgnOn f (insert x t) = psgnOn f t * (-1) ^ discOn f x t := by
  rw [psgnOn, psgnOn, invOn_insert f hx, pow_add]

lemma image_erase_of_injOn (f : V → W) {x : V} {s : Finset V} (hf : Set.InjOn f s) (hx : x ∈ s) :
    (s.erase x).image f = (s.image f).erase (f x) := by
  ext w; simp only [Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨y, ⟨hyx, hy⟩, rfl⟩
    exact ⟨fun h => hyx (hf hy hx h), y, hy, rfl⟩
  · rintro ⟨hw, y, hy, rfl⟩
    exact ⟨y, ⟨fun h => hw (h ▸ rfl), hy⟩, rfl⟩

lemma sgn_psgnOn_erase (f : V → W) {x : V} {s : Finset V} (hf : Set.InjOn f s) (hx : x ∈ s) :
    sgn x s * psgnOn f (s.erase x) = psgnOn f s * sgn (f x) (s.image f) := by
  have hxt : x ∉ s.erase x := Finset.notMem_erase x s
  have hins : insert x (s.erase x) = s := Finset.insert_erase hx
  have e1 : sgn x s = sgn x (s.erase x) := (sgn_erase_self x s).symm
  have e2 : psgnOn f s = psgnOn f (s.erase x) * (-1) ^ discOn f x (s.erase x) := by
    conv_lhs => rw [← hins]
    exact psgnOn_insert f hxt
  have e3 : sgn (f x) (s.image f) = sgn (f x) ((s.erase x).image f) := by
    rw [image_erase_of_injOn f hf hx]; exact (sgn_erase_self (f x) _).symm
  have h := sgn_mul_sgn_image f hxt (by rw [hins]; exact hf)
  have hp : sgn (f x) ((s.erase x).image f) * sgn (f x) ((s.erase x).image f) = 1 := sgn_mul_self _ _
  rw [e1, e2, e3, ← h]
  linear_combination (-(sgn x (s.erase x) * psgnOn f (s.erase x))) * hp

/-- relabelling of one generator along `f`; zero where `f` identifies two vertices -/
noncomputable def relabelGenOn (f : V → W) (s : Finset V) : Chain W :=
  if Set.InjOn f (s : Set V) then psgnOn f s • Finsupp.single (s.image f) 1 else 0

/-- relabelling of chains along `f` -/
noncomputable def relabelOn (f : V → W) : Chain V →ₗ[ℤ] Chain W :=
  Finsupp.lsum ℤ fun s => LinearMap.toSpanSingleton ℤ (Chain W) (relabelGenOn f s)

@[simp] lemma relabelOn_single (f : V → W) (s : Finset V) (c : ℤ) :
    relabelOn f (Finsupp.single s c) = c • relabelGenOn f s := by
  simp [relabelOn, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]

lemma relabelGenOn_of_injOn (f : V → W) {s : Finset V} (hf : Set.InjOn f s) :
    relabelGenOn f s = psgnOn f s • Finsupp.single (s.image f) 1 := by
  rw [relabelGenOn, if_pos hf]

lemma relabelOn_eq_sum (f : V → W) (X : Chain V) :
    relabelOn f X = ∑ s ∈ X.support, X s • relabelGenOn f s := by
  conv_lhs => rw [← Finsupp.sum_single X]
  rw [Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun s _ => relabelOn_single f s (X s)

lemma relabelOn_bdryGen (f : V → W) {s : Finset V} (hf : Set.InjOn f s) :
    relabelOn f (bdryGen s) = psgnOn f s • bdryGen (s.image f) := by
  unfold bdryGen
  rw [map_sum, Finset.smul_sum, Finset.sum_image (fun a ha b hb h => hf ha hb h)]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hfe : Set.InjOn f ((s.erase x : Finset V) : Set V) := hf.mono (by simp)
  rw [map_zsmul, relabelOn_single, relabelGenOn_of_injOn f hfe, smul_smul, smul_smul, mul_one, smul_smul,
    sgn_psgnOn_erase f hf hx, image_erase_of_injOn f hf hx]

theorem bdry_relabelOn (f : V → W) {X : Chain V} (hX : ∀ s ∈ X.support, Set.InjOn f (s : Set V)) :
    bdry (relabelOn f X) = relabelOn f (bdry X) := by
  rw [relabelOn_eq_sum, map_sum]
  conv_rhs => rw [← Finsupp.sum_single X, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [map_zsmul, relabelGenOn_of_injOn f (hX s hs), map_zsmul, bdry_single, one_smul, bdry_single, map_zsmul,
    relabelOn_bdryGen f (hX s hs)]

lemma nrm_relabelGenOn_le (f : V → W) (s : Finset V) : nrm (relabelGenOn f s) ≤ 1 := by
  unfold relabelGenOn
  split
  · rw [nrm_smul, nrm_single]; simp [psgnOn, Int.natAbs_pow]
  · simp [nrm]

lemma nrm_relabelOn_le (f : V → W) (X : Chain V) : nrm (relabelOn f X) ≤ nrm X := by
  rw [relabelOn_eq_sum]
  refine (nrm_sum_le _ _).trans ?_
  calc ∑ s ∈ X.support, nrm (X s • relabelGenOn f s) ≤ ∑ s ∈ X.support, (X s).natAbs := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [nrm_smul]
        calc (X s).natAbs * nrm (relabelGenOn f s) ≤ (X s).natAbs * 1 :=
              Nat.mul_le_mul_left _ (nrm_relabelGenOn_le f s)
          _ = (X s).natAbs := mul_one _
    _ = nrm X := rfl

lemma mem_support_relabelOn {f : V → W} {X : Chain V} {t : Finset W} (ht : t ∈ (relabelOn f X).support) :
    ∃ s ∈ X.support, Set.InjOn f (s : Set V) ∧ s.image f = t := by
  by_contra hno
  push Not at hno
  rw [Finsupp.mem_support_iff, relabelOn_eq_sum, Finset.sum_apply'] at ht
  apply ht
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [Finsupp.smul_apply, relabelGenOn]
  split
  · rename_i hinj
    simp only [Finsupp.smul_apply, Finsupp.single_apply, if_neg (hno s hs hinj), smul_zero]
  · simp

lemma invOn_comp (f : V → W) (g : W → V) {s : Finset V} (hgf : ∀ v ∈ s, g (f v) = v) :
    invOn g (s.image f) = invOn f s := by
  unfold invOn
  refine Finset.card_nbij' (fun p => (g p.2, g p.1)) (fun q => (f q.2, f q.1)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product, Finset.mem_image] at h ⊢
    obtain ⟨⟨⟨a', ha', rfl⟩, ⟨b', hb', rfl⟩⟩, h1, h2⟩ := h
    rw [hgf a' ha', hgf b' hb'] at h2 ⊢
    exact ⟨⟨hb', ha'⟩, h2, h1⟩
  · rintro ⟨a, b⟩ h
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product, Finset.mem_image] at h ⊢
    obtain ⟨⟨ha, hb⟩, h1, h2⟩ := h
    rw [hgf a ha, hgf b hb]
    exact ⟨⟨⟨b, hb, rfl⟩, ⟨a, ha, rfl⟩⟩, h2, h1⟩
  · rintro ⟨a, b⟩ h
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product, Finset.mem_image] at h
    obtain ⟨⟨⟨a', ha', rfl⟩, ⟨b', hb', rfl⟩⟩, -⟩ := h
    simp [hgf a' ha', hgf b' hb']
  · rintro ⟨a, b⟩ h
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product] at h
    simp [hgf a h.1.1, hgf b h.1.2]

lemma image_image_of_leftInv (f : V → W) (g : W → V) {s : Finset V} (hgf : ∀ v ∈ s, g (f v) = v) :
    (s.image f).image g = s := by
  ext v; simp only [Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; rw [hgf u hu]; exact hu
  · intro hv; exact ⟨f v, ⟨v, hv, rfl⟩, hgf v hv⟩

/-- `g` undoes `f` on chains supported on simplices where `g ∘ f = id` -/
lemma relabelOn_relabelOn (f : V → W) (g : W → V) {X : Chain V}
    (hgf : ∀ s ∈ X.support, ∀ v ∈ s, g (f v) = v) : relabelOn g (relabelOn f X) = X := by
  rw [relabelOn_eq_sum f X, map_sum]
  conv_rhs => rw [← Finsupp.sum_single X, Finsupp.sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hf : Set.InjOn f (s : Set V) := fun a ha b hb h => by
    rw [← hgf s hs a ha, ← hgf s hs b hb, h]
  have hg : Set.InjOn g ((s.image f : Finset W) : Set W) := by
    rintro _ ha _ hb h
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
    obtain ⟨a, ha, rfl⟩ := ha; obtain ⟨b, hb, rfl⟩ := hb
    rw [hgf s hs a ha, hgf s hs b hb] at h; rw [h]
  have hp : psgnOn g (s.image f) = psgnOn f s := by rw [psgnOn, psgnOn, invOn_comp f g (hgf s hs)]
  rw [map_zsmul, relabelGenOn_of_injOn f hf, map_zsmul, relabelOn_single, relabelGenOn_of_injOn g hg,
    image_image_of_leftInv f g (hgf s hs), hp]
  ext u
  simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  split_ifs
  · linear_combination (X s) * psgnOn_mul_self f s
  · ring

lemma injOn_of_vert {f : V → W} {X : Chain V} (hf : Set.InjOn f (vert X : Set V)) :
    ∀ s ∈ X.support, Set.InjOn f (s : Set V) :=
  fun s hs => hf.mono fun v hv => mem_vert.mpr ⟨s, hs, hv⟩

lemma invFunOn_apply' [Nonempty V] {f : V → W} {A : Set V} (hf : Set.InjOn f A) {v : V} (hv : v ∈ A) :
    Function.invFunOn f A (f v) = v :=
  hf.leftInvOn_invFunOn hv

theorem nrm_relabelOn [Nonempty V] {f : V → W} {X : Chain V} (hf : Set.InjOn f (vert X : Set V)) :
    nrm (relabelOn f X) = nrm X := by
  refine le_antisymm (nrm_relabelOn_le f X) ?_
  have h := nrm_relabelOn_le (Function.invFunOn f (vert X : Set V)) (relabelOn f X)
  rwa [relabelOn_relabelOn f _ fun s hs v hv => invFunOn_apply' hf (mem_vert.mpr ⟨s, hs, hv⟩)] at h

lemma pure_relabelOn {f : V → W} {X : Chain V} {k : ℕ} (hP : Pure k X) : Pure k (relabelOn f X) := by
  intro t ht
  obtain ⟨s, hs, hinj, rfl⟩ := mem_support_relabelOn ht
  rw [Finset.card_image_of_injOn hinj]; exact hP s hs

lemma vert_relabelOn_subset {f : V → W} {X : Chain V} : vert (relabelOn f X) ⊆ (vert X).image f := by
  intro w hw
  obtain ⟨t, ht, hwt⟩ := mem_vert.mp hw
  obtain ⟨s, hs, -, rfl⟩ := mem_support_relabelOn ht
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hwt
  exact Finset.mem_image_of_mem f (mem_vert.mpr ⟨s, hs, hv⟩)

lemma Zvol_relabelOn_le {f : V → W} {X : Chain V} (hX : bdry X = 0) (hP : Pure 3 X)
    (hf : Set.InjOn f (vert X : Set V)) : Zvol (relabelOn f X) ≤ Zvol X := by
  by_cases hV : Nonempty V
  · obtain ⟨x⟩ := hV
    obtain ⟨M, hM, hMn, -, hv⟩ := exists_optimal_tet_fill x hX hP
    have hMf : ∀ s ∈ M.support, Set.InjOn f (s : Set V) := fun s hs =>
      hf.mono fun v hv' => Finset.mem_coe.mpr (hv (mem_vert.mpr ⟨s, hs, hv'⟩))
    calc Zvol (relabelOn f X) ≤ nrm (relabelOn f M) := Zvol_le (by rw [bdry_relabelOn f hMf, hM])
      _ ≤ nrm M := nrm_relabelOn_le f M
      _ = Zvol X := hMn
  · have h0 : X = 0 := by
      ext s; by_contra h
      have := hP s (Finsupp.mem_support_iff.mpr h)
      obtain ⟨v, -⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      exact hV ⟨v⟩
    subst h0; rw [map_zero]; exact ((Zvol_le (map_zero bdry)).trans (le_of_eq nrm_zero)).trans (Nat.zero_le _)

/-- `Zvol` is preserved along a map injective on the vertices of a closed pure 2-chain -/
theorem Zvol_relabelOn [Nonempty V] {f : V → W} {X : Chain V} (hX : bdry X = 0) (hP : Pure 3 X)
    (hf : Set.InjOn f (vert X : Set V)) : Zvol (relabelOn f X) = Zvol X := by
  refine le_antisymm (Zvol_relabelOn_le hX hP hf) ?_
  have hgf : ∀ s ∈ X.support, ∀ v ∈ s, Function.invFunOn f (vert X : Set V) (f v) = v :=
    fun s hs v hv => invFunOn_apply' hf (Finset.mem_coe.mpr (mem_vert.mpr ⟨s, hs, hv⟩))
  have hY : bdry (relabelOn f X) = 0 := by rw [bdry_relabelOn f (injOn_of_vert hf), hX, map_zero]
  have hg : Set.InjOn (Function.invFunOn f (vert X : Set V)) (vert (relabelOn f X) : Set W) := by
    intro a ha b hb h
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vert_relabelOn_subset (Finset.mem_coe.mp ha))
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (vert_relabelOn_subset (Finset.mem_coe.mp hb))
    rw [invFunOn_apply' hf (Finset.mem_coe.mpr hu), invFunOn_apply' hf (Finset.mem_coe.mpr hv)] at h
    rw [h]
  have h := Zvol_relabelOn_le hY (pure_relabelOn hP) hg
  rwa [relabelOn_relabelOn f _ hgf] at h

/-! ## Nets: the global sign -/

lemma image_eq_image_of_injOn {f : V → W} {A s s' : Finset V} (hf : Set.InjOn f (A : Set V)) (hs : s ⊆ A)
    (hs' : s' ⊆ A) (h : s.image f = s'.image f) : s = s' := by
  ext v; constructor
  · intro hv
    obtain ⟨v', hv', he⟩ := Finset.mem_image.mp (h ▸ Finset.mem_image_of_mem f hv)
    rwa [← hf (Finset.mem_coe.mpr (hs' hv')) (Finset.mem_coe.mpr (hs hv)) he]
  · intro hv
    obtain ⟨v', hv', he⟩ := Finset.mem_image.mp (h.symm ▸ Finset.mem_image_of_mem f hv)
    rwa [← hf (Finset.mem_coe.mpr (hs hv')) (Finset.mem_coe.mpr (hs' hv)) he]

/-- the coefficient of a transported chain at the image of a simplex of its support -/
lemma relabelOn_apply_image {f : V → W} {X : Chain V} (hf : Set.InjOn f (vert X : Set V)) {s : Finset V}
    (hs : s ∈ X.support) : relabelOn f X (s.image f) = psgnOn f s * X s := by
  have hsub : ∀ s ∈ X.support, s ⊆ vert X := fun s hs v hv => mem_vert.mpr ⟨s, hs, hv⟩
  rw [relabelOn_eq_sum, Finset.sum_apply', Finset.sum_eq_single_of_mem s hs]
  · rw [Finsupp.smul_apply, relabelGenOn_of_injOn f (injOn_of_vert hf s hs), Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
  · intro s' hs' hne
    rw [Finsupp.smul_apply, relabelGenOn_of_injOn f (injOn_of_vert hf s' hs'), Finsupp.smul_apply,
      Finsupp.single_apply, if_neg (fun h => hne (image_eq_image_of_injOn hf (hsub s' hs') (hsub s hs) h)),
      smul_zero, smul_zero]

lemma unit_of_natAbs {a : ℤ} (h : a.natAbs = 1) : a * a = 1 := by
  rcases Int.natAbs_eq a with h' | h' <;> rw [h', h] <;> norm_num

lemma IsNet.chain_unit {N : Net V} (hN : IsNet N) {t : Finset V} (ht : t ∈ N.σ) : N.chain t * N.chain t = 1 := by
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp ht
  rw [Net.chain_apply_tri hN.inj hg]
  obtain ⟨h1, h2, h3⟩ := hN.distinct g hg
  exact unit_of_natAbs (natAbs_ori_apply h1 h3 h2)

lemma psgnOn_unit (f : V → W) (s : Finset V) : psgnOn f s * psgnOn f s = 1 := psgnOn_mul_self f s

lemma bdryGen_apply_of_not_subset {c e : Finset V} (h : ¬ e ⊆ c) : bdryGen c e = 0 := by
  rw [bdryGen, Finset.sum_apply']
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [Finsupp.smul_apply, Finsupp.single_apply, if_neg, smul_zero]
  rintro rfl; exact h (Finset.erase_subset x c)

lemma exists_erase_eq {e t : Finset V} (he : e ⊆ t) (h2 : e.card = 2) (h3 : t.card = 3) :
    ∃ x ∈ t, t.erase x = e := by
  have hc : (t \ e).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card he; omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
  have hx' : x ∈ t \ e := hx ▸ Finset.mem_singleton_self x
  obtain ⟨hxt, hxe⟩ := Finset.mem_sdiff.mp hx'
  refine ⟨x, hxt, (Finset.eq_of_subset_of_card_le (fun v hv => Finset.mem_erase.mpr ⟨?_, he hv⟩) ?_).symm⟩
  · rintro rfl; exact hxe hv
  · rw [Finset.card_erase_of_mem hxt, h3, h2]

lemma bdryGen_unit {e t : Finset V} (he : e ⊆ t) (h2 : e.card = 2) (h3 : t.card = 3) :
    bdryGen t e * bdryGen t e = 1 := by
  obtain ⟨x, hx, rfl⟩ := exists_erase_eq he h2 h3
  rw [bdryGen_apply_erase_of_mem hx]; exact sgn_mul_self x t

/-- the boundary coefficient at an edge of a closed surface, for a chain carried by its faces -/
lemma bdry_apply_edge {σ : Finset (Finset W)} {Z : Chain W} (hZ : ∀ t ∈ Z.support, t ∈ σ) {e t₁ t₂ : Finset W}
    (h1 : t₁ ∈ σ) (h2 : t₂ ∈ σ) (hne : t₁ ≠ t₂) (huniq : ∀ t ∈ σ, e ⊆ t → t = t₁ ∨ t = t₂) :
    bdry Z e = Z t₁ * bdryGen t₁ e + Z t₂ * bdryGen t₂ e := by
  rw [bdry_apply_eq_sum, Finset.sum_subset (fun t ht => hZ t ht) (fun t _ ht => by
    rw [Finsupp.notMem_support_iff.mp ht, zero_mul]), Finset.sum_eq_add_of_mem t₁ t₂ h1 h2 hne]
  rintro c hc ⟨hc1, hc2⟩
  rw [bdryGen_apply_of_not_subset, mul_zero]
  intro hec
  rcases huniq c hc hec with h | h
  · exact hc1 h
  · exact hc2 h

/-- **Global sign.** For two 6-nets related by `NetIso` along `f`, the chain of the first transported along `f` is
the chain of the second or its negative. -/
theorem relabelOn_chain_eq_pm {N : Net V} {M : Net W} (hN : IsNet N) (hM : IsNet M) {f : V → W}
    (hf : Set.InjOn f (N.verts : Set V)) (hσ : N.σ.image (Finset.image f) = M.σ) :
    relabelOn f N.chain = M.chain ∨ relabelOn f N.chain = -M.chain := by
  have hNv : vert N.chain = N.verts := Net.vert_chain hN.distinct hN.inj
  have hfv : Set.InjOn f (vert N.chain : Set V) := by rw [hNv]; exact hf
  have hNs : N.chain.support = N.σ := Net.support_chain hN.distinct hN.inj
  have hMs : M.chain.support = M.σ := Net.support_chain hM.distinct hM.inj
  set Y := relabelOn f N.chain with hYdef
  have hY : bdry Y = 0 := by rw [hYdef, bdry_relabelOn f (injOn_of_vert hfv), hN.closed, map_zero]
  have hsupp : ∀ t ∈ Y.support, t ∈ M.σ := by
    intro t ht
    obtain ⟨s, hs, -, rfl⟩ := mem_support_relabelOn ht
    rw [hNs] at hs
    rw [← hσ]; exact Finset.mem_image_of_mem _ hs
  have hYu : ∀ t ∈ M.σ, Y t * Y t = 1 := by
    intro t ht
    rw [← hσ] at ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    rw [hYdef, relabelOn_apply_image hfv (hNs ▸ hs)]
    have h1 := psgnOn_unit f s; have h2 := hN.chain_unit hs
    linear_combination (psgnOn f s * psgnOn f s) * h2 + h1
  have hMu : ∀ t ∈ M.σ, M.chain t * M.chain t = 1 := fun t ht => hM.chain_unit ht
  have hMsupp : ∀ t ∈ M.chain.support, t ∈ M.σ := fun t ht => hMs ▸ ht
  have hcs : IsClosedSurface M.σ := hM.sphere.toClosedSurface
  obtain ⟨δ, hδ⟩ : ∃ δ : M.σ → ℤ, ∀ t : M.σ, Y t = δ t * M.chain t :=
    ⟨fun t => Y t * M.chain t, fun t => by rw [mul_assoc, hMu t t.2, mul_one]⟩
  have hconst : ∀ a b : M.σ, (dualGraph M.σ).Adj a b → δ a = δ b := by
    intro a b hab
    obtain ⟨hne, e, he, hea, heb⟩ := (dualGraph_adj).mp hab
    obtain ⟨t₁, h1, t₂, h2, hne12, he1, he2, huniq⟩ := exists_two_faces hcs he
    have hne' : (a : Finset W) ≠ b := fun h => hne (Subtype.ext h)
    have huniq' : ∀ t ∈ M.σ, e ⊆ t → t = a ∨ t = b := by
      intro t ht het
      rcases huniq a a.2 hea with ha | ha <;> rcases huniq b b.2 heb with hb | hb <;>
        rcases huniq t ht het with h | h
      all_goals first
        | exact absurd (ha.trans hb.symm) hne'
        | exact Or.inl (h.trans ha.symm)
        | exact Or.inr (h.trans hb.symm)
    have hYe := bdry_apply_edge hsupp a.2 b.2 hne' huniq'
    have hMe := bdry_apply_edge hMsupp a.2 b.2 hne' huniq'
    rw [hY, Finsupp.zero_apply] at hYe
    rw [hM.closed, Finsupp.zero_apply] at hMe
    have hc2 := card_of_mem_edgesOf he
    have hba := bdryGen_unit hea hc2 (hcs.pure _ a.2)
    have hYa := hδ a; have hYb := hδ b
    have hma := hMu a a.2
    have key : (δ a - δ b) * (M.chain a * bdryGen a e) = 0 := by
      rw [hYa, hYb] at hYe
      linear_combination δ b * hMe - hYe
    rcases mul_eq_zero.mp key with h | h
    · linarith
    · have : M.chain a * bdryGen a e * (M.chain a * bdryGen a e) = 1 := by
        linear_combination (bdryGen a e * bdryGen a e) * hma + hba
      rw [h, zero_mul] at this; exact absurd this zero_ne_one
  obtain ⟨t₀, ht₀⟩ := hM.sphere.nonempty
  have hall : ∀ t : M.σ, δ t = δ ⟨t₀, ht₀⟩ := fun t =>
    const_of_adj_of_reachable hconst (dualGraph_preconnected hcs t ⟨t₀, ht₀⟩)
  have hδ0 : δ ⟨t₀, ht₀⟩ * δ ⟨t₀, ht₀⟩ = 1 := by
    have h1 := hYu t₀ ht₀; have h2 := hMu t₀ ht₀; have h3 := hδ ⟨t₀, ht₀⟩
    linear_combination (-(δ ⟨t₀, ht₀⟩ * δ ⟨t₀, ht₀⟩)) * h2 - (δ ⟨t₀, ht₀⟩ * M.chain t₀ + Y t₀) * h3 + h1
  have hext : ∀ ε : ℤ, δ ⟨t₀, ht₀⟩ = ε → Y = ε • M.chain := by
    intro ε hε
    ext t
    rw [Finsupp.smul_apply, smul_eq_mul]
    by_cases ht : t ∈ M.σ
    · rw [hδ ⟨t, ht⟩, hall ⟨t, ht⟩, hε]
    · have h1 : Y t = 0 := Finsupp.notMem_support_iff.mp fun h => ht (hsupp t h)
      have h2 : M.chain t = 0 := Finsupp.notMem_support_iff.mp fun h => ht (hMsupp t h)
      rw [h1, h2, mul_zero]
  rcases mul_self_eq_one_iff.mp hδ0 with h | h
  · left; rw [hext 1 h, one_smul]
  · right; rw [hext (-1) h, neg_one_smul]

/-- **Tetvol is invariant under net isomorphism.** -/
theorem tetvol_eq_of_injOn {N : Net V} {M : Net W} (hN : IsNet N) (hM : IsNet M) {f : V → W}
    (hf : Set.InjOn f (N.verts : Set V)) (hσ : N.σ.image (Finset.image f) = M.σ) : tetvol N = tetvol M := by
  haveI : Nonempty V := ⟨hN.verts_nonempty.choose⟩
  have hNv : vert N.chain = N.verts := Net.vert_chain hN.distinct hN.inj
  have hZ := Zvol_relabelOn (f := f) hN.closed (Net.pure_chain hN) (by rw [hNv]; exact hf)
  rw [tetvol, tetvol, ← hZ]
  rcases relabelOn_chain_eq_pm hN hM hf hσ with h | h <;> rw [h]
  rw [Zvol_neg]

theorem Census.NetIso.tetvol_eq {N : Net V} {M : Net W} (hN : IsNet N) (hM : IsNet M) (h : Census.NetIso N M) :
    tetvol N = tetvol M := by
  obtain ⟨f, hf, -, hσ⟩ := h
  exact tetvol_eq_of_injOn hN hM hf hσ

theorem Census.NetIso.shortfall_eq {N : Net V} {M : Net W} (hN : IsNet N) (hM : IsNet M)
    (h : Census.NetIso N M) : shortfall N = shortfall M := by
  rw [shortfall, shortfall, h.tetvol_eq hN hM, h.card_verts]

/-! ## Tests of the sign (spec M1) -/

/-- a map exchanging 0 and 1 reverses the face {0,1,2}; one exchanging 0 and 3 keeps {1,2,3}; a 3-cycle keeps it -/
example : psgnOn (fun x : Fin 4 => if x = 0 then 1 else if x = 1 then 0 else x) {0, 1, 2} = -1 := by decide
example : psgnOn (fun x : Fin 4 => if x = 0 then 3 else if x = 3 then 0 else x) {1, 2, 3} = 1 := by decide
example : psgnOn (fun x : Fin 4 => if x = 0 then 1 else if x = 1 then 2 else if x = 2 then 0 else x) {0, 1, 2} = 1 := by
  decide
/-- a map that is not injective on the face sends it to zero -/
example : relabelGenOn (fun _ : Fin 4 => (0 : Fin 4)) {0, 1, 2} = 0 := by
  rw [relabelGenOn, if_neg]; intro h; exact absurd (h (by simp) (by simp) rfl : (0 : Fin 4) = 1) (by decide)

end Tetvol
