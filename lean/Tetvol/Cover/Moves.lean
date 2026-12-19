import Tetvol.Cover.WF

/-! # The two moves on σ, and membership in `children` (spec notes/lean-spec-L7-coverage.md §3–§4) -/

namespace Tetvol
open Taut Census TetvolCore.Cover

lemma σ_netOf (F : List Face) : (netOf F).σ = F.toFinset.image tri := rfl

/-- erasing a stored triple removes exactly its vertex set from σ -/
lemma σ_erase' {F : List Face} (hnd : F.Nodup) (hinj : ∀ s ∈ F, ∀ t ∈ F, tri s = tri t → s = t) {t : Face}
    (ht : t ∈ F) : (F.erase t).toFinset.image tri = (F.toFinset.image tri).erase (tri t) := by
  ext s
  simp only [Finset.mem_image, List.mem_toFinset, hnd.mem_erase_iff, Finset.mem_erase]
  constructor
  · rintro ⟨u, ⟨hut, hu⟩, rfl⟩
    exact ⟨fun e => hut (hinj u hu t ht e), u, hu, rfl⟩
  · rintro ⟨hne, u, hu, rfl⟩
    exact ⟨u, ⟨fun e => hne (e ▸ rfl), hu⟩, rfl⟩

lemma σ_erase {V : ℕ} {F : List Face} (h : WF V F) {t : Face} (ht : t ∈ F) :
    (F.erase t).toFinset.image tri = (F.toFinset.image tri).erase (tri t) := σ_erase' h.nodup h.triInj ht

/-- **σ of `ins3`.** -/
theorem σ_ins3 {V : ℕ} {F : List Face} (h : WF V F) {t : Face} (ht : t ∈ F) :
    (netOf (ins3 V F t)).σ = ((netOf F).σ.erase (tri t)) ∪
      {tri (t.1, t.2.1, V), tri (t.2.1, t.2.2, V), tri (t.2.2, t.1, V)} := by
  rw [σ_netOf, σ_netOf, ins3, List.toFinset_append, Finset.image_union, σ_erase h ht]
  congr 1
  simp

/-- the triple of distinct labels has the faces at a new vertex `w` over its three edges -/
lemma tri_pairs {a b c w : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({tri (a, b, w), tri (b, c, w), tri (c, a, w)} : Finset (Finset ℕ)) =
      ((tri (a, b, c)).powersetCard 2).image (insert w) := by
  have hp : (tri (a, b, c)).powersetCard 2 = {{a, b}, {b, c}, {c, a}} := by
    apply (Finset.eq_of_subset_of_card_le _ _).symm
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩ <;>
        simp [tri, Finset.subset_iff, *, Ne.symm hac]
    · rw [Finset.card_powersetCard]
      simp only [tri]
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
      have h1 : ({a, b} : Finset ℕ) ≠ {b, c} := by
        intro e; have : a ∈ ({b, c} : Finset ℕ) := e ▸ (by simp); simp [hab, hac] at this
      have h2 : ({a, b} : Finset ℕ) ≠ {c, a} := by
        intro e; have : b ∈ ({c, a} : Finset ℕ) := e ▸ (by simp); simp [hbc, Ne.symm hab] at this
      have h3 : ({b, c} : Finset ℕ) ≠ {c, a} := by
        intro e; have : b ∈ ({c, a} : Finset ℕ) := e ▸ (by simp); simp [hbc, Ne.symm hab] at this
      rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]; rfl
  have rot : ∀ p q r : ℕ, ({p, q, r} : Finset ℕ) = {r, p, q} := fun p q r => by
    rw [Finset.pair_comm q r, Finset.insert_comm]
  rw [hp]
  simp only [Finset.image_insert, Finset.image_singleton, tri, rot]

/-! ## `unflat` -/

lemma two_le_countP {F : List Face} (hnd : F.Nodup) {p : Face → Bool} {g g' : Face} (hg : g ∈ F) (hg' : g' ∈ F)
    (hne : g ≠ g') (hp : p g = true) (hp' : p g' = true) : 2 ≤ F.countP p := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
  have : ({g, g'} : Finset Face) ⊆ (F.filter p).toFinset := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> simp [*]
  exact (Finset.card_pair hne).symm.le.trans (Finset.card_le_card this)

/-- under `WF`, a dart is in exactly one triple, which `find?` returns -/
lemma find_dart {V : ℕ} {F : List Face} (h : WF V F) {g : Face} (hg : g ∈ F) {a b : ℕ}
    (hd : hasDart g a b = true) : F.find? (hasDart · a b) = some g := by
  obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.mp ((List.find?_isSome (p := fun x => hasDart x a b)).mpr ⟨g, hg, hd⟩)
  have m' := List.mem_of_find?_eq_some hg'
  have d' := List.find?_some hg'
  rw [hg']
  by_contra hne
  have hne : g ≠ g' := fun e => hne (e ▸ rfl)
  -- a triple with the opposite dart, whose count of `a → b` is one
  have c1 := h.dart g hg a b hd
  obtain ⟨g2, hg2, hd2⟩ : ∃ g2 ∈ F, hasDart g2 b a = true := by
    by_contra hno; push Not at hno
    rw [List.countP_eq_zero.mpr (fun x hx => by simpa using hno x hx)] at c1; exact absurd c1 (by decide)
  have c2 := h.dart g2 hg2 b a hd2
  have := two_le_countP (p := fun x => hasDart x a b) h.nodup hg m' hne hd d'
  omega

lemma not_both_darts {t : Face} (hd : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) {y z : ℕ}
    (h1 : hasDart t y z = true) (h2 : hasDart t z y = true) : False := by
  rcases hasDart_cases h1 with e | e | e <;> rcases hasDart_cases h2 with e' | e' | e' <;>
    simp only [Prod.mk.injEq] at e e' <;> omega

/-- the vertex set of a triple with a dart `a → b` -/
lemma tri_third {t : Face} (hd : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) {a b : ℕ}
    (h : hasDart t a b = true) : tri t = {a, b, third t a b} := by
  obtain ⟨t1, t2, t3⟩ := t
  rcases hasDart_cases h with e | e | e <;> simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl⟩ := e <;>
    simp only [third, tri] at hd ⊢ <;> simp [hd.1, hd.2.1, hd.2.2, Ne.symm hd.1] <;>
    ext v <;> simp <;> tauto

lemma third_comm (t : Face) (a b : ℕ) : third t a b = third t b a := by
  simp only [third, Bool.and_comm]

/-- **`unflat` under `WF`.** -/
theorem unflat_eq {V : ℕ} {F : List Face} (h : WF V F) {g1 g2 : Face} (hg1 : g1 ∈ F) (hg2 : g2 ∈ F) {y z : ℕ}
    (hd1 : hasDart g1 y z = true) (hd2 : hasDart g2 z y = true) :
    unflat V F y z = some ((F.erase g1).erase g2 ++
      [(V, z, third g1 y z), (V, third g1 y z, y), (V, y, third g2 y z), (V, third g2 y z, z)]) := by
  simp only [unflat, find_dart h hg1 hd1, find_dart h hg2 hd2]

/-- **σ of `unflat`.** -/
theorem σ_unflat {V : ℕ} {F : List Face} (h : WF V F) {g1 g2 : Face} (hg1 : g1 ∈ F) (hg2 : g2 ∈ F) {y z : ℕ}
    (hd1 : hasDart g1 y z = true) (hd2 : hasDart g2 z y = true) :
    (netOf ((F.erase g1).erase g2 ++
      [(V, z, third g1 y z), (V, third g1 y z, y), (V, y, third g2 y z), (V, third g2 y z, z)])).σ =
      (((netOf F).σ.erase (tri g1)).erase (tri g2)) ∪
      {tri (V, z, third g1 y z), tri (V, third g1 y z, y), tri (V, y, third g2 y z), tri (V, third g2 y z, z)} := by
  have hne : g1 ≠ g2 := by
    rintro rfl; exact not_both_darts (h.dist g1 hg1) hd1 hd2
  have hg2' : g2 ∈ F.erase g1 := (h.nodup.mem_erase_iff).mpr ⟨Ne.symm hne, hg2⟩
  rw [σ_netOf, σ_netOf, List.toFinset_append, Finset.image_union,
    σ_erase' (h.nodup.erase _) (fun s hs t ht => h.triInj s (List.mem_of_mem_erase hs) t (List.mem_of_mem_erase ht))
      hg2', σ_erase h hg1]
  congr 1
  simp

/-! ## Membership in `children` -/

lemma deg_table {F : List Face} {V v : ℕ} (hv : v < V) :
    (((List.range V).map (degL F)).toArray[v]?.getD 7) = degL F v := by
  simp [hv]

theorem ins3_mem_children {V : ℕ} {F : List Face} (h : WF V F) {t : Face} (ht : t ∈ F)
    (h1 : degL F t.1 ≤ 5) (h2 : degL F t.2.1 ≤ 5) (h3 : degL F t.2.2 ≤ 5) : ins3 V F t ∈ children V F := by
  obtain ⟨l1, l2, l3⟩ := h.lt t ht
  simp only [children]
  refine List.mem_append_left _ (List.mem_filterMap.mpr ⟨t, ht, ?_⟩)
  simp [h1, h2, h3, l1, l2, l3]

theorem unflat_mem_children {V : ℕ} {F : List Face} (h : WF V F) {g1 g2 : Face} (hg1 : g1 ∈ F) (hg2 : g2 ∈ F)
    {y z : ℕ} (hyz : y < z) (hd1 : hasDart g1 y z = true) (hd2 : hasDart g2 z y = true)
    (hp : degL F (third g1 y z) ≤ 5) (hq : degL F (third g2 y z) ≤ 5) :
    ((F.erase g1).erase g2 ++
      [(V, z, third g1 y z), (V, third g1 y z, y), (V, y, third g2 y z), (V, third g2 y z, z)]) ∈ children V F := by
  have lt3 : ∀ {t : Face}, t ∈ F → ∀ a b, third t a b < V := by
    intro t ht a b
    obtain ⟨l1, l2, l3⟩ := h.lt t ht
    simp only [third]; split_ifs <;> assumption
  have hedge : (y, z) ∈ edges F := by
    simp only [edges, List.mem_flatMap, List.mem_filter]
    refine ⟨g1, hg1, ?_, by simpa using hyz⟩
    rcases hasDart_cases hd1 with e | e | e <;> simp [← e]
  simp only [children]
  refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨(y, z), hedge, ?_⟩)
  simp only [find_dart h hg1 hd1, find_dart h hg2 hd2, deg_table (lt3 hg1 y z), deg_table (lt3 hg2 y z), hp, hq,
    decide_true, Bool.and_self, if_true, unflat_eq h hg1 hg2 hd1 hd2]

end Tetvol
