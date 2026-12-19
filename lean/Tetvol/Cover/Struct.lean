import Tetvol.Cover.Star3

/-! # The structural theorem (spec notes/lean-spec-L7-coverage.md §2)

Every 6-net with at least 5 vertices has a vertex of degree 3 whose removal is a 6-net with one vertex fewer, or no
vertex of degree 3 and a vertex of degree 4 with a flattening that is a 6-net with one vertex fewer, or minimum degree
at least 5. -/

namespace Tetvol
open Taut

variable {V : Type*} [LinearOrder V]
set_option linter.unusedSectionVars false

/-- a set closed under the adjacency of a graph contains everything reachable from its points -/
lemma reach_mem {G : SimpleGraph V} {S : Set V} (hS : ∀ u w, u ∈ S → G.Adj u w → w ∈ S) {a b : V}
    (h : G.Reachable a b) (ha : a ∈ S) : b ∈ S := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ha
  | cons hadj _ ih => exact ih (hS _ _ ha hadj)

/-- two known faces at an edge are all the faces at it -/
lemma IsNet.faces_at_edge {N : Net V} (hN : IsNet N) {u w p r : V} (huw : u ≠ w) (hpu : p ≠ u) (hpw : p ≠ w)
    (hru : r ≠ u) (hrw : r ≠ w) (hpr : p ≠ r) (h1 : ({u, w, p} : Finset V) ∈ N.σ)
    (h2 : ({u, w, r} : Finset V) ∈ N.σ) :
    ∀ t ∈ N.σ, u ∈ t → w ∈ t → t = {u, w, p} ∨ t = {u, w, r} := by
  obtain ⟨q, -, -, -, -, hq⟩ := hN.other_face huw hpu hpw h1
  have hr : ({u, w, r} : Finset V) = {u, w, q} := by
    rcases hq _ h2 (by simp) (by simp) with h | h
    · exfalso
      have : r ∈ ({u, w, p} : Finset V) := h ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h' | h' | h'
      · exact hru h'
      · exact hrw h'
      · exact hpr h'.symm
    · exact h
  intro t ht hut hwt
  rcases hq t ht hut hwt with h | h
  · exact Or.inl h
  · exact Or.inr (h.trans hr.symm)

/-- if `abc` is a face beside a degree-3 star `x a b c`, every face at `a` is one of `xab`, `xca`, `abc` -/
lemma faces_at_a {N : Net V} (hN : IsNet N) {x a b c : V} (h : Star3 N x a b c)
    (habc : ({a, b, c} : Finset V) ∈ N.σ) {t : Finset V} (ht : t ∈ N.σ) (hat : a ∈ t) :
    t = {x, a, b} ∨ t = {x, c, a} ∨ t = {a, b, c} := by
  obtain ⟨m1, m2, m3⟩ := Star3.mem_σ hN h
  obtain ⟨⟨hxa, hxb, hxc, hab, hac, hbc⟩, -⟩ := h
  have s1 : ({x, a, b} : Finset V) = {a, x, b} := Finset.insert_comm _ _ _
  have t213 : ∀ p q r : V, ({p, q, r} : Finset V) = {q, p, r} := fun p q r => Finset.insert_comm p q {r}
  have s2 : ({x, c, a} : Finset V) = {a, x, c} := by rw [tri132, t213]
  have s3 : ({x, a, b} : Finset V) = {a, b, x} := by rw [t213, tri132]
  have s4 : ({x, c, a} : Finset V) = {a, c, x} := by rw [tri132, t213, tri132]
  have s5 : ({a, b, c} : Finset V) = {a, c, b} := tri132 a b c
  -- the faces at the edges `a x`, `a b`, `a c`
  have ex := hN.faces_at_edge hxa.symm hab.symm (Ne.symm hxb) hac.symm (Ne.symm hxc) hbc (s1 ▸ m1) (s2 ▸ m3)
  have eb := hN.faces_at_edge hab hxa hxb hac.symm hbc.symm hxc (s3 ▸ m1) habc
  have ec := hN.faces_at_edge hac hxa hxc hab.symm hbc hxb (s4 ▸ m3) (s5 ▸ habc)
  -- the faces containing `a` and one of `x, b, c`
  have known : ∀ s ∈ N.σ, a ∈ s → (x ∈ s ∨ b ∈ s ∨ c ∈ s) →
      s = {x, a, b} ∨ s = {x, c, a} ∨ s = {a, b, c} := by
    intro s hs has hm
    rcases hm with hm | hm | hm
    · rcases ex s hs has hm with e | e
      · exact Or.inl (e.trans s1.symm)
      · exact Or.inr (Or.inl (e.trans s2.symm))
    · rcases eb s hs has hm with e | e
      · exact Or.inl (e.trans s3.symm)
      · exact Or.inr (Or.inr e)
    · rcases ec s hs has hm with e | e
      · exact Or.inr (Or.inl (e.trans s4.symm))
      · exact Or.inr (Or.inr (e.trans s5.symm))
  by_cases hm : x ∈ t ∨ b ∈ t ∨ c ∈ t
  · exact known t ht hat hm
  exfalso
  simp only [not_or] at hm
  obtain ⟨u, w, hua, hwa, huw, rfl⟩ := hN.face_eq ht hat
  -- the link of `a` is connected, but `{x, b, c}` is closed in it and misses `u`
  have hav : a ∈ vertsOf N.σ := mem_vertsOf.mpr ⟨_, m1, by simp⟩
  have lmem : ∀ {s : Finset V} {v : V}, s ∈ N.σ → a ∈ s → v ∈ s → v ≠ a → v ∈ linkVerts N.σ a :=
    fun hs has hv hva => Finset.mem_erase.mpr ⟨hva, mem_vertsOf.mpr ⟨_, Finset.mem_filter.mpr ⟨hs, has⟩, hv⟩⟩
  have hxL := lmem m1 (by simp) (by simp) hxa
  have huL := lmem ht (by simp) (by simp) hua
  have hreach := hN.sphere.linkConn a hav x hxL u huL
  have hcl : ∀ y z, y ∈ ({x, b, c} : Set V) → (linkGraph N.σ a).Adj y z → z ∈ ({x, b, c} : Set V) := by
    rintro y z hy ⟨hyz, hf⟩
    have hza : z ≠ a := by
      intro hza; rw [hza] at hf
      have h3 := hN.sphere.pure _ hf
      have hle : ({a, y, a} : Finset V).card ≤ 2 :=
        (Finset.card_le_card (t := {a, y}) (by intro v hv; simp at hv ⊢; tauto)).trans Finset.card_le_two
      omega
    have hy' : x ∈ ({a, y, z} : Finset V) ∨ b ∈ ({a, y, z} : Finset V) ∨ c ∈ ({a, y, z} : Finset V) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl <;> simp
    have hzs : z ∈ ({a, y, z} : Finset V) := by simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases known _ hf (by simp) hy' with e | e | e
    · rw [e] at hzs; simp only [Finset.mem_insert, Finset.mem_singleton] at hzs
      rcases hzs with h | h | h
      · exact Or.inl h
      · exact absurd h hza
      · exact Or.inr (Or.inl h)
    · rw [e] at hzs; simp only [Finset.mem_insert, Finset.mem_singleton] at hzs
      rcases hzs with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact absurd h hza
    · rw [e] at hzs; simp only [Finset.mem_insert, Finset.mem_singleton] at hzs
      rcases hzs with h | h | h
      · exact absurd h hza
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  have := reach_mem hcl hreach (by simp)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
  rcases this with h' | h' | h'
  · exact hm.1 (h' ▸ by simp)
  · exact hm.2.1 (h' ▸ by simp)
  · exact hm.2.2 (h' ▸ by simp)

lemma Star3.rotate {N : Net V} {x a b c : V} (h : Star3 N x a b c) : Star3 N x b c a := by
  obtain ⟨⟨hxa, hxb, hxc, hab, hac, hbc⟩, hS⟩ := h
  exact ⟨⟨hxb, hxc, hxa, hbc, hab.symm, hac.symm⟩, by rw [hS]; abel⟩

/-- **At a vertex of degree 3 of a 6-net with at least 5 vertices, the link triangle is not a face.** Otherwise the
four faces `xab, xbc, xca, abc` contain every face at `x, a, b, c`, so these four vertices are closed under adjacency
and, the net being connected, are all its vertices. -/
theorem Star3.abc_notMem {N : Net V} (hN : IsNet N) {x a b c : V} (h : Star3 N x a b c)
    (hV : 5 ≤ N.verts.card) : ({a, b, c} : Finset V) ∉ N.σ := by
  intro habc
  have hF := Star3.faces_at hN h
  have t213 : ∀ p q r : V, ({p, q, r} : Finset V) = {q, p, r} := fun p q r => Finset.insert_comm p q {r}
  have h1 := h.rotate
  have h2 := h1.rotate
  have habc1 : ({b, c, a} : Finset V) ∈ N.σ := by rw [tri132, t213]; exact habc
  have habc2 : ({c, a, b} : Finset V) ∈ N.σ := by rw [t213, tri132]; exact habc
  set S : Finset V := {x, a, b, c} with hS
  have sub3 : ∀ p q r : V, p ∈ S → q ∈ S → r ∈ S → ({p, q, r} : Finset V) ⊆ S := by
    intro p q r hp hq hr v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have xS : x ∈ S := by simp [hS]
  have aS : a ∈ S := by simp [hS]
  have bS : b ∈ S := by simp [hS]
  have cS : c ∈ S := by simp [hS]
  have hsub : ∀ t ∈ N.σ, ∀ s ∈ S, s ∈ t → t ⊆ S := by
    intro t ht s hs hst
    simp only [hS, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · have : t ∈ N.σ.filter (s ∈ ·) := Finset.mem_filter.mpr ⟨ht, hst⟩
      rw [hF] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · exact sub3 _ _ _ xS aS bS
      · exact sub3 _ _ _ xS bS cS
      · exact sub3 _ _ _ xS cS aS
    · rcases faces_at_a hN h habc ht hst with rfl | rfl | rfl
      · exact sub3 _ _ _ xS aS bS
      · exact sub3 _ _ _ xS cS aS
      · exact sub3 _ _ _ aS bS cS
    · rcases faces_at_a hN h1 habc1 ht hst with rfl | rfl | rfl
      · exact sub3 _ _ _ xS bS cS
      · exact sub3 _ _ _ xS aS bS
      · exact sub3 _ _ _ bS cS aS
    · rcases faces_at_a hN h2 habc2 ht hst with rfl | rfl | rfl
      · exact sub3 _ _ _ xS cS aS
      · exact sub3 _ _ _ xS bS cS
      · exact sub3 _ _ _ cS aS bS
  have hcl : ∀ u w, u ∈ (S : Set V) → (skel N.σ).Adj u w → w ∈ (S : Set V) := by
    rintro u w hu ⟨-, he⟩
    obtain ⟨t, ht, hsub', -⟩ := mem_edgesOf.mp he
    exact hsub t ht u hu (hsub' (by simp)) (hsub' (by simp))
  have hx : x ∈ N.verts := mem_vertsOf.mpr ⟨_, (Star3.mem_σ hN h).1, by simp⟩
  have hverts : N.verts ⊆ S := fun v hv => reach_mem hcl (hN.sphere.conn x hx v hv) xS
  have := Finset.card_le_card hverts
  have h4 : S.card ≤ 4 := Finset.card_le_four
  omega

/-- every used vertex of a 6-net has degree at least 3 -/
lemma IsNet.three_le_deg {N : Net V} (hN : IsNet N) {v : V} (hv : v ∈ N.verts) : 3 ≤ N.deg v := by
  rw [hN.deg_eq_card_link hv]; exact three_le_card_linkVerts hN.sphere hv

/-- **The structural theorem.** A 6-net with at least 5 vertices has a vertex of degree 3 whose removal is a 6-net
with one vertex fewer, or a vertex of degree 4 with a flattening along a free diagonal that is a 6-net with one vertex
fewer, or minimum degree at least 5. -/
theorem IsNet.structural {N : Net V} (hN : IsNet N) (h5 : 5 ≤ N.verts.card) :
    (∃ x a b c, Star3 N x a b c ∧ ({a, b, c} : Finset V) ∉ N.σ ∧ IsNet (N.flat3 x a b c) ∧
      (N.flat3 x a b c).verts.card + 1 = N.verts.card) ∨
    (∃ x y p z q, Star4 N x y p z q ∧ ¬ N.Adj y z ∧ IsNet (N.flatAt x y p z q) ∧
      (N.flatAt x y p z q).verts.card + 1 = N.verts.card) ∨
    (∀ v ∈ N.verts, 5 ≤ N.deg v) := by
  by_cases h3 : ∃ x ∈ N.verts, N.deg x = 3
  · obtain ⟨x, hx, hx3⟩ := h3
    obtain ⟨a, b, c, hs⟩ := hN.exists_star3 hx hx3
    have habc := hs.abc_notMem hN h5
    refine Or.inl ⟨x, a, b, c, hs, habc, isNet_flat3 hN hs habc, ?_⟩
    rw [verts_flat3 hN hs, Finset.card_erase_of_mem hx]
    omega
  by_cases h4 : ∃ x ∈ N.verts, N.deg x = 4
  · obtain ⟨x, hx, hx4⟩ := h4
    obtain ⟨y₀, p₀, z₀, q₀, hs₀⟩ := hN.exists_star4 hx hx4
    obtain ⟨y, p, z, q, hs, hfree⟩ : ∃ y p z q, Star4 N x y p z q ∧ ¬ N.Adj y z := by
      rcases Star4.free_diag hN hs₀ with h1 | h1
      · exact ⟨y₀, p₀, z₀, q₀, hs₀, h1⟩
      · exact ⟨p₀, z₀, q₀, y₀, hs₀.rotate, h1⟩
    refine Or.inr (Or.inl ⟨x, y, p, z, q, hs, hfree, isNet_flatAt hN hs hfree, ?_⟩)
    rw [verts_flatAt hN hs, Finset.card_erase_of_mem hx]
    omega
  refine Or.inr (Or.inr fun v hv => ?_)
  have := hN.three_le_deg hv
  by_contra hlt
  push Not at h3 h4
  have := h3 v hv
  have := h4 v hv
  omega

/-- a 6-net has at least 4 vertices -/
lemma IsNet.four_le_card {N : Net V} (hN : IsNet N) : 4 ≤ N.verts.card := by
  classical
  obtain ⟨t, ht⟩ : N.σ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h0
    have := hN.sphere.euler
    simp [h0, vertsOf, edgesOf] at this
  obtain ⟨v, hv⟩ : t.Nonempty := by rw [← Finset.card_pos, hN.sphere.pure t ht]; omega
  have hvv : v ∈ N.verts := mem_vertsOf.mpr ⟨t, ht, hv⟩
  have h3 := hN.three_le_deg hvv
  rw [hN.deg_eq_card_link hvv] at h3
  have hsub : insert v (linkVerts N.σ v) ⊆ N.verts := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hvv
    · obtain ⟨s, hs, hws⟩ := mem_vertsOf.mp (Finset.mem_erase.mp hw).2
      exact mem_vertsOf.mpr ⟨s, (Finset.mem_filter.mp hs).1, hws⟩
  have := Finset.card_le_card hsub
  have hnot : v ∉ linkVerts N.σ v := fun h => (Finset.mem_erase.mp h).1 rfl
  rw [Finset.card_insert_of_notMem hnot] at this
  omega

/-- a 6-net of minimum degree 5 has at least 12 vertices -/
lemma IsNet.twelve_le_card {N : Net V} (hN : IsNet N) (h5 : ∀ v ∈ N.verts, 5 ≤ N.deg v) : 12 ≤ N.verts.card := by
  have hs := hN.sum_deg_add
  have : ∑ v ∈ N.verts, N.deg v ≤ ∑ v ∈ N.verts, 6 := Finset.sum_le_sum fun v _ => hN.maxdeg v
  have h5s : ∑ v ∈ N.verts, 5 ≤ ∑ v ∈ N.verts, N.deg v := Finset.sum_le_sum h5
  simp only [Finset.sum_const, smul_eq_mul] at this h5s
  omega

end Tetvol
