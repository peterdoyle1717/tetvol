import Tetvol.LocLab

/-!
# The child of a move as a numbered 6-net (spec notes/lean-spec-L3-M3-locality.md §4 (iii)–(iv))

`ψ` (the table, else the lattice shift) maps the parent's vertices other than `B v` injectively into the child's
domain (`psi_dom`, `psi_inj`), given the table facts that `resOK` checks (`TabFacts`). The relabelling
`g = labS′ ∘ ψ ∘ labS⁻¹` then carries the flattened parent onto the child up to rotation (`child_net`).
-/

namespace Tetvol
open Taut TetvolCore

section psi
variable {p q : ℕ}

/-- the table facts of a result (from `resOK`): keys and values without repetition, values in the child cap's
range, keys exactly the bottom cap's other vertices and the lattice points of levels in `(0, Δ]` -/
structure TabFacts (p q : ℕ) (nX nX' v : ℕ) (Δ : ℤ) (tab : List (SV × ℕ)) : Prop where
  knd : (tab.map (·.1)).Nodup
  vnd : (tab.map (·.2)).Nodup
  vlt : ∀ e ∈ tab, e.2 < nX'
  kin : ∀ k ∈ tab.map (·.1), (∃ i, k = .B i) ∨ (∃ x y, k = .L x y ∧ level p q (x, y) ≤ Δ)
  kB : ∀ i, i < nX → i ≠ v → SV.B i ∈ tab.map (·.1)
  kL : ∀ x y, Red p q (x, y) → 0 < level p q (x, y) → level p q (x, y) ≤ Δ → SV.L x y ∈ tab.map (·.1)

lemma psi_of_mem {tab : List (SV × ℕ)} (hk : (tab.map (·.1)).Nodup) {δ : ℤ × ℤ} {s : SV} {n : ℕ}
    (h : (s, n) ∈ tab) : psi p q tab δ s = .B n := by
  rcases hf : tab.find? (fun e => e.1 == s) with _ | e
  · have := List.find?_eq_none.1 hf (s, n) h
    simp at this
  · have he := List.mem_of_find?_eq_some hf
    have hes : e.1 = s := beq_iff_eq.1 (List.find?_some (p := fun e : SV × ℕ => e.1 == s) (l := tab) hf)
    have : e = (s, n) := List.inj_on_of_nodup_map hk he h hes
    subst this
    simp only [psi, hf, Option.map_some]

lemma exists_of_mem_keys {tab : List (SV × ℕ)} {s : SV} (h : s ∈ tab.map (·.1)) : ∃ n, (s, n) ∈ tab := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
  exact ⟨e.2, he⟩

/-- `ψ` of a vertex: a table value, or the shift off the table -/
lemma psi_cases {tab : List (SV × ℕ)} (hk : (tab.map (·.1)).Nodup) (δ : ℤ × ℤ) (s : SV) :
    (∃ n, (s, n) ∈ tab ∧ psi p q tab δ s = .B n) ∨
      (s ∉ tab.map (·.1) ∧ psi p q tab δ s = shiftV p q δ s) := by
  by_cases h : s ∈ tab.map (·.1)
  · obtain ⟨n, hn⟩ := exists_of_mem_keys h
    exact Or.inl ⟨n, hn, psi_of_mem hk hn⟩
  · refine Or.inr ⟨h, psi_of_not_key fun k hk' e => h (e ▸ hk')⟩

lemma level_sub (δ : ℤ × ℤ) (z : ℤ × ℤ) : level p q (z.1 - δ.1, z.2 - δ.2) = level p q z - level p q δ := by
  simp only [level]; ring

/-- `ψ` maps the parent's vertices other than `B v` into the child's domain -/
lemma psi_dom (hc : 0 < p + q) {nX nX' nY v : ℕ} {Δ T : ℤ} {tab : List (SV × ℕ)}
    (hF : TabFacts p q nX nX' v Δ tab) {δ : ℤ × ℤ} (hδ : level p q δ = Δ) {s : SV}
    (hs : InDom p q nX nY T s) (hsv : s ≠ .B v) : InDom p q nX' nY (T - Δ) (psi p q tab δ s) := by
  rcases psi_cases hF.knd δ s with ⟨n, hn, he⟩ | ⟨hnk, he⟩
  · rw [he]; exact hF.vlt _ hn
  · rw [he]
    cases s with
    | B i => exact absurd (hF.kB i hs (fun h => hsv (h ▸ rfl))) hnk
    | U k => exact hs
    | L x y =>
      obtain ⟨hr, h0, hT⟩ := hs
      have hlt : Δ < level p q (x, y) := by
        by_contra hle; exact hnk (hF.kL x y hr h0 (by omega))
      have e := level_sub (p := p) (q := q) δ (x, y)
      exact lv_dom hc (by simp only at e; rw [e, hδ]; omega) (by simp only at e; rw [e, hδ]; omega)

/-- the lattice shift is injective on reduced points -/
lemma lv_sub_inj (hc : 0 < p + q) {δ : ℤ × ℤ} {z z' : ℤ × ℤ} (hz : Red p q z) (hz' : Red p q z')
    (h : lv p q (z.1 - δ.1, z.2 - δ.2) = lv p q (z'.1 - δ.1, z'.2 - δ.2)) : z = z' := by
  simp only [lv, SV.L.injEq, reduceMod] at h
  obtain ⟨h1, h2⟩ := h
  set k := (z.1 - δ.1 + (z.2 - δ.2)) / ((p : ℤ) + q)
  set k' := (z'.1 - δ.1 + (z'.2 - δ.2)) / ((p : ℤ) + q)
  have e : z = (z'.1 + (k - k') * p, z'.2 + (k - k') * q) := by
    ext <;> simp only <;> linarith
  rw [← reduceMod_of_red hz, ← reduceMod_of_red hz', e, reduceMod_shift hc]

/-- **`ψ` is injective** on the parent's vertices other than `B v` -/
lemma psi_inj (hc : 0 < p + q) {nX nX' nY v : ℕ} {Δ T : ℤ} {tab : List (SV × ℕ)}
    (hF : TabFacts p q nX nX' v Δ tab) {δ : ℤ × ℤ} {s s' : SV}
    (hs : InDom p q nX nY T s) (hsv : s ≠ .B v) (hs' : InDom p q nX nY T s') (hsv' : s' ≠ .B v)
    (h : psi p q tab δ s = psi p q tab δ s') : s = s' := by
  have nB : ∀ {t : SV}, InDom p q nX nY T t → t ≠ .B v → t ∉ tab.map (·.1) → ∀ i, t ≠ .B i := by
    rintro t ht htv hnk i rfl
    exact hnk (hF.kB i ht (fun e => htv (e ▸ rfl)))
  rcases psi_cases hF.knd δ s with ⟨n, hn, he⟩ | ⟨hnk, he⟩ <;>
    rcases psi_cases hF.knd δ s' with ⟨n', hn', he'⟩ | ⟨hnk', he'⟩ <;> rw [he, he'] at h
  · cases h
    exact congrArg Prod.fst (List.inj_on_of_nodup_map hF.vnd hn hn' rfl)
  · cases s' with
    | B i => exact absurd rfl (nB hs' hsv' hnk' i)
    | U k => cases h
    | L x y => simp [shiftV, lv] at h
  · cases s with
    | B i => exact absurd rfl (nB hs hsv hnk i)
    | U k => cases h
    | L x y => simp [shiftV, lv] at h
  · cases s with
    | B i => exact absurd rfl (nB hs hsv hnk i)
    | U k =>
      cases s' with
      | B i => exact absurd rfl (nB hs' hsv' hnk' i)
      | U k' => cases h; rfl
      | L x y => simp [shiftV, lv] at h
    | L x y =>
      cases s' with
      | B i => exact absurd rfl (nB hs' hsv' hnk' i)
      | U k => simp [shiftV, lv] at h
      | L x' y' =>
        simp only [shiftV] at h
        have := lv_sub_inj hc hs.1 hs'.1 h
        simp only [Prod.mk.injEq] at this
        rw [this.1, this.2]

end psi

section child
variable {p q : ℕ}

lemma verts_netOf_map {S : List STri} {f : SV → ℕ} {n : ℕ}
    (h : n ∈ (netOf (S.map fun u => TetvolCore.rot (map3' f u))).verts) :
    ∃ u ∈ S, ∃ s, STri.has u s = true ∧ f s = n := by
  rw [Net.verts, mem_vertsOf] at h
  obtain ⟨t, ht, hn⟩ := h
  obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨u, hu, rfl⟩ := mem_netOf_map.1 hF
  rw [tri_rot, mem_tri_map3] at hn
  refine ⟨u, hu, ?_⟩
  rcases hn with rfl | rfl | rfl
  · exact ⟨u.1, by simp [has_iff], rfl⟩
  · exact ⟨u.2.1, by simp [has_iff], rfl⟩
  · exact ⟨u.2.2, by simp [has_iff], rfl⟩

lemma dom_of_has {n0 n1 : ℕ} {T : ℤ} {u : STri} (hu : TriDom p q n0 n1 T u) {s : SV} (h : STri.has u s = true) :
    InDom p q n0 n1 T s := by
  rw [has_iff] at h
  rcases h with rfl | rfl | rfl
  exacts [hu.1, hu.2.1, hu.2.2]

/-- the symbolic face identity, numbered -/
lemma cyc_lab {A S' : List STri} {φ : SV → SV} {lab' : SV → ℕ}
    (h : ∀ t, MemC t (A.map (map3' φ)) ↔ MemC t S') (t : ℕ × ℕ × ℕ) :
    (∃ u ∈ A, CycR (map3' lab' (map3' φ u)) t) ↔ (∃ u ∈ S', CycR (map3' lab' u) t) := by
  constructor
  · rintro ⟨u, hu, hct⟩
    obtain ⟨u', hu', hc'⟩ := (h (map3' φ u)).1 ⟨_, List.mem_map_of_mem hu, CycR.refl _⟩
    exact ⟨u', hu', (hc'.map lab').trans hct⟩
  · rintro ⟨u', hu', hct⟩
    obtain ⟨x, hx, hc'⟩ := (h u').2 ⟨u', hu', CycR.refl _⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    exact ⟨u, hu, (hc'.map lab').trans hct⟩

/-- **The child of a result is a 6-net** with as many vertices as the flattened parent and the same tetrahedral
volume. `Nf` is the flattening of the numbered parent at `v` (its faces: those not at `v`, and the numbered new
faces), a 6-net with vertex set the parent's less `v`. -/
theorem child_net (hc : 0 < p + q) {X X' Y : Cap p q} (hFX : F2 X) (hFX' : F2 X') (hFY : F2 Y)
    {SX SX' : List STri} (hSX : capS X = some SX) (hSX' : capS X' = some SX')
    {v : ℕ} {link : List SV} {diag : Bool} {tab : List (SV × ℕ)} {δ : ℤ × ℤ} {Δ : ℤ}
    (hδ : level p q δ = Δ) (hΔ : 0 ≤ Δ)
    (hTab : TabFacts p q X.deg.length X'.deg.length v Δ tab)
    (hpatch : cycSetEq ((flatS (.B v) link diag (SX ++ latUpTo p q (Δ + ((p : ℤ) + q)))).map
      (map3' (psi p q tab δ))) (SX' ++ latUpTo p q ((p : ℤ) + q)) = true)
    {w : ℤ × ℤ} (hT : Δ + ((p : ℤ) + q) < level p q w)
    {S : List STri} (hS : symG X Y w = some S)
    (hBv : InDom p q X.deg.length Y.deg.length (level p q w) (.B v))
    (hnewD : ∀ nf ∈ newFaces link diag, TriDom p q X.deg.length Y.deg.length (level p q w) nf)
    {Nf : Net ℕ}
    (hNfF : Nf.faces = (netOf (S.map fun u => TetvolCore.rot (map3' (labS p q X.deg.length Y.deg.length) u))).faces.filter
        (fun f => v ∉ tri f) ∪ ((newFaces link diag).map (map3' (labS p q X.deg.length Y.deg.length))).toFinset)
    (hNf : IsNet Nf)
    (hNfv : Nf.verts =
      (netOf (S.map fun u => TetvolCore.rot (map3' (labS p q X.deg.length Y.deg.length) u))).verts.erase v) :
    ∃ S', symG X' Y (w.1 - δ.1, w.2 - δ.2) = some S' ∧
      IsNet (netOf (S'.map fun u => TetvolCore.rot (map3' (labS p q X'.deg.length Y.deg.length) u))) ∧
      (netOf (S'.map fun u => TetvolCore.rot (map3' (labS p q X'.deg.length Y.deg.length) u))).verts.card =
        Nf.verts.card ∧
      tetvol (netOf (S'.map fun u => TetvolCore.rot (map3' (labS p q X'.deg.length Y.deg.length) u))) =
        tetvol Nf := by
  set T := level p q w with hTdef
  set lab := labS p q X.deg.length Y.deg.length with hlab
  set lab' := labS p q X'.deg.length Y.deg.length with hlab'
  obtain ⟨S', hS', hcyc⟩ := branch_sym hc hFX hFX' hFY hSX hSX' hδ hΔ hpatch hTab.kin hTdef.symm hT hS
  refine ⟨S', hS', ?_⟩
  have hdom : ∀ u ∈ S, TriDom p q X.deg.length Y.deg.length T u := symG_dom hc hFX hFY hS
  set Dom : Set SV := {u | InDom p q X.deg.length Y.deg.length T u} with hDom
  set g : ℕ → ℕ := fun n => lab' (psi p q tab δ (Function.invFunOn lab Dom n)) with hgdef
  have hg : ∀ s, InDom p q X.deg.length Y.deg.length T s → g (lab s) = lab' (psi p q tab δ s) := by
    intro s hs
    simp only [hgdef]
    rw [(labS_injOn hc X.deg.length Y.deg.length T).leftInvOn_invFunOn hs]
  have hgu : ∀ u, TriDom p q X.deg.length Y.deg.length T u →
      map3 g (map3' lab u) = map3' lab' (map3' (psi p q tab δ) u) := by
    intro u hu
    simp only [map3, map3', hg _ hu.1, hg _ hu.2.1, hg _ hu.2.2]
  -- `g` is injective on the flattening's vertices
  have hvert : ∀ n ∈ Nf.verts, ∃ s, InDom p q X.deg.length Y.deg.length T s ∧ s ≠ .B v ∧ lab s = n := by
    intro n hn
    rw [hNfv, Finset.mem_erase] at hn
    obtain ⟨u, hu, s, hs, rfl⟩ := verts_netOf_map hn.2
    refine ⟨s, dom_of_has (hdom u hu) hs, ?_, rfl⟩
    rintro rfl; exact hn.1 rfl
  have hginj : Set.InjOn g Nf.verts := by
    intro n hn n' hn' he
    obtain ⟨s, hs, hsv, rfl⟩ := hvert n hn
    obtain ⟨s', hs', hsv', rfl⟩ := hvert n' hn'
    rw [hg s hs, hg s' hs'] at he
    have e := labS_injOn hc X'.deg.length Y.deg.length (T - Δ) (psi_dom hc hTab hδ hs hsv)
      (psi_dom hc hTab hδ hs' hsv') he
    rw [psi_inj hc hTab hs hsv hs' hsv' e]
  refine transfer hNf hginj ?_ fun t => ?_
  · intro u hu
    obtain ⟨u', -, rfl⟩ := mem_netOf_map.1 hu
    exact rot_rot _
  -- the faces of the flattening, relabelled, are the flattened symbolic faces under `ψ`, numbered
  have step1 : (∃ u ∈ Nf.faces, CycR (map3 g u) t) ↔
      ∃ u0 ∈ flatS (.B v) link diag S, CycR (map3' lab' (map3' (psi p q tab δ) u0)) t := by
    constructor
    · rintro ⟨u, hu, hct⟩
      rw [hNfF, Finset.mem_union, Finset.mem_filter, List.mem_toFinset] at hu
      rcases hu with ⟨hu, hvu⟩ | hu
      · obtain ⟨u0, hu0, rfl⟩ := mem_netOf_map.1 hu
        rw [tri_rot] at hvu
        have hnb : STri.has u0 (.B v) = false := by
          rcases h : STri.has u0 (.B v)
          · rfl
          · exact absurd ((mem_tri_lab hc (hdom u0 hu0) hBv).2 h) hvu
        refine ⟨u0, List.mem_append.2 (Or.inl (List.mem_filter.2 ⟨hu0, by simp [hnb]⟩)), ?_⟩
        rw [← hgu u0 (hdom u0 hu0)]
        exact ((cycR_rot (map3' lab u0)).map g).trans hct
      · obtain ⟨nf, hnf, rfl⟩ := List.mem_map.1 hu
        refine ⟨nf, List.mem_append.2 (Or.inr hnf), ?_⟩
        rw [← hgu nf (hnewD nf hnf)]
        exact hct
    · rintro ⟨u0, hu0, hct⟩
      rcases List.mem_append.1 hu0 with hu0 | hnf
      · obtain ⟨hu0, hnb⟩ := List.mem_filter.1 hu0
        simp only [Bool.not_eq_true'] at hnb
        refine ⟨TetvolCore.rot (map3' lab u0), ?_, ?_⟩
        · rw [hNfF, Finset.mem_union, Finset.mem_filter]
          refine Or.inl ⟨mem_netOf_map.2 ⟨u0, hu0, rfl⟩, ?_⟩
          rw [tri_rot]
          intro h
          rw [(mem_tri_lab hc (hdom u0 hu0) hBv).1 h] at hnb
          cases hnb
        · rw [← hgu u0 (hdom u0 hu0)] at hct
          exact ((cycR_rot (map3' lab u0)).symm.map g).trans hct
      · refine ⟨map3' lab u0, ?_, ?_⟩
        · rw [hNfF, Finset.mem_union, List.mem_toFinset]
          exact Or.inr (List.mem_map_of_mem hnf)
        · rw [hgu u0 (hnewD u0 hnf)]; exact hct
  have step3 : (∃ u ∈ S', CycR (map3' lab' u) t) ↔
      ∃ u ∈ (netOf (S'.map fun u => TetvolCore.rot (map3' lab' u))).faces, CycR u t := by
    constructor
    · rintro ⟨u', hu', hct⟩
      exact ⟨_, mem_netOf_map.2 ⟨u', hu', rfl⟩, (cycR_rot _).symm.trans hct⟩
    · rintro ⟨u, hu, hct⟩
      obtain ⟨u', hu', rfl⟩ := mem_netOf_map.1 hu
      exact ⟨u', hu', (cycR_rot _).trans hct⟩
  rw [step1, cyc_lab hcyc t, step3]

end child

end Tetvol
