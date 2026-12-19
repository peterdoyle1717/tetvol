import Tetvol.T60Root
import Tetvol.LocChild

/-!
# A leaf of a play is a shorter gluing (spec notes/lean-spec-T60.md §9.5, §10.1)

At a leaf of a certificate's play the chain is `lsum lab P + cF (rest)`, `P` the leaf's patch. If `ψ` (a table on
the keys, the lattice shift by `δ` elsewhere) carries `P` onto the patch `SX' ++ latUpTo (M + c − Δ)` of a cap `X'`,
up to rotation of faces, then it carries the whole leaf onto the gluing of `X'` and `Y` placed `δ` lower
(`leaf_sym`), and the leaf's chain is the relabelling of that gluing's chain along a map injective on its vertices
(`leaf_chain`). This generalises `branch_sym` (one flattening, `M = Δ`) to the patch after a whole play.
-/

namespace Tetvol
open Taut TetvolCore

variable {p q : ℕ}

lemma notLow_lv {M : ℤ} {z : ℤ × ℤ} (h : M < level p q z) : ¬ LowM p q M (lv p q z) := by
  show ¬ level p q ((reduceMod p q z).1, (reduceMod p q z).2) ≤ M
  have e : level p q ((reduceMod p q z).1, (reduceMod p q z).2) = level p q z := level_reduceMod z
  rw [e]; omega

/-- the faces of a gluing away from `IL` are the top cap's and the lattice's above the patch -/
lemma mem_restL_iff (hc : 0 < p + q) {SX SY : List STri} {M T : ℤ} (hT : M + ((p : ℤ) + q) < T) {IL : List SV}
    (hIL : ∀ v ∈ IL, LowM p q M v)
    (hmeet : ∀ u ∈ SX ++ latUpTo p q (M + ((p : ℤ) + q)), ∃ v ∈ IL, STri.has u v = true)
    (hSYv : ∀ u ∈ SY, TopV p q T u.1 ∧ TopV p q T u.2.1 ∧ TopV p q T u.2.2) (u : STri) :
    u ∈ restL IL (SX ++ SY ++ latS p q T) ↔ u ∈ SY ∨ u ∈ latMid p q (M + ((p : ℤ) + q)) T := by
  have hL := mem_latS_split hc hT
  rw [restL, List.mem_filter]
  constructor
  · rintro ⟨hu, hn⟩
    have hn' : ∀ v ∈ IL, STri.has u v = false := by
      intro v hv
      rcases h : STri.has u v
      · rfl
      · have : IL.any (STri.has u) = true := List.any_eq_true.2 ⟨v, hv, h⟩
        simp [this] at hn
    rw [List.mem_append, List.mem_append] at hu
    rcases hu with (hX | hY0) | hlat
    · obtain ⟨v, hv, h⟩ := hmeet u (List.mem_append.2 (Or.inl hX))
      rw [hn' v hv] at h; cases h
    · exact Or.inl hY0
    · rcases (hL u).1 hlat with hup | hmid
      · obtain ⟨v, hv, h⟩ := hmeet u (List.mem_append.2 (Or.inr hup))
        rw [hn' v hv] at h; cases h
      · exact Or.inr hmid
  · have hno : ∀ u : STri, (¬ LowM p q M u.1 ∧ ¬ LowM p q M u.2.1 ∧ ¬ LowM p q M u.2.2) →
        (!IL.any (STri.has u)) = true := by
      intro u hu
      rcases h : IL.any (STri.has u)
      · rfl
      · obtain ⟨v, hv, hh⟩ := List.any_eq_true.1 h
        rw [not_has_of_notLow hu (hIL v hv)] at hh
        cases hh
    rintro (hY0 | hmid)
    · obtain ⟨a1, a2, a3⟩ := hSYv u hY0
      exact ⟨by simp [hY0], hno u ⟨notLow_of_top hT a1, notLow_of_top hT a2, notLow_of_top hT a3⟩⟩
    · refine ⟨List.mem_append.2 (Or.inr ((hL u).2 (Or.inr hmid))), ?_⟩
      obtain ⟨z, sh, rfl, h1, h2, h3⟩ := latMid_above hc hmid
      exact hno _ ⟨notLow_lv (by omega), notLow_lv (by omega), notLow_lv (by omega)⟩

/-- **A leaf, symbolic.** If `ψ` carries the leaf's patch onto `X'`'s patch up to rotation, it carries the leaf's
faces (patch and rest) onto the gluing of `X'` and `Y` placed `δ` lower, up to rotation. -/
theorem leaf_sym (hc : 0 < p + q) {X X' Y : Cap p q} (hFX : F2 X) (hFX' : F2 X') (hFY : F2 Y)
    {SX SX' : List STri} (hSX : capS X = some SX) (hSX' : capS X' = some SX')
    {tab : List (SV × ℕ)} {δ : ℤ × ℤ} {Δ M : ℤ} (hδ : level p q δ = Δ) (hΔ : 0 ≤ Δ) (hMΔ : Δ ≤ M)
    {P : List STri}
    (hpatch : cycSetEq (P.map (map3' (psi p q tab δ))) (SX' ++ latUpTo p q (M + ((p : ℤ) + q) - Δ)) = true)
    (hkeys : ∀ k ∈ tab.map (·.1), (∃ i, k = .B i) ∨ (∃ x y, k = .L x y ∧ level p q (x, y) ≤ Δ))
    {w : ℤ × ℤ} {T : ℤ} (hw : level p q w = T) (hT : M + ((p : ℤ) + q) < T)
    {S : List STri} (hS : symG X Y w = some S) {IL : List SV} (hIL : ∀ v ∈ IL, LowM p q M v)
    (hmeet : ∀ u ∈ SX ++ latUpTo p q (M + ((p : ℤ) + q)), ∃ v ∈ IL, STri.has u v = true) :
    ∃ S', symG X' Y (w.1 - δ.1, w.2 - δ.2) = some S' ∧
      ∀ t, MemC t ((P ++ restL IL S).map (map3' (psi p q tab δ))) ↔ MemC t S' := by
  have hcT : (p : ℤ) + q < T := by omega
  have hcT' : (p : ℤ) + q < T - Δ := by omega
  have hw' : level p q (w.1 - δ.1, w.2 - δ.2) = T - Δ := by rw [← hw, ← hδ]; simp only [level]; ring
  simp only [symG, hw, bottom_eq hFX Y w hcT, hSX] at hS
  rcases hY : Y.faces.mapM (triS (v1S X Y w T)) with _ | SY <;> rw [hY] at hS
  · simp at hS
  obtain rfl := (Option.some.inj hS).symm
  have hY' : Y.faces.mapM (triS (v1S X' Y (w.1 - δ.1, w.2 - δ.2) (T - Δ))) =
      some (SY.map (map3' (shiftV p q δ))) := by
    rw [mapM_congr' (g := fun t => (triS (v1S X Y w T) t).map (map3' (shiftV p q δ))), mapM_map_eq, hY]
    · rfl
    intro t ht
    obtain ⟨h1, h2, h3⟩ := hFY.ok t ht
    simp only [triS, v1S_shift (X := X) (X' := X') hc hcT' hΔ hδ hw h1,
      v1S_shift (X := X) (X' := X') hc hcT' hΔ hδ hw h2, v1S_shift (X := X) (X' := X') hc hcT' hΔ hδ hw h3]
    rcases v1S X Y w T t.1 with _ | a <;> rcases v1S X Y w T t.2.1 with _ | b <;>
      rcases v1S X Y w T t.2.2 with _ | c <;> rfl
  refine ⟨SX' ++ SY.map (map3' (shiftV p q δ)) ++ latS p q (T - Δ), ?_, ?_⟩
  · simp only [symG, hw', bottom_eq hFX' Y _ hcT', hSX', hY']
  have hSYv : ∀ u ∈ SY, TopV p q T u.1 ∧ TopV p q T u.2.1 ∧ TopV p q T u.2.2 := by
    intro u hu
    obtain ⟨t, ht, htu⟩ := mem_mapM hY hu
    obtain ⟨h1, h2, h3⟩ := triS_some htu
    obtain ⟨o1, o2, o3⟩ := hFY.ok t ht
    exact ⟨v1S_top hc hcT hw o1 h1, v1S_top hc hcT hw o2 h2, v1S_top hc hcT hw o3 h3⟩
  have hnk : ∀ u : SV, (∀ i, u ≠ .B i) → (∀ x y, u = .L x y → Δ < level p q (x, y)) →
      ∀ k ∈ tab.map (·.1), k ≠ u := by
    intro u hB hL k hk hku
    subst hku
    rcases hkeys k hk with ⟨i, rfl⟩ | ⟨x, y, rfl, hl⟩
    · exact hB i rfl
    · have := hL x y rfl; omega
  have htop : ∀ u, TopV p q T u → psi p q tab δ u = shiftV p q δ u := by
    intro u hu
    apply psi_of_not_key
    apply hnk
    · intro i h; subst h; exact hu
    · intro x y h; subst h; simp only [TopV] at hu; omega
  have hmidψ : ∀ u ∈ latMid p q (M + ((p : ℤ) + q)) T,
      map3' (psi p q tab δ) u = map3' (shiftV p q δ) u := by
    intro u hu
    obtain ⟨z, sh, rfl, h1, h2, h3⟩ := latMid_above hc hu
    have hv : ∀ z : ℤ × ℤ, Δ < level p q z → psi p q tab δ (lv p q z) = shiftV p q δ (lv p q z) := by
      intro z hz
      apply psi_of_not_key; apply hnk
      · intro i h; simp [lv] at h
      · intro x y h
        simp only [lv, SV.L.injEq] at h
        obtain ⟨h1, h2⟩ := h
        subst h1 h2
        have : level p q ((reduceMod p q z).1, (reduceMod p q z).2) = level p q z := level_reduceMod z
        omega
    simp only [lvT, map3']
    rw [hv _ (by omega), hv _ (by omega), hv _ (by omega)]
  have hL' : ∀ u, u ∈ latS p q (T - Δ) ↔
      u ∈ latUpTo p q (M + ((p : ℤ) + q) - Δ) ∨ u ∈ latMid p q (M + ((p : ℤ) + q) - Δ) (T - Δ) :=
    mem_latS_split hc (by omega)
  have hmid' := latMid_shift (T := T) (M := M + ((p : ℤ) + q)) hc hδ hΔ (by omega)
  have hR := mem_restL_iff hc hT hIL hmeet hSYv
  have hpatchR : ∀ u ∈ SX' ++ latUpTo p q (M + ((p : ℤ) + q) - Δ), ∀ t, CycR u t →
      MemC t ((P ++ restL IL (SX ++ SY ++ latS p q T)).map (map3' (psi p q tab δ))) := by
    intro u hu t hut
    obtain ⟨u', hu', h'⟩ := memC_of_cycSetEq_right hpatch ⟨u, hu, hut⟩
    obtain ⟨u0, hu0, rfl⟩ := List.mem_map.1 hu'
    exact ⟨_, List.mem_map.2 ⟨u0, List.mem_append.2 (Or.inl hu0), rfl⟩, h'⟩
  intro t
  constructor
  · rintro ⟨u, hu, hut⟩
    obtain ⟨u0, hu0, rfl⟩ := List.mem_map.1 hu
    rcases List.mem_append.1 hu0 with hP | hr
    · obtain ⟨u', hu', h'⟩ := memC_of_cycSetEq_left hpatch ⟨_, List.mem_map.2 ⟨u0, hP, rfl⟩, hut⟩
      rcases List.mem_append.1 hu' with h1 | h1
      · exact ⟨u', by simp [h1], h'⟩
      · exact ⟨u', List.mem_append.2 (Or.inr ((hL' u').2 (Or.inl h1))), h'⟩
    · rcases (hR u0).1 hr with hY0 | hmid
      · have e : map3' (psi p q tab δ) u0 = map3' (shiftV p q δ) u0 := by
          obtain ⟨a1, a2, a3⟩ := hSYv u0 hY0
          simp only [map3', htop _ a1, htop _ a2, htop _ a3]
        exact ⟨_, List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr (List.mem_map.2 ⟨u0, hY0, rfl⟩)))),
          e ▸ hut⟩
      · rw [hmidψ u0 hmid] at hut
        have hm := (hmid' (map3' (shiftV p q δ) u0)).1 ⟨u0, hmid, rfl⟩
        exact ⟨_, List.mem_append.2 (Or.inr ((hL' _).2 (Or.inr hm))), hut⟩
  · rintro ⟨u, hu, hut⟩
    rw [List.mem_append, List.mem_append] at hu
    rcases hu with (hX | hY0) | hlat
    · exact hpatchR u (List.mem_append.2 (Or.inl hX)) t hut
    · obtain ⟨u0, hu0, rfl⟩ := List.mem_map.1 hY0
      refine ⟨_, List.mem_map.2 ⟨u0, List.mem_append.2 (Or.inr ((hR u0).2 (Or.inl hu0))), rfl⟩, ?_⟩
      obtain ⟨a1, a2, a3⟩ := hSYv u0 hu0
      simp only [map3', htop _ a1, htop _ a2, htop _ a3]; exact hut
    · rcases (hL' u).1 hlat with hup | hmid
      · exact hpatchR u (List.mem_append.2 (Or.inr hup)) t hut
      · obtain ⟨u0, hu0, rfl⟩ := (hmid' u).2 hmid
        refine ⟨_, List.mem_map.2 ⟨u0, List.mem_append.2 (Or.inr ((hR u0).2 (Or.inr hu0))), rfl⟩, ?_⟩
        rw [hmidψ u0 hu0]; exact hut

/-! ### `ψ` on the vertices of a leaf -/

/-- every `B`, and every lattice point at most `Δ` up, is a key of the table -/
def Cov (p q : ℕ) (tab : List (SV × ℕ)) (Δ : ℤ) (s : SV) : Prop :=
  ((∃ i, s = .B i) ∨ (∃ x y, s = .L x y ∧ level p q (x, y) ≤ Δ)) → s ∈ tab.map (·.1)

lemma psi_dom' (hc : 0 < p + q) {nX nX' nY : ℕ} {Δ T : ℤ} {tab : List (SV × ℕ)} (hknd : (tab.map (·.1)).Nodup)
    (hvlt : ∀ e ∈ tab, e.2 < nX') {δ : ℤ × ℤ} (hδ : level p q δ = Δ) {s : SV}
    (hs : InDom p q nX nY T s) (hcov : Cov p q tab Δ s) : InDom p q nX' nY (T - Δ) (psi p q tab δ s) := by
  rcases psi_cases hknd δ s with ⟨n, hn, he⟩ | ⟨hnk, he⟩
  · rw [he]; exact hvlt _ hn
  · rw [he]
    cases s with
    | B i => exact absurd (hcov (Or.inl ⟨i, rfl⟩)) hnk
    | U k => exact hs
    | L x y =>
      obtain ⟨hr, h0, hT⟩ := hs
      have hlt : Δ < level p q (x, y) := by
        by_contra hle; exact hnk (hcov (Or.inr ⟨x, y, rfl, by omega⟩))
      have e := level_sub (p := p) (q := q) δ (x, y)
      exact lv_dom hc (by simp only at e; rw [e, hδ]; omega) (by simp only at e; rw [e, hδ]; omega)

lemma psi_inj' (hc : 0 < p + q) {nX nY : ℕ} {Δ T : ℤ} {tab : List (SV × ℕ)} (hknd : (tab.map (·.1)).Nodup)
    (hvnd : (tab.map (·.2)).Nodup) {δ : ℤ × ℤ} {s s' : SV}
    (hs : InDom p q nX nY T s) (hcs : Cov p q tab Δ s) (hs' : InDom p q nX nY T s') (hcs' : Cov p q tab Δ s')
    (h : psi p q tab δ s = psi p q tab δ s') : s = s' := by
  have nB : ∀ {t : SV}, Cov p q tab Δ t → t ∉ tab.map (·.1) → ∀ i, t ≠ .B i := by
    rintro t ht hnk i rfl
    exact hnk (ht (Or.inl ⟨i, rfl⟩))
  rcases psi_cases hknd δ s with ⟨n, hn, he⟩ | ⟨hnk, he⟩ <;>
    rcases psi_cases hknd δ s' with ⟨n', hn', he'⟩ | ⟨hnk', he'⟩ <;> rw [he, he'] at h
  · cases h
    exact congrArg Prod.fst (List.inj_on_of_nodup_map hvnd hn hn' rfl)
  · cases s' with
    | B i => exact absurd rfl (nB hcs' hnk' i)
    | U k => cases h
    | L x y => simp [shiftV, lv] at h
  · cases s with
    | B i => exact absurd rfl (nB hcs hnk i)
    | U k => cases h
    | L x y => simp [shiftV, lv] at h
  · cases s with
    | B i => exact absurd rfl (nB hcs hnk i)
    | U k =>
      cases s' with
      | B i => exact absurd rfl (nB hcs' hnk' i)
      | U k' => cases h; rfl
      | L x y => simp [shiftV, lv] at h
    | L x y =>
      cases s' with
      | B i => exact absurd rfl (nB hcs' hnk' i)
      | U k => simp [shiftV, lv] at h
      | L x' y' =>
        simp only [shiftV] at h
        have := lv_sub_inj hc hs.1 hs'.1 h
        simp only [Prod.mk.injEq] at this
        rw [this.1, this.2]

lemma vert_cF {A : List (ℕ × ℕ × ℕ)} {a : ℕ} (ha : a ∈ vert (cF A)) : ∃ u ∈ A, a ∈ tri u := by
  classical
  obtain ⟨s, hs, has⟩ := mem_vert.1 ha
  have h1 := Finsupp.support_finset_sum hs
  rw [Finset.mem_biUnion] at h1
  obtain ⟨f, hf, hsf⟩ := h1
  simp only [List.mem_toFinset, List.mem_map] at hf
  obtain ⟨u, hu, rfl⟩ := hf
  have h2 := support_ori _ _ _ hsf
  rw [Finset.mem_singleton] at h2
  subst h2
  refine ⟨u, hu, ?_⟩
  rw [← tri_rot]
  simpa [tri] using has

/-- **A leaf, on chains.** The leaf's chain is the relabelling, along a map injective on its vertices, of the
chain of the gluing of `X'` and `Y` placed `δ` lower. -/
theorem leaf_chain (hc : 0 < p + q) {X X' Y : Cap p q} (hFX : F2 X) (hFX' : F2 X') (hFY : F2 Y)
    {SX SX' : List STri} (hSX : capS X = some SX) (hSX' : capS X' = some SX')
    {tab : List (SV × ℕ)} {δ : ℤ × ℤ} {Δ M : ℤ} (hδ : level p q δ = Δ) (hΔ : 0 ≤ Δ) (hMΔ : Δ ≤ M)
    (hknd : (tab.map (·.1)).Nodup) (hvnd : (tab.map (·.2)).Nodup) (hvlt : ∀ e ∈ tab, e.2 < X'.deg.length)
    (hkeys : ∀ k ∈ tab.map (·.1), (∃ i, k = .B i) ∨ (∃ x y, k = .L x y ∧ level p q (x, y) ≤ Δ))
    {P : List STri}
    (hpatch : cycSetEq (P.map (map3' (psi p q tab δ))) (SX' ++ latUpTo p q (M + ((p : ℤ) + q) - Δ)) = true)
    {w : ℤ × ℤ} (hT : M + ((p : ℤ) + q) < level p q w)
    {S : List STri} (hS : symG X Y w = some S) {IL : List SV}
    (hIL : ∀ v ∈ IL, LowM p q M v ∧ InDom p q X.deg.length Y.deg.length (level p q w) v)
    (hmeet : ∀ u ∈ SX ++ latUpTo p q (M + ((p : ℤ) + q)), ∃ v ∈ IL, STri.has u v = true)
    (hPdom : ∀ u ∈ P, TriDom p q X.deg.length Y.deg.length (level p q w) u)
    (hPcov : ∀ u ∈ P, ∀ s, STri.has u s = true → Cov p q tab Δ s)
    (hPmeet : ∀ u ∈ P, ∃ v ∈ IL, STri.has u v = true)
    (hPdist : P.Pairwise fun u v => sameSet u v = false) :
    ∃ S', symG X' Y (w.1 - δ.1, w.2 - δ.2) = some S' ∧ ∃ g : ℕ → ℕ,
      Set.InjOn g (vert (lsum (labS p q X.deg.length Y.deg.length) P +
        cF ((restL IL S).map (map3' (labS p q X.deg.length Y.deg.length)))) : Set ℕ) ∧
      relabelOn g (lsum (labS p q X.deg.length Y.deg.length) P +
          cF ((restL IL S).map (map3' (labS p q X.deg.length Y.deg.length)))) =
        (netOf (S'.map fun u => TetvolCore.rot (map3' (labS p q X'.deg.length Y.deg.length) u))).chain := by
  set T := level p q w with hTdef
  set lab := labS p q X.deg.length Y.deg.length with hlab
  set lab' := labS p q X'.deg.length Y.deg.length with hlab'
  set ψ := psi p q tab δ with hψ
  obtain ⟨S', hS', hcyc⟩ := leaf_sym hc hFX hFX' hFY hSX hSX' hδ hΔ hMΔ hpatch hkeys hTdef.symm hT hS
    (fun v hv => (hIL v hv).1) hmeet
  refine ⟨S', hS', ?_⟩
  have hdom : ∀ u ∈ S, TriDom p q X.deg.length Y.deg.length T u := symG_dom hc hFX hFY hS
  have hRS : ∀ u ∈ restL IL S, u ∈ S := fun u hu => (List.mem_filter.1 hu).1
  -- the rest's vertices are covered: no `B`, lattice points above `M`
  have hRcov : ∀ u ∈ restL IL S, ∀ s, STri.has u s = true → Cov p q tab Δ s := by
    obtain ⟨SY, rfl, hSYv⟩ := symG_parts hc hFX hFY (by omega) hS hSX
    intro u hu s hs hcase
    exfalso
    rcases (mem_restL_iff hc hT (fun v hv => (hIL v hv).1) hmeet hSYv u).1 hu with hY0 | hmid
    · obtain ⟨a1, a2, a3⟩ := hSYv u hY0
      have ht : TopV p q T s := by
        rw [has_iff] at hs
        rcases hs with rfl | rfl | rfl
        exacts [a1, a2, a3]
      rcases hcase with ⟨i, rfl⟩ | ⟨x, y, rfl, hl⟩
      · simp [TopV] at ht
      · simp only [TopV] at ht; omega
    · obtain ⟨z, sh, rfl, h1, h2, h3⟩ := latMid_above hc hmid
      have hl : ∀ z' : ℤ × ℤ, M < level p q z' → ¬ ((∃ i, lv p q z' = .B i) ∨
          (∃ x y, lv p q z' = .L x y ∧ level p q (x, y) ≤ Δ)) := by
        rintro z' hz' (⟨i, hi⟩ | ⟨x, y, hxy, hl⟩)
        · simp [lv] at hi
        · simp only [lv, SV.L.injEq] at hxy
          obtain ⟨e1, e2⟩ := hxy
          subst e1 e2
          have : level p q ((reduceMod p q z').1, (reduceMod p q z').2) = level p q z' := level_reduceMod z'
          omega
      rw [has_iff] at hs
      simp only [lvT] at hs
      rcases hs with rfl | rfl | rfl
      exacts [hl _ (by omega) hcase, hl _ (by omega) hcase, hl _ (by omega) hcase]
  set A := (P ++ restL IL S).map (map3' lab) with hA
  -- the leaf's chain as a face-list chain
  have hX : lsum lab P + cF ((restL IL S).map (map3' lab)) = cF A := by
    rw [hA, List.map_append, cF_append, cF_eq_sum (A := P.map (map3' lab))]
    · simp only [lsum, List.map_map, Function.comp_def, map3']
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ hPdist
      intro u v hu hv huv htri
      rw [sameSet_of_tri hc (hPdom u hu) (hPdom v hv) htri] at huv
      cases huv
    · intro f hf f' hf' e
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hf
      obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hf'
      have htri : tri (map3' lab u) = tri (map3' lab u') := by rw [← tri_rot, e, tri_rot]
      obtain ⟨v, hv, hhas⟩ := hPmeet u hu
      have h1 := (mem_tri_lab hc (hPdom u hu) (hIL v hv).2).2 hhas
      rw [htri] at h1
      have h2 := (mem_tri_lab hc (hdom u' (hRS u' hu')) (hIL v hv).2).1 h1
      have : IL.any (STri.has u') = true := List.any_eq_true.2 ⟨v, hv, h2⟩
      simp [restL, this] at hu'
  rw [hX]
  -- the vertices of the leaf
  have hall : ∀ u ∈ P ++ restL IL S, TriDom p q X.deg.length Y.deg.length T u ∧
      ∀ s, STri.has u s = true → Cov p q tab Δ s := by
    intro u hu
    rcases List.mem_append.1 hu with h | h
    · exact ⟨hPdom u h, hPcov u h⟩
    · exact ⟨hdom u (hRS u h), hRcov u h⟩
  have hvert : ∀ a, (∃ u ∈ A, a ∈ tri u) → ∃ s, InDom p q X.deg.length Y.deg.length T s ∧
      Cov p q tab Δ s ∧ lab s = a := by
    rintro a ⟨f, hf, ha⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hf
    obtain ⟨hd, hcv⟩ := hall u hu
    rw [mem_tri_map3] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨u.1, hd.1, hcv _ (by simp [STri.has]), rfl⟩
    · exact ⟨u.2.1, hd.2.1, hcv _ (by simp [STri.has]), rfl⟩
    · exact ⟨u.2.2, hd.2.2, hcv _ (by simp [STri.has]), rfl⟩
  set Dom : Set SV := {u | InDom p q X.deg.length Y.deg.length T u} with hDom
  set g : ℕ → ℕ := fun n => lab' (ψ (Function.invFunOn lab Dom n)) with hgdef
  have hg : ∀ s, InDom p q X.deg.length Y.deg.length T s → g (lab s) = lab' (ψ s) := by
    intro s hs
    simp only [hgdef]
    rw [(labS_injOn hc X.deg.length Y.deg.length T).leftInvOn_invFunOn hs]
  have hginj : Set.InjOn g {a | ∃ u ∈ A, a ∈ tri u} := by
    intro a ha a' ha' he
    obtain ⟨s, hs, hcs, rfl⟩ := hvert a ha
    obtain ⟨s', hs', hcs', rfl⟩ := hvert a' ha'
    rw [hg s hs, hg s' hs'] at he
    have e := labS_injOn hc X'.deg.length Y.deg.length (T - Δ) (psi_dom' hc hknd hvlt hδ hs hcs)
      (psi_dom' hc hknd hvlt hδ hs' hcs') he
    rw [psi_inj' hc hknd hvnd hs hcs hs' hcs' e]
  refine ⟨g, fun a ha a' ha' => hginj (vert_cF ha) (vert_cF ha'), ?_⟩
  rw [relabelOn_cF g hginj, netOf_chain_eq_cF]
  have hmap : A.map (map3' g) = ((P ++ restL IL S).map (map3' ψ)).map (map3' lab') := by
    rw [hA, List.map_map, List.map_map]
    refine List.map_congr_left fun u hu => ?_
    obtain ⟨hd, -⟩ := hall u hu
    simp only [Function.comp_apply, map3', hg _ hd.1, hg _ hd.2.1, hg _ hd.2.2]
  rw [hmap]
  refine cF_congr_cyc ?_ ?_
  · intro f hf
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hf
    obtain ⟨u', hu', hct⟩ := (hcyc y).1 ⟨y, hy, CycR.refl y⟩
    exact ⟨map3' lab' u', List.mem_map.2 ⟨u', hu', rfl⟩, hct.map lab'⟩
  · intro f hf
    obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hf
    obtain ⟨y, hy, hct⟩ := (hcyc u').2 ⟨u', hu', CycR.refl u'⟩
    exact ⟨map3' lab' y, List.mem_map.2 ⟨y, hy, rfl⟩, hct.map lab'⟩

end Tetvol
