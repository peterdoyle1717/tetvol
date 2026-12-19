import Tetvol.T60Check
import Tetvol.LocMove

/-!
# The step of Theorem T (spec notes/lean-spec-T60.md §9.1–§9.5)

`step`: for a certificate that passes `certOK`, at a state `(i, j, T, s)` with `T ≥ 6(k + 2)`, the lower bound
`2 Vof − 10 ≤ Zvol` on the closed chain of the raw gluing follows from the lower bound at every terminal state with
fewer vertices. The play runs on chains (`chk_sound`, `Play.sound`): the root chain is the patch plus the rest
(`chain_split`), and each leaf's chain is a relabelling of a shorter gluing's chain (`leaf_chain`), whose `Zvol`
is the same (`Zvol_relabelOn`).
-/

namespace Tetvol
open Taut TetvolCore

lemma Play.ok_shift {V : Type*} [LinearOrder V] {Leaf : Chain V → ℤ → ℤ → Prop} (e : ℤ) :
    ∀ (P : Play V) (X : Chain V) (w n : ℤ), P.ok Leaf X w n → P.ok (fun X w n => Leaf X (w - e) n) X (w + e) n
  | .leaf, X, w, n, h => by
      show Leaf X (w + e - e) n
      rwa [add_sub_cancel_right]
  | .f3 x a b c k, X, w, n, h => by
      obtain ⟨h1, h2, h3⟩ := h
      refine ⟨h1, h2, ?_⟩
      have := Play.ok_shift e k _ _ _ h3
      rwa [show w - 1 + e = w + e - 1 by ring] at this
  | .f4 x y p z q k1 k2, X, w, n, h => by
      obtain ⟨h1, h2, h3, h4⟩ := h
      refine ⟨h1, h2, ?_, ?_⟩
      · have := Play.ok_shift e k1 _ _ _ h3
        rwa [show w - 1 + e = w + e - 1 by ring] at this
      · have := Play.ok_shift e k2 _ _ _ h4
        rwa [show w - 1 + e = w + e - 1 by ring] at this
  | .fc a b p q kc kf, X, w, n, h => by
      obtain ⟨h1, h2, h3, h4⟩ := h
      refine ⟨h1, h2, ?_, Play.ok_shift e kf _ _ _ h4⟩
      have := Play.ok_shift e kc _ _ _ h3
      rwa [show w - 1 + e = w + e - 1 by ring] at this

lemma pure_ori' (a b c : ℕ) : Pure 3 (ori a b c : Chain ℕ) := by
  by_cases h1 : a = b
  · subst h1; rw [ori_self12]; exact SuppP.zero _
  by_cases h2 : b = c
  · subst h2; rw [ori_self23]; exact SuppP.zero _
  by_cases h3 : a = c
  · subst h3; rw [ori_self13]; exact SuppP.zero _
  exact pure_ori h1 h3 h2

lemma pure_cF (A : List (ℕ × ℕ × ℕ)) : Pure 3 (cF A) :=
  Finset.sum_induction _ (Pure 3) (fun _ _ hx hy => SuppP.add hx hy) (SuppP.zero _) fun _ _ => pure_ori' _ _ _

end Tetvol

namespace Tetvol.T60
open Taut Tetvol TetvolCore

/-- `Vof` of the (6,0) caps -/
def VofC (i j T : ℕ) : ℤ :=
  match caps60[i]?, caps60[j]? with
  | some X, some Y => 2 + (T : ℤ) + (capA6I X + capA6I Y) / 6
  | _, _ => 0

/-- the lower bound at a state -/
def LowerAt (i j T s : ℕ) : Prop :=
  ∀ X Y R, caps60[i]? = some X → caps60[j]? = some Y → rawTS X Y T s = some R →
    bdry (netOf R).chain = 0 → 2 * VofC i j T - 10 ≤ (Zvol (netOf R).chain : ℤ)

/-- the lower bound at every terminal state with `V` vertices -/
def LowerV (V : ℤ) : Prop :=
  ∀ i j T s, i ∈ terms → j ∈ terms → 12 ≤ T → T % 6 = 0 → s < 6 → VofC i j T = V → LowerAt i j T s

lemma domB_inDom {n0 n1 : ℕ} {H T : ℤ} (hHT : H < T) {s : SV} (h : domB n0 H s = true) :
    InDom 6 0 n0 n1 T s := by
  cases s with
  | B i => simpa [domB, InDom] using h
  | U k => simp [domB] at h
  | L x y =>
    simp only [domB, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨?_, h.2.1, by omega⟩
    simp only [Red]; push_cast; omega

lemma innerB_spec {n0 n1 : ℕ} {M T : ℤ} (hMT : M < T) {s : SV} (h : innerB n0 M s = true) :
    LowM 6 0 M s ∧ InDom 6 0 n0 n1 T s := by
  cases s with
  | B i => simpa [innerB, InDom, LowM] using h
  | U k => simp [innerB] at h
  | L x y =>
    simp only [innerB, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨h.2.2, ?_, h.2.1, by omega⟩
    simp only [Red]; push_cast; omega

lemma innerB_domB {n0 : ℕ} {M H : ℤ} (hMH : M ≤ H) {s : SV} (h : innerB n0 M s = true) : domB n0 H s = true := by
  cases s with
  | B i => simpa [innerB, domB] using h
  | U k => simp [innerB] at h
  | L x y =>
    simp only [innerB, domB, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨h.1, h.2.1, by omega⟩

lemma covB_cov {tab : List (SV × ℕ)} {dT : ℤ} {s : SV} (h : covB tab dT s = true) : Cov 6 0 tab dT s := by
  intro hcase
  cases s with
  | B i => simpa [covB] using h
  | U k =>
    rcases hcase with ⟨i, hi⟩ | ⟨x, y, hxy, -⟩
    · cases hi
    · cases hxy
  | L x y =>
    rcases hcase with ⟨i, hi⟩ | ⟨x', y', hxy, hl⟩
    · cases hi
    · simp only [SV.L.injEq] at hxy
      obtain ⟨rfl, rfl⟩ := hxy
      simp only [covB, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with h | h
      · omega
      · simpa using h

lemma keyB_spec {dT : ℤ} {s : SV} (h : keyB dT s = true) :
    (∃ i, s = .B i) ∨ (∃ x y, s = .L x y ∧ level 6 0 (x, y) ≤ dT) := by
  cases s with
  | B i => exact Or.inl ⟨i, rfl⟩
  | U k => simp [keyB] at h
  | L x y => exact Or.inr ⟨x, y, rfl, by simpa [keyB] using h⟩

lemma hu60 : level 6 0 (unitLevel 6 0) = (Nat.gcd 6 0 : ℤ) := by decide

/-- **The step.** -/
theorem step (hF2 : ∀ X ∈ caps60, F2 X) (c : Cert) (hc : certOK c = true) {j T s : ℕ} (hj : j ∈ terms)
    (hT : 6 * (c.k + 2) ≤ T) (hT6 : T % 6 = 0) (hs : s < 6)
    (ih : ∀ V' < VofC c.i j T, LowerV V') : LowerAt c.i j T s := by
  intro X Y R hX hY hR hbd
  have hc0 : 0 < 6 + 0 := by norm_num
  have hFX := hF2 X (List.mem_of_getElem? hX)
  have hFY := hF2 Y (List.mem_of_getElem? hY)
  -- the certificate's facts
  simp only [certOK, hX, Bool.and_eq_true] at hc
  obtain ⟨hci, hc⟩ := hc
  rcases hSX : capS X with _ | SX
  · simp [hSX] at hc
  simp only [hSX, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hILc, hmeet⟩, hdist⟩, hP0D⟩, hchk⟩ := hc
  set n0 := X.deg.length with hn0
  set n1 := Y.deg.length with hn1
  set lab := labS 6 0 n0 n1 with hlab
  set V := VofC c.i j T with hV
  have hHM : 6 * (c.k : ℤ) + (((6 : ℕ) : ℤ) + ((0 : ℕ) : ℤ)) = 6 * (c.k : ℤ) + ((6 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) := by
    ring
  -- the gluing
  obtain ⟨S, hS, rfl⟩ := rawG_eq_some (by simpa only [rawTS] using hR)
  have hw : level 6 0 (wposN 6 0 T s) = T := level_wposN hu60 T (by simpa using Nat.dvd_of_mod_eq_zero hT6) s
  have hTM : 6 * (c.k : ℤ) + (((6 : ℕ) : ℤ) + ((0 : ℕ) : ℤ)) < level 6 0 (wposN 6 0 T s) := by
    rw [hw]; push_cast; omega
  have hHT : 6 * (c.k : ℤ) + ((6 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) < (T : ℤ) := by push_cast; omega
  have hIL : ∀ v ∈ c.IL, LowM 6 0 (6 * (c.k : ℤ)) v ∧ InDom 6 0 n0 n1 (level 6 0 (wposN 6 0 T s)) v :=
    fun v hv => innerB_spec (by rw [hw]; push_cast; omega) (hILc v hv)
  have hdom : ∀ u ∈ S, TriDom 6 0 n0 n1 (level 6 0 (wposN 6 0 T s)) u := symG_dom hc0 hFX hFY hS
  have hmeet' : ∀ u ∈ SX ++ latUpTo 6 0 (6 * (c.k : ℤ) + (((6 : ℕ) : ℤ) + ((0 : ℕ) : ℤ))),
      ∃ v ∈ c.IL, STri.has u v = true := by rw [hHM]; exact hmeet
  have hsplit := chain_split hc0 hFX hFY (M := 6 * (c.k : ℤ)) (by positivity) hTM hS hSX hIL hmeet'
    (by rw [hHM]; exact hdist)
  rw [hHM] at hsplit
  set Rc := cF ((restL c.IL S).map (map3' lab)) with hRc
  -- the play on chains
  let LeafP : Chain ℕ → ℤ → ℤ → Prop := fun X' w' n' =>
    bdry X' = 0 → Pure 3 X' → 2 * (w' + V) - 10 - n' ≤ (Zvol X' : ℤ)
  have hplay := chk_sound (inner := fun x => c.IL.contains x)
    (dom := domB n0 (6 * (c.k : ℤ) + ((6 : ℕ) : ℤ) + ((0 : ℕ) : ℤ))) (key := cycN)
    (lf := leafOK X c.k c.IL) (lab := lab) (R := Rc) (Leaf := LeafP)
    (fun u => cycR_cycN u)
    (fun u v hu hv he => labS_injOn hc0 n0 n1 T (domB_inDom hHT hu) (domB_inDom hHT hv) he)
    (fun x hx => innerB_domB (by push_cast; omega) (hILc x (by simpa using hx)))
    (fun x hx => by
      have hx' : x ∈ c.IL := by simpa using hx
      exact nbhd_restL hc0 hdom hx' (hIL x hx').2)
    ?leaf c.tree (SX ++ latUpTo 6 0 (6 * (c.k : ℤ) + ((6 : ℕ) : ℤ) + ((0 : ℕ) : ℤ))) 0 0
    (fun u hu => ⟨(hP0D u hu).1.1, (hP0D u hu).1.2, (hP0D u hu).2⟩) hchk
  case leaf =>
    intro d P w' n' hlf hPD hbdX hPure
    simp only [leafOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at hlf
    obtain ⟨⟨⟨hlf, hPmeet⟩, hPdist⟩, hPcov⟩ := hlf
    obtain ⟨⟨⟨⟨⟨⟨hn, hw'⟩, hjt⟩, hd6⟩, hdM⟩, hds⟩, hlf⟩ := hlf
    rcases hX' : caps60[d.j]? with _ | X'
    · simp [hX'] at hlf
    rcases hSX' : capS X' with _ | SX'
    · simp [hX', hSX'] at hlf
    simp only [hX', hSX', Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hlf
    obtain ⟨⟨⟨⟨harea, hknd⟩, hvnd⟩, htab⟩, hpatch⟩ := hlf
    have hFX' := hF2 X' (List.mem_of_getElem? hX')
    have hδ : level 6 0 (delta 6 0 d.dT d.ds) = (d.dT : ℤ) :=
      level_delta hc0 hu60 (by simpa using Nat.dvd_of_mod_eq_zero hd6)
    have hpatch' : cycSetEq (P.map (map3' (psi 6 0 d.tab (delta 6 0 d.dT d.ds))))
        (SX' ++ latUpTo 6 0 (6 * (c.k : ℤ) + (((6 : ℕ) : ℤ) + ((0 : ℕ) : ℤ)) - (d.dT : ℤ))) = true := by
      rw [hHM]; exact hpatch
    obtain ⟨S', hS', g, hginj, hrel⟩ := leaf_chain hc0 hFX hFX' hFY hSX hSX' hδ (by positivity)
      (M := 6 * (c.k : ℤ)) (by push_cast; omega) hknd hvnd (fun e he => (htab e he).1)
      (fun kk hkk => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hkk
        exact keyB_spec (htab e he).2)
      hpatch' hTM hS hIL hmeet'
      (fun u hu => ⟨domB_inDom (by rw [hw]; exact hHT) (hPD u hu).1,
        domB_inDom (by rw [hw]; exact hHT) (hPD u hu).2.1, domB_inDom (by rw [hw]; exact hHT) (hPD u hu).2.2⟩)
      (fun u hu s' hs' => by
        obtain ⟨⟨h1, h2⟩, h3⟩ := hPcov u hu
        rw [has_iff] at hs'
        rcases hs' with rfl | rfl | rfl
        exacts [covB_cov h1, covB_cov h2, covB_cov h3])
      hPmeet hPdist
    -- the shorter gluing
    have hdT : d.dT ≤ T := by omega
    rw [wrap_eq hc0 (by simpa using Nat.dvd_of_mod_eq_zero hT6) (by simpa using Nat.dvd_of_mod_eq_zero hd6) hdT,
      symG_translate hc0] at hS'
    set R' := S'.map fun u => TetvolCore.rot (map3' (labS 6 0 X'.deg.length Y.deg.length) u) with hR'
    have hR'eq : rawTS X' Y (T - d.dT) ((s + d.ds) % Nat.gcd 6 0) = some R' := by
      simp only [rawTS, rawG, hS', Option.map_some]; rfl
    have hbd' : bdry (netOf R').chain = 0 := by
      rw [← hrel, bdry_relabelOn g (injOn_of_vert hginj), hbdX, map_zero]
    have hZ : (Zvol (netOf R').chain : ℤ) = Zvol (lsum lab P + Rc) := by
      rw [← hrel, Zvol_relabelOn hbdX hPure hginj]
    -- the induction hypothesis at the leaf
    have hVof : VofC d.j j (T - d.dT) = V + w' := by
      simp only [hV, VofC, hX, hY, hX']
      rw [harea, Nat.cast_sub hdT]
      rw [show capA6I X + 6 * ((d.dT : ℤ) + w') + capA6I Y = (capA6I X + capA6I Y) + ((d.dT : ℤ) + w') * 6 by ring,
        Int.add_mul_ediv_right _ _ (by norm_num)]
      ring
    have hjt' : d.j ∈ terms := by simpa using hjt
    have hL := ih (V + w') (by omega) d.j j (T - d.dT) ((s + d.ds) % 6) hjt' hj (by omega)
      (by omega) (Nat.mod_lt _ (by norm_num)) hVof X' Y R' hX' hY (by simpa using hR'eq) hbd'
    rw [hZ] at hL
    linarith
  -- assemble
  have hroot : (c.tree.num lab).ok LeafP ((netOf (S.map fun u => TetvolCore.rot (map3' lab u))).chain) 0 0 := by
    rw [hsplit]; exact hplay
  have hsh := Play.ok_shift V _ _ _ _ hroot
  have hpure : Pure 3 (netOf (S.map fun u => TetvolCore.rot (map3' lab u))).chain := by
    rw [netOf_chain_eq_cF]; exact pure_cF _
  have := Play.sound (Leaf := fun X w n => LeafP X (w - V) n)
    (fun X' w' n' h hb hp => by
      have := h hb hp
      rwa [show w' - V + V = w' by ring] at this) _ _ _ _ hbd hpure hsh
  simpa using this

end Tetvol.T60
