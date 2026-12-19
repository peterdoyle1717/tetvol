import Tetvol.Tube
import Tetvol.LocMove

/-!
# The capped-tube theorem (M7)

The certificate's locality check `locOK` (TetvolCore/Tube.lean §6) gives, on raw gluings, the two facts the
induction on the vertex count uses: a move carries the capped tube, a 6-net, to its results' capped tubes, 6-nets
with one vertex fewer, and the tube's shortfall is the maximum over the results of `w +` theirs (`w = 1` for F3,
`0` for F4); the half turn exchanges the caps. Spec: notes/lean-spec-L3-M3-locality.md.
-/

namespace Tetvol
open Taut TetvolCore

private lemma len1 {α : Type*} {l : List α} (h : l.length = 1) : ∃ x, l = [x] := by
  match l, h with | [x], _ => exact ⟨x, rfl⟩

private lemma len2 {α : Type*} {l : List α} (h : l.length = 2) : ∃ x y, l = [x, y] := by
  match l, h with | [x, y], _ => exact ⟨x, y, rfl⟩

private lemma len3 {α : Type*} {l : List α} (h : l.length = 3) : ∃ x y z, l = [x, y, z] := by
  match l, h with | [x, y, z], _ => exact ⟨x, y, z, rfl⟩

private lemma len4 {α : Type*} {l : List α} (h : l.length = 4) : ∃ x y z w, l = [x, y, z, w] := by
  match l, h with | [x, y, z, w], _ => exact ⟨x, y, z, w, rfl⟩

/-- a vertex of a face of a symbolic gluing is a vertex of the numbered net -/
lemma mem_verts_of_has {S : List STri} {f : SV → ℕ} {u : STri} (hu : u ∈ S) {s : SV} (hs : STri.has u s = true) :
    f s ∈ (netOf (S.map fun u => TetvolCore.rot (map3' f u))).verts := by
  rw [Net.verts, mem_vertsOf]
  refine ⟨tri (TetvolCore.rot (map3' f u)), Finset.mem_image.2 ⟨_, mem_netOf_map.2 ⟨u, hu, rfl⟩, rfl⟩, ?_⟩
  rw [tri_rot, mem_tri_map3]
  rw [has_iff] at hs
  rcases hs with rfl | rfl | rfl <;> simp

lemma capA6I_eq {a b : ℕ} (X : Cap a b) : capA6I X = capA6 X := rfl

/-- a checked direct state glues -/
lemma glue_of_dOK {a b : ℕ} {caps : List (Cap a b)} {refs : List RefData} {e : DState}
    (h : dOK caps refs e = true) {X Y : Cap a b} (hX : caps[e.i]? = some X) (hY : caps[e.j]? = some Y) :
    ∃ V F, glueTSN X Y e.T e.s = some (V, F) := by
  simp only [dOK, Bool.and_eq_true, beq_iff_eq] at h
  have h1 := h.1.1.1.2
  rw [glueAt_eq hX hY] at h1
  rcases hg : glueTSN X Y e.T e.s with _ | ⟨V, F⟩
  · rw [hg] at h1; simp at h1
  · exact ⟨V, F, rfl⟩

namespace TubeData
variable {a b : ℕ} (D : TubeData a b)

/-! ## What the certificate's locality check says -/

lemma locOK_of (h : D.certOK = true) : D.locOK = true := by
  simp only [certOK, Bool.and_eq_true] at h; exact h.2

lemma locOK_parts (h : D.locOK = true) : level a b (unitLevel a b) = (Nat.gcd a b : ℤ) ∧
    (∀ X ∈ D.caps, F2 X) ∧ ∀ i < D.n, D.brOK i = true := by
  simp only [locOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1.1.1, fun X hX => F2.of (h.1.1.2 X hX), h.2⟩

lemma c_pos (hR : D.Range) : 0 < a + b := by
  have h := D.d_pos hR
  simp only [TubeData.d] at h
  by_contra h0
  have ha : a = 0 := by omega
  have hb : b = 0 := by omega
  subst ha hb; simp at h

/-- what `movesOK` says about the number of results -/
lemma res_len (hmv : D.movesOK = true) {i : ℕ} {m : Move} (hm : D.mv[i]? = some (some m)) :
    m.res.length = if m.f3 then 1 else 2 := by
  have hi := D.i_lt_of_mv hmv hm
  simp only [movesOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hmv
  have h := hmv.2 i hi
  rw [hm] at h
  rcases hX : D.caps[i]? with _ | X
  · rw [hX] at h; simp at h
  · rw [hX] at h
    simp only [Bool.and_eq_true] at h
    have h1 := h.1
    split_ifs at h1 ⊢ <;> exact beq_iff_eq.1 h1

/-- what `brOK` says about a cap with a move -/
lemma brOK_spec {i : ℕ} (h : D.brOK i = true) {m : Move} (hm : D.mv[i]? = some (some m)) :
    ∃ B X SX, D.caps[i]? = some X ∧ capS X = some SX ∧ starOK X B = true ∧ m.f3 = (B.link.length == 3) ∧
      B.res.length = m.res.length ∧ (∀ r br, (r, br) ∈ m.res.zip B.res → D.resOK X B r br = true) ∧
      (B.res.map (·.diag)).Nodup ∧ freeIn B (SX ++ latUpTo a b (2 * ((a : ℤ) + b))) = true ∧
      ∀ j < D.n, ∀ T ∈ D.lens (D.TV m) (2 * D.c + 1), ∀ s < D.d, ∀ Y, D.caps[j]? = some Y →
        ∀ S, symG X Y (wposN a b T s) = some S → freeIn B S = true := by
  unfold brOK at h
  rw [hm] at h
  rcases hB : D.br[i]? with _ | _ | B <;> (try rw [hB] at h)
  · simp at h
  · simp at h
  rcases hX : D.caps[i]? with _ | X <;> (try rw [hX] at h)
  · simp at h
  rcases hSX : capS X with _ | SX
  · simp [hSX] at h
  simp only [hSX, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hst, hf3⟩, hlen⟩, hres⟩, hnd⟩, hQ, hall⟩ := h
  refine ⟨B, X, SX, rfl, hSX, hst, beq_iff_eq.1 hf3, beq_iff_eq.1 hlen, fun r br hrb => ?_,
    of_decide_eq_true hnd, ?_, ?_⟩
  · exact (List.all_eq_true.1 hres) (r, br) hrb
  · simp only [TubeData.c] at hQ; push_cast at hQ; exact hQ
  · intro j hj T hT s hs Y hY S hS
    have h1 := List.all_eq_true.1 hall j (List.mem_range.2 hj)
    have h2 := List.all_eq_true.1 h1 T hT
    have h3 := List.all_eq_true.1 h2 s (List.mem_range.2 hs)
    simp only [hY, hS] at h3
    exact h3

/-- what `starOK` says -/
lemma starOK_spec {X : Cap a b} {B : Branch} {SX : List STri} (hSX : capS X = some SX)
    (h : starOK X B = true) :
    (B.link.length = 3 ∨ B.link.length = 4) ∧ B.link.Nodup ∧ SV.B B.v ∉ B.link ∧
      cycSetEq (SX.filter (·.has (.B B.v))) (starFaces (.B B.v) B.link) = true := by
  unfold starOK at h
  rw [hSX] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hl, hnd⟩, hnc⟩, hcyc, -⟩ := h
  refine ⟨hl, hnd, fun hm => ?_, hcyc⟩
  rw [List.contains_iff_mem.2 hm] at hnc
  cases hnc

/-- beyond `2c`, the free-diagonal check on the bottom cap and the lattice up to `2c` covers the whole gluing: a
face meeting the link has a low vertex, so it is one of the checked faces -/
lemma freeIn_ext {X Y : Cap a b} (hc : 0 < a + b) (hFX : F2 X) (hFY : F2 Y) {w : ℤ × ℤ}
    (hT : 2 * ((a : ℤ) + b) < level a b w) {S : List STri} (hS : symG X Y w = some S) {SX : List STri}
    (hSX : capS X = some SX) {B : Branch}
    (hstar : cycSetEq (SX.filter (·.has (.B B.v))) (starFaces (.B B.v) B.link) = true)
    (hQ : freeIn B (SX ++ latUpTo a b (2 * ((a : ℤ) + b))) = true) : freeIn B S = true := by
  have hT' : (a : ℤ) + b < level a b w := by omega
  have key : ∀ u ∈ S, ∀ x y : SV, (SV.B B.v, x, y) ∈ starFaces (.B B.v) B.link →
      (STri.has u x = true ∨ STri.has u y = true) → u ∈ SX ++ latUpTo a b (2 * ((a : ℤ) + b)) := by
    intro u hu x y hxy hxy'
    rcases hxy' with h | h
    · exact mem_Q_of_low hc hFX hFY hT hS hSX hu
        (link_low hc hFX hFY hT' hS hSX hstar ⟨_, hxy, has_iff.2 (Or.inr (Or.inl rfl))⟩) h
    · exact mem_Q_of_low hc hFX hFY hT hS hSX hu
        (link_low hc hFX hFY hT' hS hSX hstar ⟨_, hxy, has_iff.2 (Or.inr (Or.inr rfl))⟩) h
  unfold freeIn at hQ ⊢
  revert hQ
  rcases hl : B.link with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, l⟩⟩⟩⟩⟩ <;> intro hQ
  · simp at hQ
  · simp at hQ
  · simp at hQ
  · simp only [List.all_eq_true] at hQ ⊢
    intro u hu
    by_cases h1 : STri.has u x1 = true
    · exact hQ u (key u hu x1 x2 (by rw [hl]; simp [starFaces]) (Or.inl h1))
    · simp [h1]
  · simp only [List.all_eq_true] at hQ ⊢
    intro u hu
    by_cases h1 : STri.has u x1 = true ∨ STri.has u x2 = true
    · exact hQ u (key u hu x1 x2 (by rw [hl]; simp [starFaces]) h1)
    · simp only [not_or, Bool.not_eq_true] at h1
      simp [h1.1, h1.2]
  · simp at hQ

/-! ## A move, on raw gluings -/

/-- a result's child, given the parent's flattening `Nf`: the child's raw gluing is a 6-net with `Nf`'s vertex
count and tetrahedral volume, and its `Vof` is one less -/
lemma child_of (hc : D.certOK = true) {i j T s : ℕ} (hA : D.Adm i j T s) {m : Move} (hm : D.mvAt i T = some m)
    {X Y : Cap a b} (hX : D.caps[i]? = some X) (hY : D.caps[j]? = some Y) {B : Branch} {SX : List STri}
    (hSX : capS X = some SX) {S : List STri} (hS : symG X Y (wposN a b T s) = some S)
    {r : ℕ × ℕ × ℕ} (hr : r ∈ m.res) {br : BRes} (hok : D.resOK X B r br = true)
    (hBv : InDom a b X.deg.length Y.deg.length T (.B B.v))
    (hnewD : ∀ nf ∈ newFaces B.link br.diag, TriDom a b X.deg.length Y.deg.length T nf) {Nf : Net ℕ}
    (hNfF : Nf.faces =
      (netOf (S.map fun u => TetvolCore.rot (map3' (labS a b X.deg.length Y.deg.length) u))).faces.filter
        (fun f => B.v ∉ tri f) ∪ ((newFaces B.link br.diag).map (map3' (labS a b X.deg.length Y.deg.length))).toFinset)
    (hNf : IsNet Nf)
    (hNfv : Nf.verts =
      (netOf (S.map fun u => TetvolCore.rot (map3' (labS a b X.deg.length Y.deg.length) u))).verts.erase B.v) :
    ∃ X' R', D.caps[r.1]? = some X' ∧ rawTS X' Y (T - r.2.1) ((s + r.2.2) % D.d) = some R' ∧ IsNet (netOf R') ∧
      (netOf R').verts.card = Nf.verts.card ∧ tetvol (netOf R') = tetvol Nf ∧
      D.Vof r.1 j (T - r.2.1) + 1 = D.Vof i j T := by
  obtain ⟨hmv, hra, -, -, -, -⟩ := D.certOK_parts hc
  have hRg := D.range_of hra
  have hc0 := D.c_pos hRg
  obtain ⟨hu, hF2, -⟩ := D.locOK_parts (D.locOK_of hc)
  obtain ⟨X', SX0, SX', hX', hSX0, hSX', hTab, harea, hpatch⟩ := D.resOK_spec hc0 hok
  rw [hSX] at hSX0; obtain rfl := Option.some.inj hSX0
  obtain ⟨-, hdΔ, -, -⟩ := D.res_of hmv ((D.mvAt_eq_some).1 hm).1 hr
  have hTm := ((D.mvAt_eq_some).1 hm).2
  have hmax := le_maxDT hr
  simp only [TubeData.TV, TubeData.c, TubeData.d] at hTm
  have hTV' : a + b + Nat.gcd a b + r.2.1 ≤ T := by omega
  obtain ⟨R', h1, h2, h3, h4⟩ := result_child hc0 hu (hF2 X (List.mem_of_getElem? hX))
    (hF2 X' (List.mem_of_getElem? hX')) (hF2 Y (List.mem_of_getElem? hY)) hSX hSX'
    (Nat.dvd_of_mod_eq_zero hA.hT) (Nat.dvd_of_mod_eq_zero hdΔ) hTV' hTab hpatch hS hBv hnewD hNfF hNf hNfv
  refine ⟨X', R', hX', h1, h2, h3, h4, ?_⟩
  simp only [Vof, hX, hY, hX']
  have hle : r.2.1 ≤ T := by omega
  rw [Nat.cast_sub hle]
  have e : capA6I X' + capA6I Y = (capA6I X + capA6I Y) + ((r.2.1 : ℤ) - 1) * 6 := by linarith
  rw [e, Int.add_mul_ediv_right _ _ (by norm_num)]
  ring

/-- **A move, on raw gluings.** At a state where the bottom cap's move applies, the capped tube being a 6-net, each
result's capped tube is a 6-net with one vertex fewer (and `Vof` one less), and the tube's shortfall is the maximum
over the results of `w +` the result's (`w = 1` for F3, `0` for F4). -/
theorem move_raw (hc : D.certOK = true) {i j T s : ℕ} (hA : D.Adm i j T s) {m : Move}
    (hm : D.mvAt i T = some m) {X Y : Cap a b} (hX : D.caps[i]? = some X) (hY : D.caps[j]? = some Y)
    {R : List (ℕ × ℕ × ℕ)} (hR : rawTS X Y T s = some R) (hN : IsNet (netOf R)) :
    (∀ r ∈ m.res, ∃ X' R', D.caps[r.1]? = some X' ∧ rawTS X' Y (T - r.2.1) ((s + r.2.2) % D.d) = some R' ∧
        IsNet (netOf R') ∧ (netOf R').verts.card + 1 = (netOf R).verts.card ∧
        D.Vof r.1 j (T - r.2.1) + 1 = D.Vof i j T) ∧
    ∀ M : ℤ, (∀ r ∈ m.res, ∀ X' R', D.caps[r.1]? = some X' →
          rawTS X' Y (T - r.2.1) ((s + r.2.2) % D.d) = some R' →
          (if m.f3 then 1 else 0) + shortfall (netOf R') ≤ M) →
        (∃ r ∈ m.res, ∃ X' R', D.caps[r.1]? = some X' ∧ rawTS X' Y (T - r.2.1) ((s + r.2.2) % D.d) = some R' ∧
          (if m.f3 then 1 else 0) + shortfall (netOf R') = M) →
        shortfall (netOf R) = M := by
  obtain ⟨hmv, hra, -, -, -, -⟩ := D.certOK_parts hc
  have hRg := D.range_of hra
  have hc0 := D.c_pos hRg
  obtain ⟨hu, hF2, hbr⟩ := D.locOK_parts (D.locOK_of hc)
  obtain ⟨hm1, hTm⟩ := (D.mvAt_eq_some).1 hm
  obtain ⟨B, X0, SX, hX0, hSX, hst, hf3, hlen, hres, hnd, hQ, hall⟩ := D.brOK_spec (hbr i hA.hi) hm1
  rw [hX] at hX0; obtain rfl := Option.some.inj hX0
  obtain ⟨hl34, hlnd, hnv, hstar⟩ := starOK_spec hSX hst
  have hFX := hF2 X (List.mem_of_getElem? hX)
  have hFY := hF2 Y (List.mem_of_getElem? hY)
  obtain ⟨S, hS, rfl⟩ := rawG_eq_some hR
  have hdT : Nat.gcd a b ∣ T := Nat.dvd_of_mod_eq_zero hA.hT
  have hw : level a b (wposN a b T s) = T := level_wposN hu T hdT s
  have hd := D.d_pos hRg
  have hTV0 : D.c + D.d ≤ T := by simp only [TubeData.TV] at hTm; omega
  have hT' : (a : ℤ) + b < level a b (wposN a b T s) := by
    rw [hw]; simp only [TubeData.c, TubeData.d] at hTV0 hd; omega
  -- the free facts on the whole gluing
  have hfree : freeIn B S = true := by
    by_cases h2 : T ≤ 2 * D.c
    · refine hall j hA.hj T ?_ s hA.hs Y hY S hS
      simp only [lens, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨by omega, hTm, hA.hT⟩
    · refine freeIn_ext hc0 hFX hFY ?_ hS hSX hstar hQ
      rw [hw]; simp only [TubeData.c] at h2; omega
  -- the link's vertices are in the numbering's domain; `B v` is a vertex of the net
  have hLD : ∀ x, (∃ st ∈ starFaces (.B B.v) B.link, STri.has st x = true) →
      InDom a b X.deg.length Y.deg.length T x := fun x hx => by
    have := link_dom hc0 hFX hFY hT' hS hSX hstar hx; rwa [hw] at this
  have hstarv : ∀ st ∈ starFaces (.B B.v) B.link, STri.has st (.B B.v) = true →
      InDom a b X.deg.length Y.deg.length T (.B B.v) ∧
      B.v ∈ (netOf (S.map fun u => TetvolCore.rot (map3' (labS a b X.deg.length Y.deg.length) u))).verts := by
    intro st hst hh
    refine ⟨?_, ?_⟩
    · have := dom_of_has (star_dom hc0 hFX hFY hT' hS hSX hstar hst) hh; rwa [hw] at this
    · obtain ⟨u, hu, -⟩ := memC_of_cycSetEq_right hstar ⟨st, hst, CycR.refl st⟩
      obtain ⟨SY, hSeq, -⟩ := symG_parts hc0 hFX hFY hT' hS hSX
      have huS : u ∈ S := by
        rw [hSeq]; exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_filter.1 hu).1)))
      have hub : STri.has u (.B B.v) = true := by simpa using (List.mem_filter.1 hu).2
      exact mem_verts_of_has (f := labS a b X.deg.length Y.deg.length) huS hub
  rcases hl34 with h3 | h4
  · -- F3
    obtain ⟨x1, x2, x3, hl⟩ := len3 h3
    have hf : m.f3 = true := by rw [hf3, h3]; rfl
    have hr1 : m.res.length = 1 := by rw [D.res_len hmv hm1, hf]; rfl
    obtain ⟨r, hmr⟩ := len1 hr1
    obtain ⟨br, hbr1⟩ := len1 (hlen.trans hr1)
    have hok : D.resOK X B r br = true := hres r br (by rw [hmr, hbr1]; simp)
    have hst1 : (SV.B B.v, x1, x2) ∈ starFaces (.B B.v) B.link := by rw [hl]; simp [starFaces]
    have hst2 : (SV.B B.v, x2, x3) ∈ starFaces (.B B.v) B.link := by rw [hl]; simp [starFaces]
    obtain ⟨hBv, hvN⟩ := hstarv _ hst1 (has_iff.2 (Or.inl rfl))
    obtain ⟨hNf, hNfv, hNfF, htv⟩ := flat3_facts hc0 hFX hFY hT' hS hSX hstar hlnd hnv hN hl
      (freeP3_of_freeIn hl hfree) br.diag
    have hnewD : ∀ nf ∈ newFaces B.link br.diag, TriDom a b X.deg.length Y.deg.length T nf := by
      intro nf hnf
      rw [hl] at hnf
      simp only [newFaces, List.mem_singleton] at hnf
      subst hnf
      exact ⟨hLD x1 ⟨_, hst1, has_iff.2 (Or.inr (Or.inl rfl))⟩, hLD x2 ⟨_, hst1, has_iff.2 (Or.inr (Or.inr rfl))⟩,
        hLD x3 ⟨_, hst2, has_iff.2 (Or.inr (Or.inr rfl))⟩⟩
    obtain ⟨X', R', hX', hR', hN', hcard', htv', hV'⟩ := D.child_of hc hA hm hX hY hSX hS
      (by rw [hmr]; exact List.mem_singleton_self r) hok hBv hnewD hNfF hNf hNfv
    have hcN : (netOf R').verts.card + 1 =
        (netOf (S.map fun u => TetvolCore.rot (map3' (labS a b X.deg.length Y.deg.length) u))).verts.card := by
      rw [hcard', hNfv, Finset.card_erase_of_mem hvN]
      have := Finset.card_pos.2 ⟨_, hvN⟩; omega
    refine ⟨fun r0 hr0 => ?_, fun M hle hex => ?_⟩
    · rw [hmr, List.mem_singleton] at hr0; subst hr0
      exact ⟨X', R', hX', hR', hN', hcN, hV'⟩
    · obtain ⟨r0, hr0, X'', R'', hX'', hR'', hM⟩ := hex
      rw [hmr, List.mem_singleton] at hr0; subst hr0
      rw [hX'] at hX''; obtain rfl := Option.some.inj hX''
      rw [hR'] at hR''; obtain rfl := Option.some.inj hR''
      rw [← hM]
      simp only [hf, ↓reduceIte]
      unfold shortfall
      rw [htv, ← hcN, htv']
      push_cast; ring
  · -- F4
    obtain ⟨y, p', z, q', hl⟩ := len4 h4
    have hf : m.f3 = false := by rw [hf3, h4]; rfl
    have hr2 : m.res.length = 2 := by rw [D.res_len hmv hm1, hf]; rfl
    obtain ⟨r1, r2, hmr⟩ := len2 hr2
    obtain ⟨br1, br2, hbr2⟩ := len2 (hlen.trans hr2)
    have hdiag : br1.diag ≠ br2.diag := by
      rw [hbr2] at hnd; simpa using hnd
    have hst1 : (SV.B B.v, y, p') ∈ starFaces (.B B.v) B.link := by rw [hl]; simp [starFaces]
    have hst3 : (SV.B B.v, z, q') ∈ starFaces (.B B.v) B.link := by rw [hl]; simp [starFaces]
    obtain ⟨hBv, hvN⟩ := hstarv _ hst1 (has_iff.2 (Or.inl rfl))
    obtain ⟨⟨hN1, hN1v, hN1F⟩, ⟨hN2, hN2v, hN2F⟩, htv⟩ := flat4_facts hc0 hFX hFY hT' hS hSX hstar hlnd hnv hN hl
      (freeP4_of_freeIn hl hfree)
    have hD : ∀ x, x = y ∨ x = p' ∨ x = z ∨ x = q' → InDom a b X.deg.length Y.deg.length T x := by
      rintro x (rfl | rfl | rfl | rfl)
      · exact hLD _ ⟨_, hst1, has_iff.2 (Or.inr (Or.inl rfl))⟩
      · exact hLD _ ⟨_, hst1, has_iff.2 (Or.inr (Or.inr rfl))⟩
      · exact hLD _ ⟨_, hst3, has_iff.2 (Or.inr (Or.inl rfl))⟩
      · exact hLD _ ⟨_, hst3, has_iff.2 (Or.inr (Or.inr rfl))⟩
    have hnewD : ∀ dg, ∀ nf ∈ newFaces B.link dg, TriDom a b X.deg.length Y.deg.length T nf := by
      intro dg nf hnf
      rw [hl] at hnf
      cases dg <;>
        simp only [newFaces, if_true, Bool.false_eq_true, if_false, List.mem_cons, List.mem_nil_iff, or_false,
          ↓reduceIte] at hnf <;>
        rcases hnf with rfl | rfl <;> exact ⟨hD _ (by simp), hD _ (by simp), hD _ (by simp)⟩
    have hch : ∀ r br, (r, br) ∈ m.res.zip B.res → ∃ X' R', D.caps[r.1]? = some X' ∧
        rawTS X' Y (T - r.2.1) ((s + r.2.2) % D.d) = some R' ∧ IsNet (netOf R') ∧
        (netOf R').verts.card + 1 =
          (netOf (S.map fun u => TetvolCore.rot (map3' (labS a b X.deg.length Y.deg.length) u))).verts.card ∧
        D.Vof r.1 j (T - r.2.1) + 1 = D.Vof i j T ∧
        tetvol (netOf R') = if br.diag then
          tetvol ((netOf (S.map fun u => TetvolCore.rot (map3' (labS a b X.deg.length Y.deg.length) u))).flatAt B.v
            (labS a b X.deg.length Y.deg.length y) (labS a b X.deg.length Y.deg.length p')
            (labS a b X.deg.length Y.deg.length z) (labS a b X.deg.length Y.deg.length q'))
        else
          tetvol ((netOf (S.map fun u => TetvolCore.rot (map3' (labS a b X.deg.length Y.deg.length) u))).flatAt B.v
            (labS a b X.deg.length Y.deg.length p') (labS a b X.deg.length Y.deg.length z)
            (labS a b X.deg.length Y.deg.length q') (labS a b X.deg.length Y.deg.length y)) := by
      intro r br hrb
      have hr : r ∈ m.res := (List.of_mem_zip hrb).1
      have hok := hres r br hrb
      have hpos := Finset.card_pos.2 ⟨_, hvN⟩
      rcases hdg : br.diag
      · obtain ⟨X', R', hX', hR', hN', hcard', htv', hV'⟩ := D.child_of hc hA hm hX hY hSX hS hr hok hBv
          (hnewD _) (by rw [hdg]; exact hN2F) hN2 hN2v
        refine ⟨X', R', hX', hR', hN', ?_, hV', by rw [htv']; rfl⟩
        rw [hcard', hN2v, Finset.card_erase_of_mem hvN]; omega
      · obtain ⟨X', R', hX', hR', hN', hcard', htv', hV'⟩ := D.child_of hc hA hm hX hY hSX hS hr hok hBv
          (hnewD _) (by rw [hdg]; exact hN1F) hN1 hN1v
        refine ⟨X', R', hX', hR', hN', ?_, hV', by rw [htv']; rfl⟩
        rw [hcard', hN1v, Finset.card_erase_of_mem hvN]; omega
    obtain ⟨X1, R1, hX1, hR1, hN1', hc1, hV1, ht1⟩ := hch r1 br1 (by rw [hmr, hbr2]; simp)
    obtain ⟨X2, R2, hX2, hR2, hN2', hc2, hV2, ht2⟩ := hch r2 br2 (by rw [hmr, hbr2]; simp)
    have htm : min (tetvol (netOf R1)) (tetvol (netOf R2)) =
        min (tetvol ((netOf (S.map fun u => TetvolCore.rot (map3' (labS a b X.deg.length Y.deg.length) u))).flatAt
          B.v (labS a b X.deg.length Y.deg.length y) (labS a b X.deg.length Y.deg.length p')
          (labS a b X.deg.length Y.deg.length z) (labS a b X.deg.length Y.deg.length q')))
        (tetvol ((netOf (S.map fun u => TetvolCore.rot (map3' (labS a b X.deg.length Y.deg.length) u))).flatAt
          B.v (labS a b X.deg.length Y.deg.length p') (labS a b X.deg.length Y.deg.length z)
          (labS a b X.deg.length Y.deg.length q') (labS a b X.deg.length Y.deg.length y))) := by
      rw [ht1, ht2]
      rcases hb1 : br1.diag <;> rcases hb2 : br2.diag <;> rw [hb1, hb2] at hdiag <;>
        simp only [ne_eq, not_true_eq_false] at hdiag <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        exact min_comm _ _
    have hsf : shortfall (netOf (S.map fun u => TetvolCore.rot (map3' (labS a b X.deg.length Y.deg.length) u))) =
        max (shortfall (netOf R1)) (shortfall (netOf R2)) := by
      have hc12 : (netOf R2).verts.card = (netOf R1).verts.card := by omega
      unfold shortfall
      rw [htv, ← htm, ← hc1, hc12]
      push_cast
      rcases le_total (tetvol (netOf R1)) (tetvol (netOf R2)) with h | h
      · have h' : (tetvol (netOf R1) : ℤ) ≤ tetvol (netOf R2) := by exact_mod_cast h
        rw [min_eq_left h', max_eq_left (by linarith)]; ring
      · have h' : (tetvol (netOf R2) : ℤ) ≤ tetvol (netOf R1) := by exact_mod_cast h
        rw [min_eq_right h', max_eq_right (by linarith)]; ring
    refine ⟨fun r hr => ?_, fun M hle hex => ?_⟩
    · rw [hmr] at hr
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨X1, R1, hX1, hR1, hN1', hc1, hV1⟩
      · exact ⟨X2, R2, hX2, hR2, hN2', hc2, hV2⟩
    · have l1 := hle r1 (by rw [hmr]; simp) X1 R1 hX1 hR1
      have l2 := hle r2 (by rw [hmr]; simp) X2 R2 hX2 hR2
      obtain ⟨r, hr, X'', R'', hX'', hR'', hM⟩ := hex
      simp only [hf, Bool.false_eq_true, ↓reduceIte, zero_add] at l1 l2 hM
      rw [hsf]
      apply le_antisymm (max_le l1 l2)
      rw [hmr] at hr
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [hX1] at hX''; obtain rfl := Option.some.inj hX''
        rw [hR1] at hR''; obtain rfl := Option.some.inj hR''
        rw [← hM]; exact le_max_left _ _
      · rw [hX2] at hX''; obtain rfl := Option.some.inj hX''
        rw [hR2] at hR''; obtain rfl := Option.some.inj hR''
        rw [← hM]; exact le_max_right _ _

/-! ## The capped-tube theorem -/

/-- the terminal families (the spec's T60, Tv51, Q50, Q33, Q42, through `famAt`), on raw gluings: a capped tube of
two terminal caps at a length in the family's range, when it is a 6-net with `Vof` vertices, has the family's
shortfall -/
def TerminalProp : Prop :=
  ∀ i j T s (X Y : Cap a b) R v, D.Adm i j T s → D.famAt i j T = some v → D.caps[i]? = some X →
    D.caps[j]? = some Y → rawTS X Y T s = some R → IsNet (netOf R) →
    ((netOf R).verts.card : ℤ) = D.Vof i j T → shortfall (netOf R) = v

/-- a type with no terminal family has nothing to prove for it -/
lemma terminalProp_of_none (h : D.fam = none) : D.TerminalProp := by
  intro i j T s X Y R v _ hf
  simp [famAt, h] at hf

/-- the capped-tube theorem on raw gluings, by strong induction on the vertex count -/
theorem families_raw (hc : D.certOK = true) (hcaps : capsOK D.caps = true) {refs : List RefData}
    (hdir : ∀ e ∈ D.dir, DirectChecked D.caps refs e) (hT : D.TerminalProp) :
    ∀ V i j T s (X Y : Cap a b) R, D.Adm i j T s → D.c ≤ T → D.caps[i]? = some X → D.caps[j]? = some Y →
      rawTS X Y T s = some R → IsNet (netOf R) → (netOf R).verts.card = V → (V : ℤ) = D.Vof i j T →
      (D.c + D.d ≤ T ∨ ∃ V' F, glueTSN X Y T s = some (V', F) ∧ F.toFinset = R.toFinset) →
      D.Gcert i j T s = some (shortfall (netOf R)) := by
  obtain ⟨hmv, hra, -, hcov, -, -⟩ := D.certOK_parts hc
  have hR := D.range_of hra
  obtain ⟨hu, hF2, -⟩ := D.locOK_parts (D.locOK_of hc)
  have hc0 := D.c_pos hR
  intro V
  induction V using Nat.strong_induction_on with
  | _ V ih =>
    -- the move case, using the induction hypothesis at V − 1 only
    have hmove : ∀ i j T s (X Y : Cap a b) R m, D.Adm i j T s → D.c ≤ T → D.caps[i]? = some X →
        D.caps[j]? = some Y → rawTS X Y T s = some R → IsNet (netOf R) → (netOf R).verts.card = V →
        (V : ℤ) = D.Vof i j T → D.mvAt i T = some m → D.Gcert i j T s = some (shortfall (netOf R)) := by
      intro i j T s X Y R m hA hcT hX hY hg hN hV hVof hm
      have hfa := D.famAt_none_left (j := j) (T := T) (D.term_false_of_mvAt hm)
      obtain ⟨hch, hsf⟩ := D.move_raw hc hA hm hX hY hg hN
      have hres : ∀ r ∈ m.res, ∀ X' R', D.caps[r.1]? = some X' →
          rawTS X' Y (T - r.2.1) ((s + r.2.2) % D.d) = some R' →
          D.resVal m j T s r = some ((if m.f3 then 1 else 0) + shortfall (netOf R')) := by
        intro r hr X' R' hX' hg'
        obtain ⟨X'', R'', hX'', hg'', hN'', hc'', hV''⟩ := hch r hr
        rw [hX'] at hX''; obtain rfl := Option.some.inj hX''
        rw [hg'] at hg''; obtain rfl := Option.some.inj hg''
        obtain ⟨hAc, -⟩ := D.adm_child hmv hR hA hm hr
        have hTV := ((D.mvAt_eq_some).1 hm).2
        have hmax := le_maxDT hr
        simp only [TubeData.TV] at hTV
        have hcV := hc''.trans hV
        have hcVZ : ((netOf R').verts.card : ℤ) + 1 = V := by exact_mod_cast hcV
        have := ih (netOf R').verts.card (by omega) r.1 j (T - r.2.1) ((s + r.2.2) % D.d) X' Y R' hAc
          (D.c_le_child hR hm hr) hX' hY hg' hN'' rfl (by linarith) (Or.inl (by omega))
        simp only [resVal, this, Option.map_some]
        congr 1; ring
      have hall : ∀ o ∈ m.res.map (D.resVal m j T s), ∃ x, o = some x := by
        intro o ho
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ho
        obtain ⟨X', R', hX', hg', -⟩ := hch r hr
        exact ⟨_, hres r hr X' R' hX' hg'⟩
      obtain ⟨M, hM⟩ := maxOpt_exists (by simpa using D.res_ne_nil hmv ((D.mvAt_eq_some).1 hm).1) hall
      obtain ⟨hle, hmem⟩ := maxOpt_some hM
      rw [D.Rstep_all hc hA hcT, D.Rstep_mv hfa hm, hM]
      congr 1
      symm
      apply hsf
      · intro r hr X' R' hX' hg'
        obtain ⟨x, hx, hxM⟩ := hle _ (List.mem_map_of_mem hr)
        rw [hres r hr X' R' hX' hg'] at hx
        cases hx; exact hxM
      · obtain ⟨r, hr, hrM⟩ := List.mem_map.1 hmem
        obtain ⟨X', R', hX', hg', -⟩ := hch r hr
        rw [hres r hr X' R' hX' hg'] at hrM
        exact ⟨r, hr, X', R', hX', hg', (Option.some.inj hrM)⟩
    intro i j T s X Y R hA hcT hX hY hg hN hV hVof hglue
    rcases hfa : D.famAt i j T with _ | v
    · rcases hmi : D.mvAt i T with _ | m
      · rcases hmj : D.mvAt j T with _ | m'
        · -- direct
          have hT1 : T < D.T1 := by
            by_contra h
            have := (D.inv_all hc T (by omega) i j s hA).2.2.1
            simp [hfa, hmi, hmj] at this
          have hcv := D.allStates_spec hcov hA hcT hT1
          simp only [hfa, hmi, hmj, hX, hY] at hcv
          have hdv : (D.directVal i j T s).isSome = true := by
            rcases hglue with h | ⟨V', F, hg', -⟩
            · have : ¬ T < D.c + D.d := by omega
              simpa [this] using hcv
            · simpa [hg'] using hcv
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hdv
          obtain ⟨e, he, rfl, rfl, rfl, rfl, rfl⟩ := D.directVal_spec hw
          obtain ⟨V', F, hg'⟩ := glue_of_dOK (hdir e he) hX hY
          obtain ⟨R0, hR0, hFR⟩ := glue_raw X Y _ hg'
          have hRR : R0 = R := Option.some.inj (hR0.symm.trans hg)
          subst hRR
          have hnet : netOf F = netOf R0 := by simp only [netOf, hFR]
          rw [← hnet] at hN ⊢
          obtain ⟨-, hsf⟩ := direct_sound_of hcaps hdir e he X Y V' F hX hY hg' hN
          rw [D.Rstep_all hc hA hcT, D.Rstep_direct hfa hmi hmj, hw, hsf]
        · -- the half turn
          have hA' : D.Adm j i T s := ⟨hA.hj, hA.hi, hA.hT, hA.hs⟩
          have hTV := ((D.mvAt_eq_some).1 hmj).2
          have hd := D.d_pos hR
          simp only [TubeData.TV] at hTV
          obtain ⟨R', hg', hN', hcard', htv'⟩ := rawTS_half' hc0 hu (hF2 X (List.mem_of_getElem? hX))
            (hF2 Y (List.mem_of_getElem? hY)) (Nat.dvd_of_mod_eq_zero hA.hT) (by omega) hg hN
          have hVof' : (V : ℤ) = D.Vof j i T := by
            rw [hVof]; simp only [Vof, hX, hY]; rw [add_comm (capA6I Y) (capA6I X)]
          have := hmove j i T s Y X R' m' hA' hcT hY hX hg' hN' (hcard'.trans hV) hVof' hmj
          rw [D.Rstep_all hc hA hcT, D.Rstep_half hfa hmi hmj, this]
          simp only [shortfall, hcard', htv']
      · exact hmove i j T s X Y R m hA hcT hX hY hg hN hV hVof hmi
    · rw [D.Rstep_all hc hA hcT, D.Rstep_fam hfa, hT i j T s X Y R v hA hfa hX hY hg hN (by rw [hV]; exact hVof)]

/-- **The capped-tube theorem.** Given the certificate, the certified direct states and the terminal families:
every capped tube of the type at an admissible state, when it is a 6-net, has shortfall `Gcert`. -/
theorem families (hc : D.certOK = true) (hcaps : capsOK D.caps = true) {refs : List RefData}
    (hdir : ∀ e ∈ D.dir, DirectChecked D.caps refs e) (hT : D.TerminalProp) :
    ∀ V i j T s (X Y : Cap a b) F, D.Adm i j T s → D.c ≤ T → D.caps[i]? = some X → D.caps[j]? = some Y →
      glueTSN X Y T s = some (V, F) → IsNet (netOf F) → D.Gcert i j T s = some (shortfall (netOf F)) := by
  intro V i j T s X Y F hA hcT hX hY hg hN
  obtain ⟨hu, -, -⟩ := D.locOK_parts (D.locOK_of hc)
  have hc0 := D.c_pos (D.range_of (D.certOK_parts hc).2.1)
  obtain ⟨R, hR, hFR⟩ := glue_raw X Y _ hg
  have hnet : netOf F = netOf R := by simp only [netOf, hFR]
  have hXl := List.mem_of_getElem? hX
  have hYl := List.mem_of_getElem? hY
  obtain ⟨hverts, hVeq⟩ := glue_verts hc0 X Y _ (capsOK_mem hcaps hXl).1 (capsOK_mem hcaps hYl).1
    (capsOK_mem hcaps hXl).2 hg
  rw [hnet] at hN hverts ⊢
  refine D.families_raw hc hcaps hdir hT V i j T s X Y R hA hcT hX hY hR hN (by rw [hverts, Finset.card_range]) ?_
    (Or.inr ⟨V, F, hg, hFR⟩)
  rw [hVeq, level_wposN hu T (Nat.dvd_of_mod_eq_zero hA.hT) s]
  simp only [Vof, hX, hY, capA6I_eq]

end TubeData
end Tetvol
