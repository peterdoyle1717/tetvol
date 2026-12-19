import Tetvol.LocChild
import Tetvol.HalfTurn

/-!
# A move of a capped tube, on numbered raw gluings (spec notes/lean-spec-L3-M3-locality.md §4, §5, §10)

The placement of the child (`wrap_eq`: `wposN T s − δ = wposN (T − ΔT) s′ + k (a, b)`), the level of `δ`
(`level_delta`), the table facts read off `resOK` (`tabFacts_of_resOK`), and the move theorem: the parent's
tetrahedral volume is `1 +` the child's (F3) or `2 + min` over the two diagonals (F4).
-/

namespace Tetvol
open Taut TetvolCore

section place
variable {a b : ℕ}

/-- **The wrap identity.** -/
lemma wrap_eq (hc : 0 < a + b) {T ΔT s Δs : ℕ} (hT : Nat.gcd a b ∣ T) (hΔ : Nat.gcd a b ∣ ΔT) (hle : ΔT ≤ T) :
    ((wposN a b T s).1 - (delta a b ΔT Δs).1, (wposN a b T s).2 - (delta a b ΔT Δs).2) =
      ((wposN a b (T - ΔT) ((s + Δs) % Nat.gcd a b)).1 + (((s + Δs) / Nat.gcd a b : ℕ) : ℤ) * a,
       (wposN a b (T - ΔT) ((s + Δs) % Nat.gcd a b)).2 + (((s + Δs) / Nat.gcd a b : ℕ) : ℤ) * b) := by
  have hdpos : 0 < Nat.gcd a b := gcd_pos' hc
  obtain ⟨a', ha⟩ := Nat.gcd_dvd_left a b
  obtain ⟨b', hb⟩ := Nat.gcd_dvd_right a b
  obtain ⟨t, ht⟩ := hT
  obtain ⟨e, he⟩ := hΔ
  simp only [wposN, delta]
  set d := Nat.gcd a b with hd
  set u := unitLevel a b
  have hm := Nat.mod_add_div (s + Δs) d
  have e1 : ∀ x : ℕ, x * a / d = x * a' := fun x => by
    rw [ha, show x * (d * a') = d * (x * a') by ring, Nat.mul_div_cancel_left _ hdpos]
  have e2 : ∀ x : ℕ, x * b / d = x * b' := fun x => by
    rw [hb, show x * (d * b') = d * (x * b') by ring, Nat.mul_div_cancel_left _ hdpos]
  have hte : e ≤ t := by rw [ht, he] at hle; exact Nat.le_of_mul_le_mul_left hle hdpos
  have e3 : T / d = t := by rw [ht, Nat.mul_div_cancel_left _ hdpos]
  have e4 : ΔT / d = e := by rw [he, Nat.mul_div_cancel_left _ hdpos]
  have e5 : (T - ΔT) / d = t - e := by rw [ht, he, ← Nat.mul_sub, Nat.mul_div_cancel_left _ hdpos]
  rw [e1, e1, e1, e2, e2, e2, e3, e4, e5]
  have hmZ : (((s + Δs) % d : ℕ) : ℤ) + (d : ℤ) * (((s + Δs) / d : ℕ) : ℤ) = (s : ℤ) + Δs := by exact_mod_cast hm
  have haZ : (a : ℤ) = d * a' := by exact_mod_cast ha
  have hbZ : (b : ℤ) = d * b' := by exact_mod_cast hb
  generalize (s + Δs) % d = M at hmZ ⊢
  generalize (s + Δs) / d = K at hmZ ⊢
  ext
  · simp only
    push_cast [Nat.cast_sub hte]
    linear_combination (-(a' : ℤ)) * hmZ - (K : ℤ) * haZ
  · simp only
    push_cast [Nat.cast_sub hte]
    linear_combination (-(b' : ℤ)) * hmZ - (K : ℤ) * hbZ

/-- the shift of a result has level `ΔT` -/
lemma level_delta (hc : 0 < a + b) (hu : level a b (unitLevel a b) = (Nat.gcd a b : ℤ)) {ΔT Δs : ℕ}
    (hΔ : Nat.gcd a b ∣ ΔT) : level a b (delta a b ΔT Δs) = ΔT := by
  have hdpos : 0 < Nat.gcd a b := gcd_pos' hc
  obtain ⟨a', ha⟩ := Nat.gcd_dvd_left a b
  obtain ⟨b', hb⟩ := Nat.gcd_dvd_right a b
  obtain ⟨e, he⟩ := hΔ
  simp only [level, delta] at hu ⊢
  set d := Nat.gcd a b with hd
  set u := unitLevel a b
  have e1 : Δs * a / d = Δs * a' := by
    rw [ha, show Δs * (d * a') = d * (Δs * a') by ring, Nat.mul_div_cancel_left _ hdpos]
  have e2 : Δs * b / d = Δs * b' := by
    rw [hb, show Δs * (d * b') = d * (Δs * b') by ring, Nat.mul_div_cancel_left _ hdpos]
  have e4 : ΔT / d = e := by rw [he, Nat.mul_div_cancel_left _ hdpos]
  rw [e1, e2, e4, he]
  have haZ : (a : ℤ) = d * a' := by exact_mod_cast ha
  have hbZ : (b : ℤ) = d * b' := by exact_mod_cast hb
  push_cast
  linear_combination (e : ℤ) * hu + (-(Δs : ℤ) * a') * hbZ + ((Δs : ℤ) * b') * haZ

lemma rawG_eq_some {p q : ℕ} {X Y : Cap p q} {w : ℤ × ℤ} {R : List (ℕ × ℕ × ℕ)} (h : rawG X Y w = some R) :
    ∃ S, symG X Y w = some S ∧
      R = S.map fun u => TetvolCore.rot (map3' (labS p q X.deg.length Y.deg.length) u) := by
  simp only [rawG, Option.map_eq_some_iff] at h
  obtain ⟨S, hS, rfl⟩ := h
  exact ⟨S, hS, rfl⟩

end place

section tab
variable {p q : ℕ}

lemma mem_lowPts (hc : 0 < p + q) {ΔT : ℕ} {x y : ℤ} :
    SV.L x y ∈ lowPts p q ΔT ↔ Red p q (x, y) ∧ 0 < level p q (x, y) ∧ level p q (x, y) ≤ ΔT := by
  have hd := gcd_pos' hc
  simp only [lowPts, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨k, hk, z, hz, he⟩
    simp only [SV.L.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [mem_levelPoints hc] at hz
    obtain ⟨hr, hl⟩ := hz
    refine ⟨hr, by rw [hl]; positivity, ?_⟩
    rw [hl]
    have : (k + 1) * Nat.gcd p q ≤ ΔT := by
      have h1 : k + 1 ≤ ΔT / Nat.gcd p q := hk
      calc (k + 1) * Nat.gcd p q ≤ ΔT / Nat.gcd p q * Nat.gcd p q := Nat.mul_le_mul_right _ h1
        _ ≤ ΔT := Nat.div_mul_le_self _ _
    exact_mod_cast this
  · rintro ⟨hr, h0, hle⟩
    obtain ⟨m, hm⟩ := dvd_level (p := p) (q := q) (x, y)
    have hdZ : (0 : ℤ) < Nat.gcd p q := by exact_mod_cast hd
    have hm0 : 0 < m := by
      by_contra h; push_neg at h; nlinarith
    refine ⟨m.toNat - 1, ?_, (x, y), ?_, rfl⟩
    · have h1 : m.toNat * Nat.gcd p q ≤ ΔT := by
        have : ((m.toNat * Nat.gcd p q : ℕ) : ℤ) ≤ ΔT := by
          push_cast; rw [Int.toNat_of_nonneg hm0.le]; linarith
        exact_mod_cast this
      have h2 : m.toNat ≤ ΔT / Nat.gcd p q := (Nat.le_div_iff_mul_le hd).2 h1
      have : 0 < m.toNat := by omega
      omega
    · rw [mem_levelPoints hc]
      refine ⟨hr, ?_⟩
      have : m.toNat - 1 + 1 = m.toNat := by omega
      rw [this, hm]
      push_cast
      rw [Int.toNat_of_nonneg hm0.le]
      ring

end tab

/-- **What `resOK` gives**: the result cap, both caps' symbolic faces, the table facts, the area identity and the
patch identity -/
lemma TubeData.resOK_spec {a b : ℕ} (D : TubeData a b) (hc : 0 < a + b) {X : Cap a b} {B : Branch}
    {r : ℕ × ℕ × ℕ} {br : BRes} (h : D.resOK X B r br = true) :
    ∃ X' SX SX', D.caps[r.1]? = some X' ∧ capS X = some SX ∧ capS X' = some SX' ∧
      TabFacts a b X.deg.length X'.deg.length B.v (r.2.1 : ℤ) br.tab ∧
      capA6I X' + 6 = capA6I X + 6 * (r.2.1 : ℤ) ∧
      cycSetEq ((flatS (.B B.v) B.link br.diag (SX ++ latUpTo a b ((r.2.1 : ℤ) + ((a : ℤ) + b)))).map
          (map3' (psi a b br.tab (delta a b r.2.1 r.2.2)))) (SX' ++ latUpTo a b ((a : ℤ) + b)) = true := by
  unfold TubeData.resOK at h
  rcases hX' : D.caps[r.1]? with _ | X' <;> rw [hX'] at h
  · cases h
  rcases hS : capS X with _ | SX <;> rcases hS' : capS X' with _ | SX' <;> simp only [hS, hS', Bool.and_false, Bool.false_eq_true] at h
  refine ⟨X', SX, SX', rfl, by first | rfl | exact hS, by first | rfl | exact hS', ?_⟩
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hkk⟩, hks⟩, hknd⟩, hvnd⟩, hvlt⟩, -⟩, harea⟩, hpatch⟩ := h
  refine ⟨⟨hknd, hvnd, fun e he => hvlt e.2 (List.mem_map_of_mem he), ?_, ?_, ?_⟩, harea, ?_⟩
  · intro k hk
    rcases List.mem_append.1 (hks k hk) with h1 | h1
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 h1
      exact Or.inl ⟨i, rfl⟩
    · cases k with
      | L x y =>
        obtain ⟨-, -, hle⟩ := (mem_lowPts hc).1 h1
        exact Or.inr ⟨x, y, rfl, hle⟩
      | B i => simp [lowPts] at h1
      | U i => simp [lowPts] at h1
  · intro i hi hiv
    exact hkk _ (List.mem_append.2 (Or.inl (List.mem_map.2 ⟨i, by simp [hi, hiv], rfl⟩)))
  · intro x y hr h0 hle
    exact hkk _ (List.mem_append.2 (Or.inr ((mem_lowPts hc).2 ⟨hr, h0, hle⟩)))
  · simp only [TubeData.c] at hpatch
    push_cast at hpatch
    exact hpatch

section flat
variable {p q : ℕ}
variable (hc : 0 < p + q) {X Y : Cap p q} (hFX : F2 X) (hFY : F2 Y) {w : ℤ × ℤ}
  (hT : (p : ℤ) + q < level p q w) {S : List STri} (hS : symG X Y w = some S) {SX : List STri}
  (hSX : capS X = some SX) {v : ℕ} {link : List SV}
  (hstar : cycSetEq (SX.filter (·.has (.B v))) (starFaces (.B v) link) = true)
  (hnd : link.Nodup) (hnv : SV.B v ∉ link)
  (hN : IsNet (netOf (S.map fun u => TetvolCore.rot (map3' (labS p q X.deg.length Y.deg.length) u))))
include hc hFX hFY hT hS hSX hstar hnd hnv hN

/-- **F3**: the flattening is a 6-net on the other vertices, its faces are the faces not at `v` and the new face,
and the tetrahedral volume drops by one -/
theorem flat3_facts {a b c : SV} (hl : link = [a, b, c])
    (hfree : ∀ u ∈ S, ¬ (STri.has u a = true ∧ STri.has u b = true ∧ STri.has u c = true)) (diag : Bool) :
    let lab := labS p q X.deg.length Y.deg.length
    let N := netOf (S.map fun u => TetvolCore.rot (map3' lab u))
    let Nf := N.flat3 v (lab a) (lab b) (lab c)
    IsNet Nf ∧ Nf.verts = N.verts.erase v ∧
      Nf.faces = N.faces.filter (fun f => v ∉ tri f) ∪ ((newFaces link diag).map (map3' lab)).toFinset ∧
      tetvol N = 1 + tetvol Nf := by
  intro lab N Nf
  have h3 := star3_lab hc hFX hFY hT hS hSX hstar hnd hnv hl
  have habc := habc_lab hc hFX hFY hT hS hSX hstar hl hfree
  refine ⟨isNet_flat3 hN h3 habc, verts_flat3 hN h3, ?_, ?_⟩
  · simp only [Nf, Net.flat3, hl, newFaces, List.map, map3', List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq]
  · obtain ⟨⟨h1, h2, h3', h4, h5, h6⟩, hS3⟩ := h3
    rw [tetvol, tetvol, chain_flat3 hN ⟨⟨h1, h2, h3', h4, h5, h6⟩, hS3⟩ habc]
    exact Zvol_deg3 h1 h2 h3' h4 h5 h6 hN.closed (Net.pure_chain hN) hS3

/-- **F4**: both flattenings are 6-nets on the other vertices, with the faces not at `v` and the two new faces,
and the tetrahedral volume is `2 +` the lesser of theirs -/
theorem flat4_facts {y p' z q' : SV} (hl : link = [y, p', z, q'])
    (hfree : ∀ u ∈ S, STri.has u (.B v) = true ∨
      (¬ (STri.has u y = true ∧ STri.has u z = true) ∧ ¬ (STri.has u p' = true ∧ STri.has u q' = true))) :
    let lab := labS p q X.deg.length Y.deg.length
    let N := netOf (S.map fun u => TetvolCore.rot (map3' lab u))
    let N1 := N.flatAt v (lab y) (lab p') (lab z) (lab q')
    let N2 := N.flatAt v (lab p') (lab z) (lab q') (lab y)
    (IsNet N1 ∧ N1.verts = N.verts.erase v ∧
      N1.faces = N.faces.filter (fun f => v ∉ tri f) ∪ ((newFaces link true).map (map3' lab)).toFinset) ∧
    (IsNet N2 ∧ N2.verts = N.verts.erase v ∧
      N2.faces = N.faces.filter (fun f => v ∉ tri f) ∪ ((newFaces link false).map (map3' lab)).toFinset) ∧
    tetvol N = 2 + min (tetvol N1) (tetvol N2) := by
  intro lab N N1 N2
  obtain ⟨h4, h4'⟩ := star4_lab hc hFX hFY hT hS hSX hstar hnd hnv hl
  obtain ⟨n1, n2⟩ := nadj_lab hc hFX hFY hT hS hSX hstar hnd hnv hl hfree
  refine ⟨⟨isNet_flatAt hN h4 n1, verts_flatAt hN h4, ?_⟩, ⟨isNet_flatAt hN h4' n2, verts_flatAt hN h4', ?_⟩, ?_⟩
  · simp only [N1, Net.flatAt, hl, newFaces, if_true, List.map, map3', List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq]
  · simp only [N2, Net.flatAt, hl, newFaces, Bool.false_eq_true, if_false, List.map, map3', List.toFinset_cons,
      List.toFinset_nil, insert_empty_eq]
  · obtain ⟨⟨hxy, hxp, hxz, hxq, hyp, hyz, hyq, hpz, hpq, hzq⟩, hS4⟩ := h4
    rw [tetvol, tetvol, tetvol, Net.chain_flatAt' hN ⟨⟨hxy, hxp, hxz, hxq, hyp, hyz, hyq, hpz, hpq, hzq⟩, hS4⟩ n1,
      Net.chain_flatAt' hN h4' n2, add_assoc (N.chain - nbhd v N.chain), add_assoc (N.chain - nbhd v N.chain)]
    exact Zvol_deg4 hxy hxp hxz hxq hyp hyz hyq hpz hpq hzq hN.closed (Net.pure_chain hN) hS4

end flat

/-- **A result's child, on raw gluings**: given the parent's flattening `Nf` (a 6-net on the parent's other
vertices, with the flattened faces), the child's raw gluing at length `T − ΔT`, position `(s + Δs) mod d`, is a
6-net with as many vertices as `Nf` and the same tetrahedral volume. -/
theorem result_child {a b : ℕ} (hc : 0 < a + b) (hu : level a b (unitLevel a b) = (Nat.gcd a b : ℤ))
    {X X' Y : Cap a b} (hFX : F2 X) (hFX' : F2 X') (hFY : F2 Y)
    {SX SX' : List STri} (hSX : capS X = some SX) (hSX' : capS X' = some SX')
    {v : ℕ} {link : List SV} {diag : Bool} {tab : List (SV × ℕ)} {T s ΔT Δs : ℕ}
    (hdT : Nat.gcd a b ∣ T) (hdΔ : Nat.gcd a b ∣ ΔT) (hTV : a + b + Nat.gcd a b + ΔT ≤ T)
    (hTab : TabFacts a b X.deg.length X'.deg.length v (ΔT : ℤ) tab)
    (hpatch : cycSetEq ((flatS (.B v) link diag (SX ++ latUpTo a b ((ΔT : ℤ) + ((a : ℤ) + b)))).map
      (map3' (psi a b tab (delta a b ΔT Δs)))) (SX' ++ latUpTo a b ((a : ℤ) + b)) = true)
    {S : List STri} (hS : symG X Y (wposN a b T s) = some S)
    (hBv : InDom a b X.deg.length Y.deg.length T (.B v))
    (hnewD : ∀ nf ∈ newFaces link diag, TriDom a b X.deg.length Y.deg.length T nf)
    {Nf : Net ℕ}
    (hNfF : Nf.faces = (netOf (S.map fun u => TetvolCore.rot (map3' (labS a b X.deg.length Y.deg.length) u))).faces.filter
        (fun f => v ∉ tri f) ∪ ((newFaces link diag).map (map3' (labS a b X.deg.length Y.deg.length))).toFinset)
    (hNf : IsNet Nf)
    (hNfv : Nf.verts =
      (netOf (S.map fun u => TetvolCore.rot (map3' (labS a b X.deg.length Y.deg.length) u))).verts.erase v) :
    ∃ R', rawTS X' Y (T - ΔT) ((s + Δs) % Nat.gcd a b) = some R' ∧ IsNet (netOf R') ∧
      (netOf R').verts.card = Nf.verts.card ∧ tetvol (netOf R') = tetvol Nf := by
  have hw : level a b (wposN a b T s) = T := level_wposN hu T hdT s
  have hδ := level_delta (Δs := Δs) hc hu hdΔ
  have hd : 0 < Nat.gcd a b := gcd_pos' hc
  have hT' : (ΔT : ℤ) + ((a : ℤ) + b) < level a b (wposN a b T s) := by
    rw [hw]; have : ΔT + (a + b) < T := by omega
    exact_mod_cast this
  rw [← hw] at hBv hnewD
  obtain ⟨S', hS', hNet, hcard, htv⟩ := child_net hc hFX hFX' hFY hSX hSX' hδ (by positivity) hTab hpatch hT' hS
    hBv hnewD hNfF hNf hNfv
  rw [wrap_eq hc hdT hdΔ (by omega), symG_translate hc] at hS'
  exact ⟨_, by simp only [rawTS, rawG, hS', Option.map_some], hNet, hcard, htv⟩

end Tetvol
