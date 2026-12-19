import Tetvol.Handoff.Reassemble
import Tetvol.Cover.Push
import Tetvol.CycNet
import Chambers.Tube.Low

/-! # Large 6-nets of circumference at most 6 are gluings of two listed caps (spec notes/lean-spec-L8-handoff.md §3, S2, S4)

`TwoCaps.glue`: `glue` of the two caps of a net succeeds and returns the net. `glue_place`: the position is one of the `d` of
`glueTSN`. `largeGluing_of_splice`: `LargeGluingFrom 35` from `Splice`, the check over marks and the generated lists through 33. -/

namespace Tetvol.Handoff
open Chambers Chambers.Tube TetvolCore TetvolCore.Cover TetvolCore.Marks Tetvol.Bridge Census

variable {n : ℕ} {N : Chambers.Net n} {a b T : ℕ} {ε : ℤ}

/-- a net whose positively oriented faces are the faces of `N` of sign `ε` -/
lemma exists_pos (h6 : N.SixNet) (hε : ε = 1 ∨ ε = -1) : ∃ M : Chambers.Net n, M.SixNet ∧
    (∀ x y z, IsFace N ε x y z ↔ IsFace M 1 x y z) ∧ (∀ v, (Chambers.linkOf M.faces v).length = (Chambers.linkOf N.faces v).length) ∧
    NetIso (toT N) (toT M) := by
  rcases hε with rfl | rfl
  · exact ⟨N, h6, fun _ _ _ => Iff.rfl, fun _ => rfl, ⟨id, Set.injOn_id _, Finset.image_id, by rw [show (Finset.image (id : Fin n → Fin n)) = id from funext fun s => Finset.image_id, Finset.image_id]⟩⟩
  · refine ⟨mirror N, mirror_sixNet N h6, fun x y z => ?_, (carry_mirror N).deg, netIso_rev N (mirror N) (mirror_faces N)⟩
    have := (carry_mirror N).isFace (ε := -1) x y z
    simpa using this

lemma mem_relab {M : Chambers.Net n} {l : Fin n → ℕ} (hl : Function.Injective l) (t : ℕ × ℕ × ℕ) :
    t ∈ relab M l ↔ ∃ x y z, IsFace M 1 x y z ∧ t = TetvolCore.rot (l x, l y, l z) := by
  simp only [relab, List.mem_map]
  constructor
  · rintro ⟨⟨x, y, z⟩, hf, rfl⟩
    exact ⟨x, y, z, ⟨_, hf, by simp [faceMatch]⟩, rfl⟩
  · rintro ⟨x, y, z, ⟨⟨p, q, r⟩, hf, hm⟩, rfl⟩
    obtain ⟨h1, h2, h3⟩ := M.distinct _ hf
    have hs : faceMatch (p, q, r) (p, q, r) = 1 := by simp [faceMatch]
    refine ⟨_, hf, ?_⟩
    rcases rot_of_match (.inl rfl) hm hs with h | h | h <;> obtain ⟨e1, h⟩ := Prod.mk.inj h <;> obtain ⟨e2, e3⟩ := Prod.mk.inj h <;>
      rw [e1, e2, e3]
    · exact (rot_cyc (hl.ne h1) (hl.ne h2) (hl.ne h3)).symm
    · exact rot_cyc (hl.ne h3) (hl.ne h1) (hl.ne h2)

/-- **A list with the relabelled faces is a 6-net isomorphic to the net.** -/
lemma net_of_relab {M : Chambers.Net n} (h6 : M.SixNet) {l : Fin n → ℕ} (hl : Function.Injective l) {F : List (ℕ × ℕ × ℕ)}
    (hF : ∀ t, t ∈ F ↔ t ∈ relab M l) : IsNet (netOf F) ∧ NetIso (toT M) (netOf F) := by
  let P : Tetvol.Net ℕ := ⟨(toT M).faces.image (Tetvol.map3 l)⟩
  have hP : IsNet P := (isNet_toT M h6).push hl rfl
  have hE : netOf F = rotNet P := by
    unfold netOf rotNet
    congr 1
    ext t
    simp only [List.mem_toFinset, hF, relab, List.mem_map, P, toT, Finset.mem_image, exists_exists_and_eq_and]
    rfl
  obtain ⟨h1, h2, -⟩ := hP.rotNet
  have hσ : (netOf F).σ = (toT M).σ.image (Finset.image l) := by
    rw [hE, h2]
    simp only [Net.σ, P, Finset.image_image]
    exact Finset.image_congr fun x _ => tri_map3 l x
  refine ⟨hE ▸ h1, l, hl.injOn, ?_, hσ.symm⟩
  rw [Net.verts, Net.verts, hσ, vertsOf_image hl]

section
variable {Z : NetTube N (per a b) T ε} {K₀ K₁ : Finset (Fin n)} {X Y : Cap a b} {κ κ' : ℕ → Fin n} {m m' : ℤ}
  {w₁ : ℤ × ℤ} {hw₁ : height (per a b) w₁ = T}

lemma card_cap {Z : NetTube N (per a b) T ε} {K : Finset (Fin n)} {X : Cap a b} {κ : ℕ → Fin n} {m : ℤ} (h : CapAt Z K X κ m) :
    K.card = X.deg.length := by
  classical
  have : K = (Finset.range X.deg.length).image κ := by
    ext v
    rw [h.image v]
    simp
  rw [this, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  exact h.inj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij

/-- the vertex count of `glue` -/
lemma TwoCaps.count (H : TwoCaps Z K₀ K₁ X Y κ κ' m m' w₁ hw₁) : ∃ t, T = Nat.gcd a b * t ∧ 1 ≤ t ∧
    nV X Y T = n ∧ X.deg.length + Y.deg.length + (t - 1) * Nat.gcd a b = n := by
  have hd : 0 < Nat.gcd a b := gcd_pos' H.pos
  have hg : Int.gcd (per a b).1 (per a b).2 = Nat.gcd a b := Int.gcd_natCast_natCast a b
  obtain ⟨t, ht⟩ := Z.gcd_dvd
  have hc := H.ends.card
  rw [hg] at ht hc
  rw [card_cap H.cap0, card_cap H.cap1] at hc
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · have := Z.T_pos; rw [ht, h] at this; simp at this
    · exact h
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have e : X.deg.length + Y.deg.length + (t' + 1 - 1) * Nat.gcd a b = n := by
    rw [Nat.add_sub_cancel]
    rw [ht] at hc
    have : Nat.gcd a b * (t' + 1) = t' * Nat.gcd a b + Nat.gcd a b := by ring
    omega
  refine ⟨t' + 1, ht, ht1, ?_, e⟩
  have e2 : ((T : ℤ) / (Nat.gcd a b : ℤ) - 1).toNat = t' := by
    rw [ht]; push_cast
    rw [Int.mul_ediv_cancel_left _ (by exact_mod_cast hd.ne')]; omega
  simp only [nV, e2]
  rw [Nat.add_sub_cancel] at e; exact e

lemma TwoCaps.lab_lt (H : TwoCaps Z K₀ K₁ X Y κ κ' m m' w₁ hw₁) (v : Fin n) : lab Z X Y κ κ' m v < n := by
  obtain ⟨t, ht, ht1, -, hn⟩ := H.count
  rcases H.lab_spec v with ⟨i, hi, -, l⟩ | ⟨i, hi, -, l⟩ | ⟨z, h0, h1, -, l⟩ <;> rw [l]
  · omega
  · omega
  · have e : level a b (reduceMod a b (z - m • unit a b)) = height (per a b) z := by
      rw [Handoff.level_reduceMod]; exact height_sub_unit a b m z
    exact (tid_lt H.pos (reduceMod_idem H.pos _) (by rw [e]; exact h0) ht (by rw [e]; exact h1)).trans_eq hn

lemma TwoCaps.want (H : TwoCaps Z K₀ K₁ X Y κ κ' m m' w₁ hw₁) (v : Fin n) :
    (X.deg ++ Y.deg ++ List.replicate (n - X.deg.length - Y.deg.length) 6)[lab Z X Y κ κ' m v]? =
      some (Chambers.linkOf N.faces v).length := by
  have hlt := H.lab_lt v
  rcases H.lab_spec v with ⟨i, hi, e, l⟩ | ⟨i, hi, e, l⟩ | ⟨z, h0, h1, e, l⟩
  · rw [l, e, H.cap0.deg i hi, List.append_assoc, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  · rw [l, e, H.cap1.deg i hi, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  · have hge : X.deg.length + Y.deg.length ≤ lab Z X Y κ κ' m v := by
      rw [l]
      refine tid_ge H.pos (reduceMod_idem H.pos _) ?_
      rw [Handoff.level_reduceMod]; exact h0.trans_eq (height_sub_unit a b m z).symm
    rw [List.getElem?_append_right (by simpa using hge), List.getElem?_replicate, if_pos (by simp only [List.length_append]; omega), e,
      Z.flat z h0 h1]

/-- **`glue` returns the net.** -/
theorem TwoCaps.glue (H : TwoCaps Z K₀ K₁ X Y κ κ' m m' w₁ hw₁) (h6 : N.SixNet) : ∃ F,
    TetvolCore.glue X Y (place a b m m' w₁) = some (n, F) ∧ IsNet (netOf F) ∧ NetIso (toT N) (netOf F) := by
  obtain ⟨M, hM6, hface, hdeg, hiso⟩ := exists_pos h6 Z.eps
  obtain ⟨t, ht, ht1, hn, hn'⟩ := H.count
  have hd : 0 < Nat.gcd a b := gcd_pos' H.pos
  have hlev : level a b (place a b m m' w₁) = T := level_place hw₁
  obtain ⟨F0, e0, m0⟩ := mapM_some fun r hr => (H.row0 r hr).imp fun _ h => h.1
  obtain ⟨F1, e1, m1⟩ := mapM_some fun r hr => (H.row1 r hr).imp fun _ h => h.1
  set F := dedupAdj ((F0 ++ F1 ++ latFaces X Y (place a b m m' w₁) T).mergeSort tleq) with hFdef
  have hF : ∀ t, t ∈ F ↔ t ∈ relab M (lab Z X Y κ κ' m) := by
    intro t
    rw [hFdef, mem_dedupAdj, (List.mergeSort_perm _ _).mem_iff, List.mem_append, List.mem_append, m0, m1, or_assoc, H.mem_raw t,
      mem_relab H.lab_inj]
    simp only [Raw, hface]
  have hlen : (X.deg ++ Y.deg ++ List.replicate (n - X.deg.length - Y.deg.length) 6).length = n := by
    simp only [List.length_append, List.length_replicate]; omega
  obtain ⟨k1, k2⟩ := netOK_of_net (N := M) H.lab_inj H.lab_lt hlen (fun v => by rw [H.want v, hdeg v]) (sorted_nodup _) hF
  obtain ⟨k3, k4⟩ := net_of_relab hM6 H.lab_inj hF
  refine ⟨F, ?_, k3, hiso.trans k4⟩
  have hT1 : ¬ ((T : ℤ) < (Nat.gcd a b : ℤ) ∨ (T : ℤ) % (Nat.gcd a b : ℤ) ≠ 0) := by
    rw [ht]
    push_cast
    rintro (h | h)
    · have : (Nat.gcd a b : ℤ) * 1 ≤ (Nat.gcd a b : ℤ) * t := mul_le_mul_of_nonneg_left (by exact_mod_cast ht1) (by positivity)
      omega
    · exact h (Int.mul_emod_right _ _)
  simp only [TetvolCore.glue, hlev, hn]
  rw [if_neg hT1, e0, e1]
  simp only
  rw [← hFdef, if_neg (not_not.mpr k1), if_pos k2]

end

/-- **The place of the far cap is one of the `d` positions of `glueTSN`.** -/
lemma glue_place (ha : 0 < a) (hu : level a b (unitLevel a b) = (Nat.gcd a b : ℤ)) (hT : Nat.gcd a b ∣ T) (X Y : Cap a b) {w : ℤ × ℤ}
    (hw : level a b w = T) : ∃ s < Nat.gcd a b, TetvolCore.glue X Y w = glueTSN X Y T s := by
  have hd : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  haveI : NeZero (Nat.gcd a b) := ⟨hd.ne'⟩
  have h0 : level a b (wposN a b T 0) = T := by
    have := level_wpos hu T hT (0 : ZMod (Nat.gcd a b))
    rwa [wpos, ZMod.val_zero] at this
  obtain ⟨k, hk⟩ := exists_unit (b := b) ha (z := w - wposN a b T 0) (by
    have e : height (per a b) (w - wposN a b T 0) = level a b w - level a b (wposN a b T 0) := height_turn _ _ _
    rw [e, hw, h0, sub_self])
  have hd' : (0 : ℤ) < Nat.gcd a b := by exact_mod_cast hd
  have hs0 := Int.emod_nonneg k hd'.ne'
  have hs1 := Int.emod_lt_of_pos k hd'
  refine ⟨(k % (Nat.gcd a b : ℤ)).toNat, by omega, ?_⟩
  set s := (k % (Nat.gcd a b : ℤ)).toNat with hs
  have hsz : (s : ℤ) = k % (Nat.gcd a b : ℤ) := Int.toNat_of_nonneg hs0
  have e1 : ((a / Nat.gcd a b : ℕ) : ℤ) * Nat.gcd a b = a := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have e2 : ((b / Nat.gcd a b : ℕ) : ℤ) * Nat.gcd a b = b := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hkd := Int.emod_add_mul_ediv k (Nat.gcd a b : ℤ)
  have e : w = ((wposN a b T s).1 + (k / (Nat.gcd a b : ℤ)) * a, (wposN a b T s).2 + (k / (Nat.gcd a b : ℤ)) * b) := by
    have hw' : w = wposN a b T 0 + k • unit a b := by rw [← hk]; abel
    rw [hw']
    simp only [wposN, unit]
    rw [Nat.mul_div_assoc s (Nat.gcd_dvd_left a b), Nat.mul_div_assoc s (Nat.gcd_dvd_right a b)]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Nat.zero_mul, Nat.zero_div, Nat.cast_zero, Nat.cast_mul]
      rw [hsz]
      linear_combination (-((a / Nat.gcd a b : ℕ) : ℤ)) * hkd - (k / (Nat.gcd a b : ℤ)) * (-e1)
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Nat.zero_mul, Nat.zero_div, Nat.cast_zero, Nat.cast_mul]
      rw [hsz]
      linear_combination (-((b / Nat.gcd a b : ℕ) : ℤ)) * hkd - (k / (Nat.gcd a b : ℤ)) * (-e2)
  rw [glueTSN]
  conv_lhs => rw [e]
  exact glue_translate (by omega) X Y (wposN a b T s) _

lemma twelve_units : ∀ ab ∈ [(2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)],
    level ab.1 ab.2 (unitLevel ab.1 ab.2) = (Nat.gcd ab.1 ab.2 : ℤ) := unitLevel_ok

lemma twelve_map : twelve.map (fun D => (D.1, D.2.1)) = [(2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (4, 0), (4, 1), (3, 3), (4, 2), (5, 0),
    (5, 1), (6, 0)] := rfl

/-- every type of circumference 3 to 6 is one of the twelve -/
lemma exists_twelve {a b g : ℕ} (hba : b ≤ a) (hg : a + b = g) (h3 : 3 ≤ g) (h6 : g ≤ 6) : ∃ D ∈ twelve, D.1 = a ∧ D.2.1 = b := by
  have ha : a ≤ 6 := by omega
  have hb : b ≤ 3 := by omega
  have h : (a, b) ∈ twelve.map fun D => (D.1, D.2.1) := by
    rw [twelve_map]
    subst hg
    interval_cases a <;> interval_cases b <;> first | (exfalso; omega) | decide
  obtain ⟨D, hD, h⟩ := List.mem_map.mp h
  exact ⟨D, hD, (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩

/-- the two caps of a net, put together -/
lemma cappedGluing_of_caps {D : TubeData a b} (hD : (⟨a, b, D⟩ : Σ a b, TubeData a b) ∈ twelve)
    (hty : (a, b) ∈ [(2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)]) (h6 : N.SixNet)
    {Z : NetTube N (per a b) T ε} {K₀ K₁ : Finset (Fin n)} (hE : Z.Ends K₀ K₁) (hT : a + b ≤ T) {w₁ : ℤ × ℤ}
    {hw₁ : height (per a b) w₁ = T} {i j : ℕ} {X Y : Cap a b} {κ κ' : ℕ → Fin n} {m m' : ℤ} (hX : D.caps[i]? = some X)
    (hY : D.caps[j]? = some Y) (hC : CapAt Z K₀ X κ m) (hC' : CapAt (Z.turn w₁ hw₁) K₁ Y κ' m') : CappedGluing (toT N) := by
  have ha : 0 < a := (markBound_le _ hty).2.1
  have H : TwoCaps Z K₀ K₁ X Y κ κ' m m' w₁ hw₁ := ⟨Nat.add_pos_left ha b, hT, hE, hC, hC'⟩
  obtain ⟨F, hF, hnetF, hiso⟩ := H.glue h6
  obtain ⟨t, ht, -⟩ := H.count
  have hdvd : Nat.gcd a b ∣ T := ⟨t, ht⟩
  have hu := twelve_units (a, b) hty
  have hw : level a b (place a b m m' w₁) = T := level_place hw₁
  dsimp only at hu
  obtain ⟨s, hs, hglue⟩ := glue_place ha hu hdvd X Y hw
  have hA : D.Adm i j T s := ⟨(List.getElem?_eq_some_iff.mp hX).1, (List.getElem?_eq_some_iff.mp hY).1, Nat.mod_eq_zero_of_dvd hdvd, hs⟩
  exact ⟨⟨a, b, D⟩, hD, i, j, T, s, X, Y, n, F, hA, hT, hX, hY, hglue.symm.trans hF, hnetF, hiso⟩

/-- **A net with a long tube is a gluing of two listed caps.** -/
theorem cappedGluing_of_tube {seeds : ℕ → List (List (ℕ × ℕ × ℕ))} (hcov : ∀ n, 4 ≤ n → n ≤ 33 → Covers (gen seeds) n)
    (hnet : ∀ n, 4 ≤ n → n ≤ 33 → ∀ F ∈ gen seeds n, NC.netCheckE n F = true) (hmark : MarkCert seeds) (hsp : Splice)
    {D : Σ a b, TubeData a b} (hD : D ∈ twelve) (h6 : N.SixNet) (Z : NetTube N (per D.1 D.2.1) T ε) {K₀ K₁ : Finset (Fin n)}
    (hE : Z.Ends K₀ K₁) (hL₀ : Z.LowEnd K₀) (hL₁ : ∀ w hw, (Z.turn w hw).LowEnd K₁) (hT : D.1 + D.2.1 ≤ T) (hK₀ : 2 * K₀.card ≤ endBound D.1 D.2.1) (hK₁ : 2 * K₁.card ≤ endBound D.1 D.2.1) :
    CappedGluing (toT N) := by
  obtain ⟨w₁, hw₁⟩ := Z.exists_top
  obtain ⟨i, X, κ, m, hX, hC⟩ := listed hcov hnet hmark hsp hD h6 Z hE hL₀ hT hK₀
  obtain ⟨j, Y, κ', m', hY, hC'⟩ := listed hcov hnet hmark hsp hD h6 (Z.turn w₁ hw₁) (hE.turn w₁ hw₁) (hL₁ w₁ hw₁) hT hK₁
  have hty := twelve_types D hD
  clear hcov hnet hmark hsp
  obtain ⟨a, b, D⟩ := D
  exact cappedGluing_of_caps hD hty h6 hE hT hX hY hC hC'

/-- **From 35 vertices a 6-net of circumference at most 6 is a gluing of two listed caps**, given the splice. -/
theorem largeGluing_of_splice {seeds : ℕ → List (List (ℕ × ℕ × ℕ))} (hcov : ∀ n, 4 ≤ n → n ≤ 33 → Covers (gen seeds) n)
    (hnet : ∀ n, 4 ≤ n → n ≤ 33 → ∀ F ∈ gen seeds n, NC.netCheckE n F = true) (hmark : MarkCert seeds) (hsp : Splice) :
    LargeGluingFrom 35 := by
  intro n hn N h6 hc
  have h3 := N.three_le_balLen (by omega)
  obtain ⟨g, hg'⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by decide) hc)
  rw [← hg'] at hc h3
  have hc : g ≤ 6 := by exact_mod_cast hc
  have h3 : 3 ≤ g := by exact_mod_cast h3
  obtain ⟨a, b, T, ε, Z, K₀, K₁, hba, hg, hT, hE, hK₀, hK₁, hL₀, hL₁⟩ := exists_tube_ends N h6 hg'.symm h3 hc (by
    have : g ^ 2 ≤ 6 ^ 2 := Nat.pow_le_pow_left hc 2
    split_ifs <;> omega)
  obtain ⟨D, hD, rfl, rfl⟩ := exists_twelve hba hg h3 hc
  exact cappedGluing_of_tube hcov hnet hmark hsp hD h6 Z hE hL₀ hL₁ (hg.trans_le hT) hK₀ hK₁

end Tetvol.Handoff
