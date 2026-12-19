import Tetvol.Eval
import Tetvol.PotCheck
import Std.Data.HashMap

/-!
# The F3/F4 evaluator with certified leaves (spec L3, M4–M5)

`tvC k L F` runs the F3/F4 recursion of `tv` on a face list over `Fin n`; where neither rule applies (a leaf, in
practice of minimum degree 5) it returns the cone bound `coneBound F` if one of the certificates in `L` — an integer
potential `r` with scale `M` passing `potOK n M r` — has `(m − 1) M < |S|` for `m = coneBound F`, `S` the potential's
value on the face list. `tvC_sound`: then `Zvol (chainL F) = m`. The leaf step is weak duality
(`Tetvol/Potential.lean`): `|S| / M ≤ Zvol`, and `Zvol` is an integer above `m − 1`; the cone gives `Zvol ≤ m`.
-/

namespace Tetvol
open Taut

variable {n : ℕ}

/-! ## The leaf bound on face lists over `Fin n` -/

lemma ori_eq_tsign_fin {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ori a b c = tsign a.val b.val c.val • (Finsupp.single {a, b, c} 1 : Chain (Fin n)) := by
  have e1 : ({a, c, b} : Finset (Fin n)) = {a, b, c} := by ext; simp; tauto
  have e2 : ({c, a, b} : Finset (Fin n)) = {a, b, c} := by ext; simp; tauto
  have e3 : ({b, a, c} : Finset (Fin n)) = {a, b, c} := by ext; simp; tauto
  have e4 : ({b, c, a} : Finset (Fin n)) = {a, b, c} := by ext; simp; tauto
  have e5 : ({c, b, a} : Finset (Fin n)) = {a, b, c} := by ext; simp; tauto
  have hab' : a.val ≠ b.val := Fin.val_ne_of_ne hab
  have hbc' : b.val ≠ c.val := Fin.val_ne_of_ne hbc
  have hac' : a.val ≠ c.val := Fin.val_ne_of_ne hac
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
    rcases lt_or_gt_of_ne hac with h3 | h3 <;> rw [Fin.lt_def] at h1 h2 h3
  · rw [ori_of_lt (Fin.lt_def.mpr h1) (Fin.lt_def.mpr h2), tsign, if_pos (by omega), one_smul]
  · omega
  · rw [ori_swap23 a c b, ori_of_lt (Fin.lt_def.mpr h3) (Fin.lt_def.mpr h2), e1, tsign, if_neg (by omega)]; simp
  · rw [ori_cycle c a b, ori_of_lt (Fin.lt_def.mpr h3) (Fin.lt_def.mpr h1), e2, tsign, if_pos (by omega), one_smul]
  · rw [ori_swap12 b a c, ori_of_lt (Fin.lt_def.mpr h1) (Fin.lt_def.mpr h3), e3, tsign, if_neg (by omega)]; simp
  · rw [← ori_cycle a b c, ori_of_lt (Fin.lt_def.mpr h2) (Fin.lt_def.mpr h3), e4, tsign, if_pos (by omega),
      one_smul]
  · omega
  · have : ori a b c = -ori c b a := by rw [ori_swap12 b c a, ori_cycle a b c, neg_neg]
    rw [this, ori_of_lt (Fin.lt_def.mpr h2) (Fin.lt_def.mpr h1), e5, tsign, if_neg (by omega)]; simp

lemma ori_eq_zero_of_not_distinct {a b c : Fin n} (h : ¬ (a ≠ b ∧ b ≠ c ∧ a ≠ c)) : ori a b c = 0 := by
  push_neg at h
  by_cases hab : a = b
  · subst hab; exact ori_self12 a c
  · by_cases hbc : b = c
    · subst hbc; exact ori_self23 a b
    · obtain rfl := h hab hbc; exact ori_self13 _ _

lemma R3_eq_rSorted (r : ℕ → ℕ → ℕ → ℤ) {x y z : ℕ} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    R3 r {x, y, z} = rSorted r x y z := by
  have key : ∀ p q s, p < q → q < s → ({x, y, z} : Finset ℕ) = {p, q, s} → R3 r {x, y, z} = r p q s :=
    fun p q s hpq hqs he => by rw [he, R3_of_lt r hpq hqs]
  unfold rSorted
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hyz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hxz with h3 | h3 <;>
    first
    | omega
    | (rw [key x y z (by omega) (by omega) rfl]; congr <;> omega)
    | (rw [key x z y (by omega) (by omega) (by ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)];
       congr <;> omega)
    | (rw [key y x z (by omega) (by omega) (by ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)];
       congr <;> omega)
    | (rw [key y z x (by omega) (by omega) (by ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)];
       congr <;> omega)
    | (rw [key z x y (by omega) (by omega) (by ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)];
       congr <;> omega)
    | (rw [key z y x (by omega) (by omega) (by ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)];
       congr <;> omega)

/-- the potential on sets of `Fin n` read through the values -/
noncomputable def phiL (r : ℕ → ℕ → ℕ → ℤ) (M : ℕ) (s : Finset (Fin n)) : ℚ :=
  (R3 r (s.map Fin.valEmbedding) : ℚ) / M

lemma map_val3 (a b c : Fin n) :
    ({a, b, c} : Finset (Fin n)).map Fin.valEmbedding = {a.val, b.val, c.val} := by
  ext x; simp [Fin.valEmbedding]

lemma pair_chainL (r : ℕ → ℕ → ℕ → ℤ) (M : ℕ) (F : List (Tri n)) :
    pair (phiL r M) (chainL F) = (valueL r F : ℚ) / M := by
  induction F with
  | nil => simp [chainL, valueL]
  | cons f F ih =>
    rw [chainL_cons, map_add, ih]
    simp only [valueL, List.map_cons, List.sum_cons]
    push_cast
    rw [add_div]
    congr 1
    split_ifs with h
    · rw [ori_eq_tsign_fin h.1 h.2.1 h.2.2, map_zsmul, pair_single, zsmul_eq_mul, phiL, map_val3,
        R3_eq_rSorted r (Fin.val_ne_of_ne h.1) (Fin.val_ne_of_ne h.2.1) (Fin.val_ne_of_ne h.2.2)]
      push_cast; ring
    · rw [ori_eq_zero_of_not_distinct h]; simp

lemma potOKOn_spec {u : Array Bool} {M : ℕ} {r : ℕ → ℕ → ℕ → ℤ} (h : potOKOn n u M r = true) {a b c d : ℕ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < n) (ua : u.getD a false = true)
    (ub : u.getD b false = true) (uc : u.getD c false = true) (ud : u.getD d false = true) :
    |r b c d - r a c d + r a b d - r a b c| ≤ (M : ℤ) := by
  simp only [potOKOn, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  rcases h d hd with h | h; · simp [ud] at h
  rcases h c hcd with h | h; · simp [uc] at h
  rcases h b hbc with h | h; · simp [ub] at h
  rcases h a hab with h | h; · simp [ua] at h
  rw [Int.abs_eq_natAbs]; exact_mod_cast h

lemma usedArr_of_mem {F : List (Tri n)} {f : Tri n} (hf : f ∈ F) {v : Fin n}
    (hv : v = f.1 ∨ v = f.2.1 ∨ v = f.2.2) : (usedArr F).getD v.val false = true := by
  simp only [usedArr, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, v.isLt, if_true,
    Option.map_some, Option.getD_some]
  refine List.any_eq_true.mpr ⟨f, hf, ?_⟩
  rcases hv with rfl | rfl | rfl <;> simp

lemma suppP_used (F : List (Tri n)) : ∀ G : List (Tri n), (∀ g ∈ G, g ∈ F) →
    SuppP (fun s => ∀ v ∈ s, (usedArr F).getD v.val false = true) (chainL G)
  | [], _ => by simpa using SuppP.zero _
  | g :: G, h => by
    rw [chainL_cons]
    refine SuppP.add (suppP_ori _ _ _ ?_) (suppP_used F G fun x hx => h x (List.mem_cons_of_mem _ hx))
    intro v hv
    have hg := h g List.mem_cons_self
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    exact usedArr_of_mem hg hv

lemma used_of_mem_vert {F : List (Tri n)} {v : Fin n} (hv : v ∈ vert (chainL F)) :
    (usedArr F).getD v.val false = true := by
  obtain ⟨s, hs, hvs⟩ := mem_vert.mp hv
  exact suppP_used F F (fun _ h => h) s hs v hvs

/-- **The leaf bound.** A certificate passing `potOKOn n (usedArr F) M r` bounds the filling volume of a closed face list
below by `|S| / M`. -/
theorem abs_valueL_le_Zvol {M : ℕ} (hM : 0 < M) {r : ℕ → ℕ → ℕ → ℤ} {F : List (Tri n)}
    (hok : potOKOn n (usedArr F) M r = true) (hX : bdry (chainL F) = 0) (x : Fin n) :
    |(valueL r F : ℚ)| / M ≤ Zvol (chainL F) := by
  have hMq : (0 : ℚ) < M := by exact_mod_cast hM
  have hgood : ∀ (ψ : Finset (Fin n) → ℚ), (ψ = phiL r M ∨ ψ = fun s => -phiL r M s) →
      ∀ t ⊆ vert (chainL F), t.card = 4 → |cobdry ψ t| ≤ 1 := by
    intro ψ hψ t ht h4
    obtain ⟨a, b, c, d, hab, hbc, hcd, rfl⟩ : ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧ t = {a, b, c, d} := by
      have hl : (t.sort (· ≤ ·)).length = 4 := by rw [Finset.length_sort, h4]
      have hs : List.Pairwise (· < ·) (t.sort (· ≤ ·)) :=
        ((Finset.pairwise_sort t (· ≤ ·)).and (Finset.sort_nodup t (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2
      have he := Finset.sort_toFinset (· ≤ ·) (s := t)
      match h : t.sort (· ≤ ·), hl with
      | [a, b, c, d], _ =>
        rw [h] at hs he
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, List.Pairwise.nil, and_true] at hs
        exact ⟨a, b, c, d, hs.1.1, hs.2.1.1, hs.2.2.1, by rw [← he]; simp⟩
    have key : |cobdry (phiL r M) {a, b, c, d}| ≤ 1 := by
      rw [cobdry_of_lt _ hab hbc hcd]
      simp only [phiL, map_val3, R3_of_lt r (Fin.lt_def.mp hbc) (Fin.lt_def.mp hcd),
        R3_of_lt r (Fin.lt_def.mp (hab.trans hbc)) (Fin.lt_def.mp hcd),
        R3_of_lt r (Fin.lt_def.mp hab) (Fin.lt_def.mp (hbc.trans hcd)),
        R3_of_lt r (Fin.lt_def.mp hab) (Fin.lt_def.mp hbc)]
      rw [show ((r b c d : ℤ) : ℚ) / M - (r a c d : ℚ) / M + (r a b d : ℚ) / M - (r a b c : ℚ) / M
          = ((r b c d - r a c d + r a b d - r a b c : ℤ) : ℚ) / M by push_cast; ring, abs_div,
        abs_of_pos hMq, div_le_one hMq]
      have hu : ∀ v ∈ ({a, b, c, d} : Finset (Fin n)), (usedArr F).getD v.val false = true :=
        fun v hv => used_of_mem_vert (ht hv)
      exact_mod_cast potOKOn_spec hok (Fin.lt_def.mp hab) (Fin.lt_def.mp hbc) (Fin.lt_def.mp hcd) d.isLt
        (hu a (by simp)) (hu b (by simp)) (hu c (by simp)) (hu d (by simp))
    rcases hψ with rfl | rfl
    · exact key
    · simpa [cobdry, Finset.sum_neg_distrib, abs_neg] using key
  have h1 := pair_le_Zvol (phiL r M) x hX (pure_chainL F) (hgood _ (Or.inl rfl))
  have h2 := pair_le_Zvol (fun s => -phiL r M s) x hX (pure_chainL F) (hgood _ (Or.inr rfl))
  have hneg : pair (fun s => -phiL r M s) (chainL F) = -pair (phiL r M) (chainL F) := by
    rw [pair_apply, pair_apply, ← Finset.sum_neg_distrib]; simp
  rw [hneg] at h2
  rw [pair_chainL] at h1 h2
  rcases abs_cases (valueL r F : ℚ) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · exact h1
  · rw [neg_div]; exact h2

lemma le_Zvol_of_leafOK {c : LeafCert} {F : List (Tri n)} {m : ℕ} (h : leafOK n c F m = true)
    (hX : bdry (chainL F) = 0) (x : Fin n) : m ≤ Zvol (chainL F) := by
  simp only [leafOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hM, hok⟩, hlt⟩ := h
  rw [← Int.abs_eq_natAbs] at hlt
  have hb := abs_valueL_le_Zvol hM hok hX x
  have hMq : (0 : ℚ) < c.M := by exact_mod_cast hM
  have : ((m : ℚ) - 1) < |(valueL c.fn F : ℚ)| / c.M := by
    rw [lt_div_iff₀ hMq]; exact_mod_cast hlt
  have : ((m : ℚ) - 1) < Zvol (chainL F) := lt_of_lt_of_le this hb
  have : (m : ℤ) - 1 < Zvol (chainL F) := by exact_mod_cast this
  omega

/-- **Soundness of the evaluator with certified leaves.** -/
theorem tvC_sound (L : List (Tri n) → List LeafCert) : ∀ (k : ℕ) (F : List (Tri n)) (m : ℕ), bdry (chainL F) = 0 →
    tvC k L F = some m → Zvol (chainL F) = m := by
  intro k
  induction k with
  | zero =>
    intro F m _ h
    cases F with
    | nil => simp [tvC] at h; subst h; simp [Zvol_zero']
    | cons f F => simp [tvC] at h
  | succ k ih =>
    intro F m hX h
    cases F with
    | nil => simp [tvC] at h; subst h; simp [Zvol_zero']
    | cons f F' =>
      simp only [tvC] at h
      split at h
      · rename_i G hG
        obtain ⟨x, -, hx⟩ := List.exists_of_findSome?_eq_some hG
        obtain ⟨a, b, c, h1, h2, h3, h4, h5, h6, hS, hGc⟩ := step3_spec hx
        have hGcl : bdry (chainL G) = 0 := by
          rw [hGc, bdry_flat (by rw [cone_bdry_deg3, hS]), hX]
        obtain ⟨m', hm', rfl⟩ := Option.map_eq_some_iff.mp h
        rw [Zvol_deg3 h1 h2 h3 h4 h5 h6 hX (pure_chainL _) hS, ← hGc, ih G m' hGcl hm']
      · split at h
        · rename_i G1 G2 hG
          obtain ⟨x, -, hx⟩ := List.exists_of_findSome?_eq_some hG
          obtain ⟨y, p, z, q, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hS, hG1, hG2⟩ := step4_spec hx
          have c1 : bdry (chainL G1) = 0 := by rw [hG1, bdry_flat (by rw [cone_bdry_deg4a, hS]), hX]
          have c2 : bdry (chainL G2) = 0 := by rw [hG2, bdry_flat (by rw [cone_bdry_deg4b, hS]), hX]
          split at h
          · rename_i a b ha hb
            cases h
            rw [Zvol_deg4 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hX (pure_chainL _) hS, ← hG1, ← hG2,
              ih G1 a c1 ha, ih G2 b c2 hb]
          · cases h
        · split_ifs at h with hL
          cases h
          obtain ⟨c, -, hc⟩ := List.any_eq_true.mp hL
          exact le_antisymm (Zvol_le_coneBound hX) (le_Zvol_of_leafOK hc hX f.1)

/-- tetvol of a net given as a duplicate-free face list, from the evaluator with certified leaves -/
theorem tetvol_of_tvC {F : List (Tri n)} (hd : F.Nodup) (hN : IsNet (⟨F.toFinset⟩ : Net (Fin n))) {k m : ℕ}
    {L : List (Tri n) → List LeafCert} (h : tvC k L F = some m) : tetvol (⟨F.toFinset⟩ : Net (Fin n)) = m := by
  rw [tetvol, ← chainL_eq_chain_toFinset hd]
  exact tvC_sound L k F m (by rw [chainL_eq_chain_toFinset hd]; exact hN.closed) h

end Tetvol
