import Tetvol.Cover.CircRec

/-! # Completeness of the exec circumference test (spec notes/lean-spec-L7-coverage.md §5)

`circExec_complete`: for a Chambers 6-net `M` whose faces, read through `Fin.val`, are `F`, if `M.balLen ≤ 6` then
`circExec n F = true`. So `circExec n F = false` gives `6 < M.balLen`. -/

namespace Tetvol.Bridge
open Chambers TetvolCore.Circ TetvolCore.Cover

variable {n : ℕ}

lemma out_get {F : List Face} {a : ℕ} (ha : a < n) : (mkTabs n F).out[a]?.getD [] = outL F a := by
  simp [mkTabs, ha]

lemma dfc_get {F : List Face} {a : ℕ} (ha : a < n) : (mkTabs n F).dfc[a]?.getD 0 = 6 - (degF F a : ℤ) := by
  simp [mkTabs, ha]

lemma sum_filterMap_getD (l : List ℕ) (h : ℕ → Option ℤ) :
    (l.filterMap h).sum = (l.map fun v => (h v).getD 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases e : h a <;> simp [e, ih]

lemma sum_range_list (V : ℕ) (g : ℕ → ℤ) : ((List.range V).map g).sum = ∑ i : Fin V, g i := by
  rw [Fin.sum_univ_eq_sum_range]
  induction V with
  | zero => rfl
  | succ V ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

section
variable (M : Net n) {F : List Face} (hF : M.faces.map triVal = F)
include hF

/-- **The level test passes on a balanced walk.** -/
theorem testW_of_balanced (h6 : M.SixNet) (hrec : recsOK (mkTabs n F) = true) (hvfs : vfsOK (mkTabs n F) = true)
    {w : List (Fin n)} (hd : ∀ p ∈ cpairs w, p ∈ dirEdges M.faces) (hb : M.Balanced (rowOf w)) :
    testW (mkTabs n F) (w.map Fin.val) = true := by
  have hr := isRow_of_darts M hd
  obtain ⟨Q, hQ⟩ := R209.integer_winding M (rowOf w) hr
  have hbal := ((R180.balanced_iff_given_winding hQ).mp hb).2
  have hlen : F.length = M.faces.length := by subst hF; simp
  -- the levels of the exec winding
  have hq : ∀ i (hi : i < M.faces.length), ∃ h0 : 0 < M.faces.length,
      (qOf (mkTabs n F) (w.map Fin.val))[i]?.getD 0 = Q M.faces[i] - Q M.faces[0] := by
    intro i hi
    have := qOf_spec M hF hQ hrec i hi
    rwa [ofFn_rowOf] at this
  -- a point of `pts` is a vertex of a level set
  set Qa := qOf (mkTabs n F) (w.map Fin.val)
  set g : ℕ → Option (ℤ × ℤ) := fun v =>
    if (w.map Fin.val).contains v then none else
      match (mkTabs n F).vfs[v]?.getD [] with
      | [] => none
      | f0 :: fs =>
        let q := Qa[f0]?.getD 0
        if fs.all (fun f => Qa[f]?.getD 0 == q) then some (q, (mkTabs n F).dfc[v]?.getD 0) else none
  have hpts : pts (mkTabs n F) (w.map Fin.val) Qa = (List.range n).filterMap g := rfl
  have hg : ∀ v (hv : v < n) q d, g v = some (q, d) → ∃ h0 : 0 < M.faces.length,
      d = M.deficit ⟨v, hv⟩ ∧ ⟨v, hv⟩ ∈ lev M w Q (q + Q M.faces[0]) := by
    intro v hv q d hgv
    simp only [g] at hgv
    split_ifs at hgv with hc
    split at hgv
    · exact absurd hgv (by simp)
    rename_i f0 fs hvl
    split_ifs at hgv with hall
    simp only [Option.some.injEq, Prod.mk.injEq] at hgv
    obtain ⟨rfl, rfl⟩ := hgv
    obtain ⟨f, hf, hvf⟩ := M.exists_face_of_vertex ⟨v, hv⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    obtain ⟨h0, -⟩ := hq i hi
    refine ⟨h0, ?_, ?_⟩
    · rw [dfc_get hv, Net.deficit, ← degF_val hF]
    rw [mem_lev]
    refine ⟨fun hm => hc (by simpa using List.mem_map_of_mem (f := Fin.val) hm), fun f' hf' hvf' => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf'
    -- face `j` is listed at `v`
    have hlist := List.all_eq_true.mp hvfs j (List.mem_range.mpr (by simp [mkTabs, hlen, hj]))
    rw [show (mkTabs n F).FA = F.toArray from rfl, FA_get M hF hj] at hlist
    have hmem : j ∈ f0 :: fs := by
      rw [← hvl]
      simp only [triVal, List.all_eq_true, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
        forall_eq, List.elem_eq_mem, decide_eq_true_eq] at hlist
      simp only [Tri.verts, Finset.mem_insert, Finset.mem_singleton] at hvf'
      rcases hvf' with e | e | e <;> rw [← e] at hlist <;> simp [mkTabs] at hlist ⊢ <;> tauto
    obtain ⟨h0j, hQj⟩ := hq j hj
    have hj' : Qa[j]?.getD 0 = Qa[f0]?.getD 0 := by
      rcases List.mem_cons.mp hmem with rfl | hm
      · rfl
      · exact beq_iff_eq.mp (List.all_eq_true.mp hall j hm)
    rw [hQj] at hj'
    linarith
  -- the level sums
  simp only [testW, levOK, List.all_eq_true, decide_eq_true_eq]
  rintro ⟨q, d⟩ -
  rw [hpts, List.filter_filterMap, List.map_filterMap, sum_filterMap_getD, sum_range_list]
  by_cases h0 : 0 < M.faces.length
  swap
  · have : ∀ i : Fin n, ((Option.filter (fun x => x.1 == q) (g ↑i)).map Prod.snd).getD 0 ≤ 0 := by
      intro i
      cases e : g i with
      | none => simp
      | some x =>
        obtain ⟨q', d'⟩ := x
        obtain ⟨h0', -⟩ := hg i i.2 q' d' e
        exact absurd h0' h0
    exact (Finset.sum_le_sum fun i _ => this i).trans (by simp)
  calc ∑ i : Fin n, ((Option.filter (fun x => x.1 == q) (g ↑i)).map Prod.snd).getD 0
      ≤ ∑ i : Fin n, if i ∈ lev M w Q (q + Q M.faces[0]) then M.deficit i else 0 := by
        refine Finset.sum_le_sum fun i _ => ?_
        cases e : g i with
        | none => simp only [Option.filter_none, Option.map_none, Option.getD_none]; split_ifs
                  · exact Net.deficit_nonneg M h6 i
                  · exact le_rfl
        | some x =>
          obtain ⟨q', d'⟩ := x
          obtain ⟨h0', hd', hl⟩ := hg i i.2 q' d' e
          by_cases hqq : q' = q
          · subst hqq
            simp only [Option.filter_some, beq_self_eq_true, if_true, Option.map_some, Option.getD_some]
            rw [if_pos hl, hd']
          · simp only [Option.filter_some, beq_iff_eq, hqq, if_false, Option.map_none, Option.getD_none]
            split_ifs
            · exact Net.deficit_nonneg M h6 i
            · exact le_rfl
    _ = ∑ i ∈ lev M w Q (q + Q M.faces[0]), M.deficit i := by rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ ≤ 6 := by
        have := hbal (q + Q M.faces[0])
        rwa [levelSet_rowOf] at this

end

section
variable (M : Net n) {F : List Face} (hF : M.faces.map triVal = F)
include hF

/-- **The search finds every closed walk** with all vertices `≥ s`, of at most `fuel` further steps -/
theorem go_complete (s : Fin n) : ∀ (t : List (Fin n)) (fuel : ℕ) (rev : List ℕ) (len : ℕ) (last : Fin n),
    t.length ≤ fuel → ChainR (fun a b => (a, b) ∈ dirEdges M.faces) last t →
    ((last :: t).getLast (by simp), s) ∈ dirEdges M.faces → (∀ x ∈ t, s ≤ x) → 2 ≤ len + t.length →
    testW (mkTabs n F) (rev.reverse ++ t.map Fin.val) = true →
    go (mkTabs n F) s.val fuel rev len last.val = true := by
  intro t
  induction t with
  | nil =>
    intro fuel rev len last _ _ hz _ h2 ht
    unfold go
    simp only [List.getLast_singleton] at hz
    simp only [List.map_nil, List.append_nil] at ht
    have hm := mem_outL hF hz
    rw [← out_get (F := F) last.2] at hm
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.elem_eq_mem]
    exact Or.inl ⟨⟨by simpa using h2, hm⟩, ht⟩
  | cons x t ih =>
    intro fuel rev len last hl hc hz hs h2 ht
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hl; omega⟩
    unfold go
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    right
    obtain ⟨hlx, hc'⟩ := hc
    have hm := mem_outL hF hlx
    rw [← out_get (F := F) last.2] at hm
    refine ⟨x.val, hm, hs x List.mem_cons_self, ?_⟩
    refine ih f (x.val :: rev) (len + 1) x (by simp at hl; omega) hc' ?_ (fun y hy => hs y (List.mem_cons_of_mem _ hy))
      (by simp at h2 ⊢; omega) ?_
    · rwa [List.getLast_cons (by simp)] at hz
    · simpa using ht

/-- **Completeness of `circExec`.** -/
theorem circExec_complete (h6 : M.SixNet) (hle : M.balLen ≤ 6) : circExec n F = true := by
  unfold circExec
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, List.any_eq_true, List.mem_range]
  by_cases hchk : recsOK (mkTabs n F) = true ∧ vfsOK (mkTabs n F) = true
  swap
  · left
    simp only [not_and_or, Bool.not_eq_true] at hchk
    exact hchk
  right
  obtain ⟨hrec, hvfs⟩ := hchk
  -- a balanced closed walk of 2 to 6 steps
  have hex : ∃ (c : ℕ) (r : Fin c → Fin n), M.Balanced r ∧ Net.rowLen r ≤ 6 := by
    by_contra hcon
    push Not at hcon
    have h7 : (7 : ℕ∞) ≤ M.balLen := by
      unfold Net.balLen
      refine le_iInf₂ fun k ⟨c, r, hb, hk⟩ => ?_
      have := hcon c r hb
      exact_mod_cast (show 7 ≤ k by omega)
    have := h7.trans hle
    norm_num at this
  obtain ⟨c, r, hb, h6r⟩ := hex
  have h2 := R180.balanced_two_le_rowLen hb
  obtain ⟨w, hw, hd, hbw⟩ := exists_walk_of_balanced M hb
  -- rotate it to begin at a least vertex
  have hne : w ≠ [] := by rintro rfl; simp at hw; omega
  obtain ⟨s, hsw, hsmin⟩ : ∃ s ∈ w, ∀ x ∈ w, s ≤ x := by
    obtain ⟨s, hs⟩ := w.exists_mem_of_ne_nil hne
    exact ⟨w.minimum_of_length_pos (List.length_pos_of_ne_nil hne),
      List.minimum_of_length_pos_mem _, fun x hx => List.minimum_of_length_pos_le_of_mem hx _⟩
  obtain ⟨k, hk⟩ : ∃ k, (w.rotate k).head? = some s := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hsw
    exact ⟨i, by rw [List.head?_rotate hi]; simp⟩
  obtain ⟨t, ht⟩ : ∃ t, w.rotate k = s :: t := by
    cases e : w.rotate k with
    | nil => rw [e] at hk; simp at hk
    | cons a t => rw [e] at hk; simp at hk; exact ⟨t, by rw [hk]⟩
  have hd' : ∀ p ∈ cpairs (s :: t), p ∈ dirEdges M.faces := by
    rw [← ht, cpairs_rotate]; exact fun p hp => hd p (List.mem_rotate.mp hp)
  have hb' : M.Balanced (rowOf (s :: t)) := by
    rw [balanced_rowOf_iff, ← ht, bal_rotate, ← balanced_rowOf_iff]; exact hbw
  have hlen : (s :: t).length = w.length := by rw [← ht, List.length_rotate]
  have hall : ∀ x ∈ t, s ≤ x := fun x hx =>
    hsmin x (List.mem_rotate.mp (ht ▸ List.mem_cons_of_mem _ hx))
  -- the chain of darts
  rw [cpairs_cons] at hd'
  obtain ⟨hc, hz⟩ := (forall_zip_iff (fun a b => (a, b) ∈ dirEdges M.faces) t s s).mp hd'
  refine ⟨s.val, s.2, go_complete M hF s t 5 [s.val] 1 s (by simp at hlen; omega) hc hz hall
    (by simp at hlen; omega) ?_⟩
  simpa using testW_of_balanced M hF h6 hrec hvfs (by rw [cpairs_cons]; exact hd') hb'

end

end Tetvol.Bridge
