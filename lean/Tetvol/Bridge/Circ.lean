import Tetvol.Bridge.Rows

/-!
# Deciding `balLen ≤ 6` (spec L6 §4, second half)

`circLe6B N P` enumerates the closed walks of 2 to 6 steps along directed edges and tests each for balance with the
winding `windingL` read off a table `P` of dual paths: for each face, the directed edges crossed on a path of faces from
a root face. `pathsOK` checks the table (each step crosses from the face of `(a, b)` to the face of `(b, a)`); the
table itself is made by `mkPaths` and needs no proof. `circLe6B_iff`: when the table checks, `circLe6B N P = true` iff
`N.balLen ≤ 6`. The winding exists for every row (Chambers' `R209.integer_winding`) and is unique up to a constant
(`R180.balanced_iff_given_winding`, `R180.levelSet_shift`), so the table's winding decides balance.
-/

namespace Tetvol.Bridge
open Chambers

variable {n : ℕ}

/-! ## Closed walks -/

/-- The out-neighbours of `u`. -/
def nbrs (N : Net n) (u : Fin n) : List (Fin n) :=
  (dirEdges N.faces).filterMap fun d => if d.1 = u then some d.2 else none

theorem mem_nbrs (N : Net n) {u w : Fin n} : w ∈ nbrs N u ↔ (u, w) ∈ dirEdges N.faces := by
  simp only [nbrs, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq]
  constructor
  · rintro ⟨⟨a, b⟩, h, rfl, rfl⟩; exact h
  · intro h; exact ⟨(u, w), h, rfl, rfl⟩

/-- `u :: t` is an `R`-chain: each entry is related to the next. -/
def ChainR (R : Fin n → Fin n → Prop) : Fin n → List (Fin n) → Prop
  | _, [] => True
  | u, w :: t => R u w ∧ ChainR R w t

/-- The walks `u :: t` with `t` of length `m`, each step a directed edge. -/
def chains (N : Net n) : ℕ → Fin n → List (List (Fin n))
  | 0, u => [[u]]
  | m + 1, u => (nbrs N u).flatMap fun w => (chains N m w).map (u :: ·)

theorem mem_chains (N : Net n) : ∀ (m : ℕ) (u : Fin n) (l : List (Fin n)),
    l ∈ chains N m u ↔ ∃ t, l = u :: t ∧ t.length = m ∧ ChainR (fun a b => (a, b) ∈ dirEdges N.faces) u t := by
  intro m
  induction m with
  | zero =>
    intro u l
    simp only [chains, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨[], rfl, rfl, trivial⟩
    · rintro ⟨t, rfl, rfl, -⟩; rfl
  | succ m ih =>
    intro u l
    simp only [chains, List.mem_flatMap, List.mem_map, mem_nbrs]
    constructor
    · rintro ⟨w, hw, l', hl', rfl⟩
      obtain ⟨t, rfl, ht, hc⟩ := (ih w l').mp hl'
      exact ⟨w :: t, rfl, by simp [ht], hw, hc⟩
    · rintro ⟨t, rfl, ht, hc⟩
      cases t with
      | nil => simp at ht
      | cons w t' =>
        obtain ⟨hw, hc'⟩ := hc
        exact ⟨w, hw, w :: t', (ih w _).mpr ⟨t', rfl, by simpa using ht, hc'⟩, rfl⟩

/-- All pairs of `zip (u :: t) (t ++ [z])` are in `R` iff `u :: t` is an `R`-chain ending in a vertex related to `z`. -/
theorem forall_zip_iff (R : Fin n → Fin n → Prop) :
    ∀ (t : List (Fin n)) (u z : Fin n),
      (∀ p ∈ (u :: t).zip (t ++ [z]), R p.1 p.2) ↔ ChainR R u t ∧ R ((u :: t).getLast (by simp)) z := by
  intro t
  induction t with
  | nil => intro u z; simp [ChainR]
  | cons w t ih =>
    intro u z
    rw [List.cons_append, List.zip_cons_cons, List.forall_mem_cons, ih w z, List.getLast_cons_cons]
    simp only [ChainR]
    tauto

theorem cpairs_cons (u : Fin n) (t : List (Fin n)) : cpairs (u :: t) = (u :: t).zip (t ++ [u]) := by
  simp [cpairs, List.rotate_cons_succ]

/-- The closed walks of `k` steps, `1 ≤ k`. -/
def closedWalks (N : Net n) (k : ℕ) : List (List (Fin n)) :=
  (List.finRange n).flatMap fun u =>
    (chains N (k - 1) u).filter fun l => decide ((l.getLast?.getD u, u) ∈ dirEdges N.faces)

theorem mem_closedWalks (N : Net n) {k : ℕ} (hk : 1 ≤ k) {l : List (Fin n)}
    (hl : l.length = k) (h : ∀ p ∈ cpairs l, p ∈ dirEdges N.faces) : l ∈ closedWalks N k := by
  obtain ⟨u, t, rfl⟩ : ∃ u t, l = u :: t := by
    cases l with
    | nil => simp at hl; omega
    | cons u t => exact ⟨u, t, rfl⟩
  rw [cpairs_cons] at h
  obtain ⟨hc, hz⟩ := (forall_zip_iff (fun a b => (a, b) ∈ dirEdges N.faces) t u u).mp h
  simp only [closedWalks, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filter, decide_eq_true_eq]
  refine ⟨u, (mem_chains N _ u _).mpr ⟨t, rfl, by simp at hl; omega, hc⟩, ?_⟩
  rw [List.getLast?_eq_some_getLast (by simp), Option.getD_some]
  exact hz

theorem cpairs_of_mem_closedWalks (N : Net n) {k : ℕ} {l : List (Fin n)} (h : l ∈ closedWalks N k) :
    l.length = k - 1 + 1 ∧ ∀ p ∈ cpairs l, p ∈ dirEdges N.faces := by
  simp only [closedWalks, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filter, decide_eq_true_eq] at h
  obtain ⟨u, hl, hz⟩ := h
  obtain ⟨t, rfl, ht, hc⟩ := (mem_chains N _ u _).mp hl
  refine ⟨by simp [ht], ?_⟩
  rw [cpairs_cons]
  rw [List.getLast?_eq_some_getLast (by simp), Option.getD_some] at hz
  exact (forall_zip_iff (fun a b => (a, b) ∈ dirEdges N.faces) t u u).mpr ⟨hc, hz⟩

/-! ## The winding from a table of dual paths -/

/-- A dual path from the face `cur` to the face `f`: each step crosses the edge `(a, b)` from the face of `(a, b)` to
the face of `(b, a)`. -/
def walkOK (N : Net n) : Tri n → List (Fin n × Fin n) → Tri n → Bool
  | cur, [], f => decide (cur = f)
  | cur, (a, b) :: ds, f => decide ((a, b) ∈ dirEdges N.faces) && decide (N.faceOf a b = cur) &&
      walkOK N (N.faceOf b a) ds f

/-- The table checks: every face has a dual path from `root`. -/
def pathsOK (N : Net n) (root : Tri n) (P : List (Tri n × List (Fin n × Fin n))) : Bool :=
  N.faces.all fun f => match P.lookup f with
    | some ds => walkOK N root ds f
    | none => false

/-- The winding of the list `l` read off the table: minus the chain summed along the path. -/
def windingL (P : List (Tri n × List (Fin n × Fin n))) (l : List (Fin n)) (f : Tri n) : ℤ :=
  match P.lookup f with
  | some ds => -(ds.map fun d => wcL l d).sum
  | none => 0

theorem winding_along (N : Net n) {c : ℕ} {r : Fin c → Fin n} {Q : Tri n → ℤ} (hQ : N.IsWinding r Q) :
    ∀ (ds : List (Fin n × Fin n)) (cur f : Tri n), walkOK N cur ds f = true →
      Q f = Q cur - (ds.map fun d => Net.walkChain r d).sum := by
  intro ds
  induction ds with
  | nil => intro cur f h; simp only [walkOK, decide_eq_true_eq] at h; subst h; simp
  | cons d ds ih =>
    intro cur f h
    obtain ⟨a, b⟩ := d
    simp only [walkOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hd, hcur⟩, hw⟩ := h
    have h1 := ih _ _ hw
    have h2 := R180.winding_differences hQ hd
    rw [hcur] at h2
    rw [h1, List.map_cons, List.sum_cons]
    linarith

theorem windingL_eq (N : Net n) {root : Tri n} {P : List (Tri n × List (Fin n × Fin n))}
    (hP : pathsOK N root P = true) (l : List (Fin n)) {Q : Tri n → ℤ} (hQ : N.IsWinding (rowOf l) Q) :
    ∀ f ∈ N.faces, Q f = windingL P l f + Q root := by
  intro f hf
  have h := List.all_eq_true.mp hP f hf
  unfold windingL
  split at h
  · rename_i ds hds
    have := winding_along N hQ ds root f h
    have hw : ∀ d, Net.walkChain (rowOf l) d = wcL l d := fun d => by rw [walkChain_eq, ofFn_rowOf]
    simp only [hw] at this
    linarith
  · simp at h

/-- The balance test of the list `l` with the table's winding: each value taken on a face has its level set (the
vertices off `l` all of whose faces take that value) of total deficit at most 6. -/
def balL (N : Net n) (P : List (Tri n × List (Fin n × Fin n))) (l : List (Fin n)) : Bool :=
  (N.faces.map (windingL P l)).all fun ℓ =>
    decide (∑ v ∈ lev N l (windingL P l) ℓ, N.deficit v ≤ 6)

theorem levelSet_rowOf (N : Net n) (l : List (Fin n)) (W : Tri n → ℤ) (ℓ : ℤ) :
    N.levelSet (rowOf l) W ℓ = lev N l W ℓ := by
  rw [levelSet_eq_lev, ofFn_rowOf]

theorem balanced_iff_balL (N : Net n) {root : Tri n} {P : List (Tri n × List (Fin n × Fin n))}
    (hP : pathsOK N root P = true) (l : List (Fin n)) (hr : N.IsRow (rowOf l)) :
    N.Balanced (rowOf l) ↔ balL N P l = true := by
  obtain ⟨Q, hQ⟩ := R209.integer_winding N (rowOf l) hr
  have hW := windingL_eq N hP l hQ
  rw [R180.balanced_iff_given_winding hQ]
  simp only [hr, true_and, balL, List.all_eq_true, List.mem_map, decide_eq_true_eq]
  constructor
  · rintro h ℓ ⟨f, hf, rfl⟩
    have := h (windingL P l f + Q root)
    rwa [R180.levelSet_shift (rowOf l) (Q root) _ hW, levelSet_rowOf] at this
  · intro h ℓ
    have hs := R180.levelSet_shift (N := N) (rowOf l) (Q root) (ℓ - Q root) hW
    rw [sub_add_cancel] at hs
    rw [hs, levelSet_rowOf]
    by_cases hℓ : ∃ f ∈ N.faces, windingL P l f = ℓ - Q root
    · obtain ⟨f, hf, hfe⟩ := hℓ
      have := h _ ⟨f, hf, rfl⟩
      rwa [hfe] at this
    · push Not at hℓ
      have he : lev N l (windingL P l) (ℓ - Q root) = ∅ := by
        ext v
        simp only [mem_lev, Finset.notMem_empty, iff_false, not_and]
        intro _ hv
        obtain ⟨f, hf, hvf⟩ := N.exists_face_of_vertex v
        exact hℓ f hf (hv f hf hvf)
      rw [he, Finset.sum_empty]
      norm_num

/-! ## The decision -/

/-- Some closed walk of 2 to 6 steps is balanced (with the table's winding). -/
def circLe6B (N : Net n) (P : List (Tri n × List (Fin n × Fin n))) : Bool :=
  (List.range' 2 5).any fun k => (closedWalks N k).any fun l => balL N P l

theorem isRow_of_darts (N : Net n) {l : List (Fin n)} (h : ∀ p ∈ cpairs l, p ∈ dirEdges N.faces) :
    N.IsRow (rowOf l) := by
  rw [isRow_iff, ofFn_rowOf]
  exact fun p hp => Or.inr (h p hp)

/-- **The decision of `balLen ≤ 6`**, given a checked table of dual paths. -/
theorem circLe6B_iff (N : Net n) {root : Tri n} {P : List (Tri n × List (Fin n × Fin n))}
    (hP : pathsOK N root P = true) : circLe6B N P = true ↔ N.balLen ≤ 6 := by
  constructor
  · intro h
    simp only [circLe6B, List.any_eq_true, List.mem_range'_1] at h
    obtain ⟨k, hk, l, hl, hb⟩ := h
    obtain ⟨hlen, hd⟩ := cpairs_of_mem_closedWalks N hl
    have hbal := (balanced_iff_balL N hP l (isRow_of_darts N hd)).mpr hb
    have h1 := R180.balLen_le_rowLen hbal
    rw [rowLen_eq, ofFn_rowOf] at h1
    have h2 := rowLenL_le_length l
    refine h1.trans ?_
    exact_mod_cast (show rowLenL l ≤ 6 by omega)
  · intro h
    have hex : ∃ (c : ℕ) (r : Fin c → Fin n), N.Balanced r ∧ Net.rowLen r ≤ 6 := by
      by_contra hcon
      push Not at hcon
      have h7 : (7 : ℕ∞) ≤ N.balLen := by
        unfold Net.balLen
        refine le_iInf₂ fun k ⟨c, r, hb, hk⟩ => ?_
        have := hcon c r hb
        exact_mod_cast (show 7 ≤ k by omega)
      have := h7.trans h
      norm_num at this
    obtain ⟨c, r, hb, h6⟩ := hex
    have h2 := R180.balanced_two_le_rowLen hb
    obtain ⟨w, hw, hd, hbw⟩ := exists_walk_of_balanced N hb
    simp only [circLe6B, List.any_eq_true, List.mem_range'_1]
    refine ⟨w.length, by omega, w, mem_closedWalks N (by omega) rfl hd, ?_⟩
    exact (balanced_iff_balL N hP w (isRow_of_darts N hd)).mp hbw

/-! ## The table of dual paths, and the decision as one function -/

/-- One round of growth: from each face reached, cross each of its edges into a face not yet reached. -/
def growPaths (N : Net n) (acc : List (Tri n × List (Fin n × Fin n))) : List (Tri n × List (Fin n × Fin n)) :=
  acc.foldl (fun acc' fd => (Tri.dirEdges fd.1).foldl (fun acc'' d =>
    let g := N.faceOf d.2 d.1
    if (acc''.lookup g).isSome then acc'' else acc'' ++ [(g, fd.2 ++ [d])]) acc') acc

/-- A table of dual paths from `root`, by as many rounds of growth as there are faces (no proof needed: the table
is checked by `pathsOK`). -/
def mkPaths (N : Net n) (root : Tri n) : List (Tri n × List (Fin n × Fin n)) :=
  (growPaths N)^[N.faces.length] [(root, [])]

/-- The decision of `balLen ≤ 6`: `some b` when the table of paths from the first face checks. -/
def circ6Dec (N : Net n) : Option Bool :=
  match N.faces with
  | [] => none
  | root :: _ => if pathsOK N root (mkPaths N root) then some (circLe6B N (mkPaths N root)) else none

theorem circ6Dec_spec (N : Net n) {b : Bool} (h : circ6Dec N = some b) : b = true ↔ N.balLen ≤ 6 := by
  unfold circ6Dec at h
  split at h
  · simp at h
  · rename_i root _ _
    split_ifs at h with hP
    simp only [Option.some.injEq] at h
    subst h
    exact circLe6B_iff N hP

end Tetvol.Bridge
