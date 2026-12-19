import Tetvol.Handoff.Sound

/-! # The check over all marks of a net finds the cap of every tube (spec notes/lean-spec-L8-handoff.md §4)

`marksOK caps T n F`: every development of the cylinder of period `(a, b)` and length `T` on `F`, from any corner, in either
orientation, matches a cap of the list. `capAt_of_marks`: then the end of every tube with a vertex of degree other than 6 at
the origin matches a listed cap. -/

namespace Tetvol.Handoff
open Chambers Chambers.Tube TetvolCore TetvolCore.Marks

/-- every mark that develops matches a listed cap -/
def marksOK {a b : ℕ} (caps : List (Cap a b)) (T n : ℕ) (F : List (ℕ × ℕ × ℕ)) : Bool :=
  (marks caps T n F).all Option.isSome

variable {n : ℕ} {N : Chambers.Net n} {a b T : ℕ} {ε : ℤ}

lemma flist_cases (hε : ε = 1 ∨ ε = -1) {F : List (ℕ × ℕ × ℕ)} (hF : N.faces.map (fun t => (t.1.val, t.2.1.val, t.2.2.val)) = F) :
    flist N ε = F ∨ flist N ε = Marks.rev F := by
  rcases hε with rfl | rfl
  · left; simp [flist, hF]
  · right; simp [flist, hF]

theorem capAt_of_marks (hab : 0 < a + b) {caps : List (Cap a b)} {F : List (ℕ × ℕ × ℕ)}
    (hF : N.faces.map (fun t => (t.1.val, t.2.1.val, t.2.2.val)) = F) (hS : stepsOK a b T = true) (hT : topOK a b T = true)
    (hM : marksOK caps T n F = true) (Z : NetTube N (per a b) T ε)
    (h0 : (Chambers.linkOf N.faces (Z.φ (0, 0))).length ≠ 6) {K₀ K₁ : Finset (Fin n)} (hE : Z.Ends K₀ K₁) :
    ∃ (i : ℕ) (X : Cap a b) (κ : ℕ → Fin n) (m : ℤ), caps[i]? = some X ∧ CapAt Z K₀ X κ m := by
  have G := graph_of_tube hab Z h0
  obtain ⟨L, hdev, hagr, hcor⟩ := develop_of_graph hab hS hT G (fun u v w h => next_of_inF (flist_good Z.eps) h)
  have hL : TableOf Z L := ⟨hagr, hcor⟩
  -- the image of the base triangle is a corner of the face list
  have hbase : InF (flist N ε) (Z.φ (Marks.tri base).1).val (Z.φ (Marks.tri base).2.1).val (Z.φ (Marks.tri base).2.2).val := by
    refine G.face base ?_
    have hT' : (0 : ℤ) < T := by exact_mod_cast Z.T_pos
    have hc : (0 : ℤ) < (a : ℤ) + b := by exact_mod_cast hab
    simp only [Marks.active, base, Marks.tri, level, lo3, hi3, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨min_lt_iff.mpr (.inr (by simpa using hT')), lt_max_iff.mpr (.inl (lt_max_iff.mpr (.inl ?_)))⟩
    push_cast; linarith
  set t : ℕ × ℕ × ℕ := ((Z.φ (Marks.tri base).1).val, (Z.φ (Marks.tri base).2.1).val, (Z.φ (Marks.tri base).2.2).val) with ht
  have hmem : t ∈ (flist N ε).flatMap fun t => [(t.1, t.2.1, t.2.2), (t.2.1, t.2.2, t.1), (t.2.2, t.1, t.2.1)] := by
    rw [List.mem_flatMap]
    rcases hbase with h | h | h
    · exact ⟨_, h, by simp [ht]⟩
    · exact ⟨_, h, by simp [ht]⟩
    · exact ⟨_, h, by simp [ht]⟩
  -- the entry of the check at this mark
  have hin : ((List.range caps.length).findSome? fun i => match caps[i]? with
      | some X => ((List.range (Nat.gcd a b)).find? fun m => capMatch T (mkTab n (flist N ε)) (actives a b T) L X m).map fun m => (i, m)
      | none => none) ∈ marks1 caps T n (actives a b T) (steps a b T) (flist N ε) := by
    simp only [marks1, List.mem_filterMap]
    exact ⟨t, hmem, by rw [show develop a b T (mkTab n (flist N ε)) (steps a b T) t.1 t.2.1 t.2.2 = some L from hdev]; rfl⟩
  have hin' : ((List.range caps.length).findSome? fun i => match caps[i]? with
      | some X => ((List.range (Nat.gcd a b)).find? fun m => capMatch T (mkTab n (flist N ε)) (actives a b T) L X m).map fun m => (i, m)
      | none => none) ∈ marks caps T n F := by
    simp only [marks, List.mem_append]
    rcases flist_cases Z.eps hF with h | h
    · left; rwa [h] at hin ⊢
    · right; rwa [h] at hin ⊢
  have hsome := List.all_eq_true.mp hM _ hin'
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨i, -, hi⟩ := List.exists_of_findSome?_eq_some hp
  split at hi
  · rename_i X hX
    obtain ⟨m, hm, -⟩ := Option.map_eq_some_iff.mp hi
    have h1 := List.find?_some hm
    simp only [capMatch, Bool.and_eq_true] at h1
    obtain ⟨κ, hκ⟩ := capAt_of_check hab hL hE h1.2
    exact ⟨i, X, κ, m, hX, hκ⟩
  · exact absurd hi (by simp)

end Tetvol.Handoff
