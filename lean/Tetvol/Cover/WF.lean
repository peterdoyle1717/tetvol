import Tetvol.Cover.Key

/-! # Well-formed face lists (spec notes/lean-spec-L7-coverage.md §3, draft 5)

`WF V F`: labels below `V`, three distinct labels per triple, no two triples with the same vertex set, and the
opposite of every dart of a face occurring in exactly one face. The exec `wfE` implies it. Under `WF`, the degree of a
vertex of `netOf F` is the list count `degL`. -/

namespace Tetvol
open Taut Census TetvolCore.Cover

/-- the well-formedness used by the coverage proof -/
structure WF (V : ℕ) (F : List Face) : Prop where
  lt : ∀ t ∈ F, t.1 < V ∧ t.2.1 < V ∧ t.2.2 < V
  dist : ∀ t ∈ F, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
  nodup : F.Nodup
  triInj : ∀ s ∈ F, ∀ t ∈ F, tri s = tri t → s = t
  dart : ∀ t ∈ F, ∀ a b, hasDart t a b = true → F.countP (hasDart · b a) = 1

lemma sort3_sorted (t : Face) : (sort3 t).1 ≤ (sort3 t).2.1 ∧ (sort3 t).2.1 ≤ (sort3 t).2.2 := by
  obtain ⟨a, b, c⟩ := t
  simp only [sort3]
  split_ifs <;> simp only [] <;> omega

/-- two triples of distinct labels with the same vertex set have the same sorted form -/
lemma sort3_eq_of_tri {s t : Face} (hs : s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2 ∧ s.2.1 ≠ s.2.2) (h : tri s = tri t) :
    sort3 s = sort3 t := by
  have e : tri (sort3 s) = tri (sort3 t) := by rw [tri_sort3, tri_sort3, h]
  have hs' := sort3_sorted s
  have ht' := sort3_sorted t
  have hd : (sort3 s).1 ≠ (sort3 s).2.1 ∧ (sort3 s).2.1 ≠ (sort3 s).2.2 := by
    have hc : (tri (sort3 s)).card = 3 := by
      rw [tri_sort3]; simp only [tri]
      rw [Finset.card_insert_of_notMem (by simp [hs.1, hs.2.1]), Finset.card_pair hs.2.2]
    constructor
    · intro h1
      have : (tri (sort3 s)).card ≤ 2 := by
        simp only [tri, h1, Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]; exact Finset.card_le_two
      omega
    · intro h1
      have : (tri (sort3 s)).card ≤ 2 := by
        simp only [tri, h1, Finset.pair_eq_singleton]; exact Finset.card_le_two
      omega
  generalize sort3 s = u at e hs' hd
  generalize sort3 t = v at e ht'
  obtain ⟨u1, u2, u3⟩ := u
  obtain ⟨v1, v2, v3⟩ := v
  simp only [tri] at e hs' ht' hd
  have m1 : u1 ∈ ({v1, v2, v3} : Finset ℕ) := e ▸ (by simp)
  have m2 : u2 ∈ ({v1, v2, v3} : Finset ℕ) := e ▸ (by simp)
  have m3 : u3 ∈ ({v1, v2, v3} : Finset ℕ) := e ▸ (by simp)
  have n1 : v1 ∈ ({u1, u2, u3} : Finset ℕ) := e.symm ▸ (by simp)
  have n2 : v2 ∈ ({u1, u2, u3} : Finset ℕ) := e.symm ▸ (by simp)
  have n3 : v3 ∈ ({u1, u2, u3} : Finset ℕ) := e.symm ▸ (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2 m3 n1 n2 n3
  ext <;> simp only [] <;> omega

lemma hasDart_cases {t : Face} {a b : ℕ} (h : hasDart t a b = true) :
    (a, b) = (t.1, t.2.1) ∨ (a, b) = (t.2.1, t.2.2) ∨ (a, b) = (t.2.2, t.1) := by
  obtain ⟨t1, t2, t3⟩ := t
  simp only [hasDart, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  simp only [Prod.mk.injEq]
  rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ <;> simp

/-- **`wfE` implies `WF`.** -/
theorem wf_of_wfE {V : ℕ} {F : List Face} (h : wfE V F = true) : WF V F := by
  simp only [wfE, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, -⟩, h3⟩, h4⟩ := h
  have hd : ∀ t ∈ F, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
    intro t ht; have := h1 t ht; exact ⟨this.1.1.2, this.1.2, this.2⟩
  refine ⟨fun t ht => ?_, hd, h3.of_map _, ?_, ?_⟩
  · have := h1 t ht; exact ⟨this.1.1.1.1.1, this.1.1.1.1.2, this.1.1.1.2⟩
  · intro s hs t ht e
    exact List.inj_on_of_nodup_map h3 hs ht (sort3_eq_of_tri (hd s hs) e)
  · intro t ht a b hab
    have := h4 t ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
      beq_iff_eq] at this
    rcases hasDart_cases hab with e | e | e <;> simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl⟩ := e
    · exact this.1.2
    · exact this.2.1.2
    · exact this.2.2.2

/-- `hasV` is membership in the vertex set -/
lemma hasV_iff (t : Face) (v : ℕ) : hasV t v = true ↔ v ∈ tri t := by
  obtain ⟨a, b, c⟩ := t
  simp only [hasV, Bool.or_eq_true, beq_iff_eq, tri, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ((h | h) | h) <;> simp [h]
  · rintro (h | h | h) <;> simp [h]

lemma WF.injOn {V : ℕ} {F : List Face} (h : WF V F) : Set.InjOn tri (F.toFinset : Set Face) := by
  intro s hs t ht e
  exact h.triInj s (List.mem_toFinset.mp hs) t (List.mem_toFinset.mp ht) e

/-- **Under `WF`, the degree is the list count.** -/
theorem WF.degL_eq {V : ℕ} {F : List Face} (h : WF V F) (v : ℕ) : degL F v = (netOf F).deg v := by
  simp only [Net.deg, Net.σ, netOf]
  rw [Finset.filter_image, Finset.card_image_of_injOn (h.injOn.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
  rw [degL, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (h.nodup.filter _),
    List.toFinset_filter]
  congr 1
  ext t
  simp [hasV_iff]

end Tetvol
