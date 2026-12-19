import Chambers.SixNet.Upper.Audit180
import Chambers.SixNet.Upper.Winding209

/-!
# Rows as lists (spec L6 §4, first half)

A row `r : Fin c → Fin n` is read as the list `List.ofFn r` and its cyclic pairs `cpairs`. Balance depends only
on the multiset of cyclic pairs and on the set of visited vertices (`balanced_iff_bal`). So rotating the list, and
dropping a pause (two equal consecutive entries), keep balance and the number of moves (`rowLenL`). Every balanced
row is therefore matched by a closed walk with no pause, of as many steps as the row has moves
(`exists_walk_of_balanced`).
-/

namespace Tetvol.Bridge
open Chambers

variable {n : ℕ}

/-- The cyclic pairs of a list: each entry with the next, the last with the first. -/
def cpairs (l : List (Fin n)) : List (Fin n × Fin n) := l.zip (l.rotate 1)

/-- The chain of a list read as a cyclic row. -/
def wcL (l : List (Fin n)) (e : Fin n × Fin n) : ℤ := ((cpairs l).map fun p => edgeVec p.1 p.2 e).sum

/-- The number of moves of a list read as a cyclic row. -/
def rowLenL (l : List (Fin n)) : ℕ := ((cpairs l).map fun p => if p.1 ≠ p.2 then 1 else 0).sum

/-- The row of a list. -/
def rowOf (l : List (Fin n)) : Fin l.length → Fin n := fun i => l[i]

/-- The level set of `ℓ` for the face values `Q`, off the vertices `S`. -/
def lev (N : Net n) (S : List (Fin n)) (Q : Tri n → ℤ) (ℓ : ℤ) : Finset (Fin n) :=
  @Finset.filter _ (fun v => v ∉ S ∧ ∀ f ∈ N.faces, v ∈ f.verts → Q f = ℓ) (fun _ => instDecidableAnd) Finset.univ

theorem mem_lev {N : Net n} {S : List (Fin n)} {Q : Tri n → ℤ} {ℓ : ℤ} {v : Fin n} :
    v ∈ lev N S Q ℓ ↔ v ∉ S ∧ ∀ f ∈ N.faces, v ∈ f.verts → Q f = ℓ := by
  simp [lev]

theorem levelSet_eq_lev (N : Net n) {c : ℕ} (r : Fin c → Fin n) (Q : Tri n → ℤ) (ℓ : ℤ) :
    N.levelSet r Q ℓ = lev N (List.ofFn r) Q ℓ := by
  ext v
  rw [mem_lev]
  simp only [Net.levelSet, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_ofFn, not_exists]

theorem length_cpairs (l : List (Fin n)) : (cpairs l).length = l.length := by
  simp [cpairs]

theorem cpairs_ofFn {c : ℕ} (r : Fin c → Fin n) :
    cpairs (List.ofFn r) = List.ofFn fun i => (r i, r (next i)) := by
  unfold cpairs
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getElem_rotate, next]

theorem ofFn_rowOf (l : List (Fin n)) : List.ofFn (rowOf l) = l := by
  unfold rowOf; exact List.ofFn_getElem

theorem walkChain_eq {c : ℕ} (r : Fin c → Fin n) (e : Fin n × Fin n) : Net.walkChain r e = wcL (List.ofFn r) e := by
  rw [wcL, cpairs_ofFn, List.map_ofFn, List.sum_ofFn]
  rfl

theorem rowLen_eq {c : ℕ} (r : Fin c → Fin n) : Net.rowLen r = rowLenL (List.ofFn r) := by
  rw [rowLenL, cpairs_ofFn, List.map_ofFn, List.sum_ofFn, Net.rowLen, Finset.card_filter]
  rfl

theorem isRow_iff (N : Net n) {c : ℕ} (r : Fin c → Fin n) :
    N.IsRow r ↔ ∀ p ∈ cpairs (List.ofFn r), N.Near p.1 p.2 := by
  rw [cpairs_ofFn, List.forall_mem_ofFn_iff]
  rfl

/-- Balance of a row from its cyclic pairs `P` and its visited vertices `S`. -/
def Bal (N : Net n) (P : List (Fin n × Fin n)) (S : List (Fin n)) : Prop :=
  (∀ p ∈ P, N.Near p.1 p.2) ∧ ∃ Q : Tri n → ℤ,
    (∀ e : Fin n × Fin n, ∑ f ∈ N.faces.toFinset, Q f * f.bdry e = (P.map fun p => edgeVec p.1 p.2 e).sum) ∧
    ∀ ℓ : ℤ, ∑ v ∈ lev N S Q ℓ, N.deficit v ≤ 6

theorem balanced_iff_bal (N : Net n) {c : ℕ} (r : Fin c → Fin n) :
    N.Balanced r ↔ Bal N (cpairs (List.ofFn r)) (List.ofFn r) := by
  unfold Net.Balanced Bal Net.IsWinding
  simp only [isRow_iff, levelSet_eq_lev, walkChain_eq, wcL]

theorem bal_perm (N : Net n) {P P' : List (Fin n × Fin n)} (h : P.Perm P') (S : List (Fin n)) :
    Bal N P S ↔ Bal N P' S := by
  unfold Bal
  simp only [h.mem_iff, (h.map _).sum_eq]

theorem bal_congr (N : Net n) (P : List (Fin n × Fin n)) {S S' : List (Fin n)} (h : ∀ v, v ∈ S ↔ v ∈ S') :
    Bal N P S ↔ Bal N P S' := by
  have : ∀ Q : Tri n → ℤ, ∀ ℓ : ℤ, lev N S Q ℓ = lev N S' Q ℓ := fun Q ℓ => by
    ext v; rw [mem_lev, mem_lev, h v]
  unfold Bal
  simp only [this]

theorem bal_pause (N : Net n) (a : Fin n) (P : List (Fin n × Fin n)) (S : List (Fin n)) :
    Bal N ((a, a) :: P) S ↔ Bal N P S := by
  unfold Bal
  simp only [List.forall_mem_cons, List.map_cons, List.sum_cons, R179.edgeVec_self, zero_add]
  exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨Or.inl rfl, h1⟩, h2⟩⟩

theorem balanced_rowOf_iff (N : Net n) (l : List (Fin n)) :
    N.Balanced (rowOf l) ↔ Bal N (cpairs l) l := by
  rw [balanced_iff_bal, ofFn_rowOf]

theorem cpairs_rotate (l : List (Fin n)) (k : ℕ) : cpairs (l.rotate k) = (cpairs l).rotate k := by
  apply List.ext_getElem
  · simp [cpairs]
  · intro i h1 h2
    have hr : (l.rotate k).rotate 1 = (l.rotate 1).rotate k := by
      rw [List.rotate_rotate, List.rotate_rotate, Nat.add_comm]
    simp only [cpairs, hr, List.getElem_zip, List.getElem_rotate, List.length_zip, List.length_rotate, min_self]

theorem cpairs_pause (a : Fin n) (t : List (Fin n)) : cpairs (a :: a :: t) = (a, a) :: cpairs (a :: t) := by
  simp [cpairs, List.rotate_cons_succ]

theorem rowLenL_pause (a : Fin n) (t : List (Fin n)) : rowLenL (a :: a :: t) = rowLenL (a :: t) := by
  simp [rowLenL, cpairs_pause]

theorem rowLenL_rotate (l : List (Fin n)) (k : ℕ) : rowLenL (l.rotate k) = rowLenL l := by
  rw [rowLenL, rowLenL, cpairs_rotate, ((List.rotate_perm _ _).map _).sum_eq]

theorem bal_rotate (N : Net n) (l : List (Fin n)) (k : ℕ) :
    Bal N (cpairs (l.rotate k)) (l.rotate k) ↔ Bal N (cpairs l) l := by
  rw [cpairs_rotate, bal_perm N (List.rotate_perm _ _)]
  exact bal_congr N _ fun v => List.mem_rotate

/-- A list with a pause among its cyclic pairs rotates to one beginning with two equal entries. -/
theorem exists_rotate_pause {l : List (Fin n)} (h2 : 2 ≤ l.length) {a : Fin n} (ha : (a, a) ∈ cpairs l) :
    ∃ k t, l.rotate k = a :: a :: t := by
  obtain ⟨i, hi, hia⟩ := List.getElem_of_mem ha
  have hil : i < l.length := by simpa [length_cpairs] using hi
  have h0 := hia
  simp only [cpairs, List.getElem_zip, List.getElem_rotate, Prod.mk.injEq] at h0
  obtain ⟨h0a, h1a⟩ := h0
  refine ⟨i, (l.rotate i).drop 2, ?_⟩
  have hlen : (l.rotate i).length = l.length := List.length_rotate _ _
  have e0 : (l.rotate i)[0]'(by omega) = a := by
    rw [List.getElem_rotate]; rw [← h0a]; congr 1; rw [Nat.zero_add, Nat.mod_eq_of_lt hil]
  have e1 : (l.rotate i)[1]'(by omega) = a := by
    rw [List.getElem_rotate]; rw [← h1a]; congr 1; rw [Nat.add_comm]
  have key : ∀ (m : List (Fin n)) (h : 2 ≤ m.length), m = m[0] :: m[1] :: m.drop 2 := by
    intro m h
    match m, h with
    | x :: y :: t, _ => rfl
  calc l.rotate i = (l.rotate i)[0] :: (l.rotate i)[1] :: (l.rotate i).drop 2 := key _ (by omega)
    _ = a :: a :: (l.rotate i).drop 2 := by rw [e0, e1]

/-- A cyclic pair that is not a pause is a directed edge, when the row is a row. -/
theorem dart_of_near {N : Net n} {p : Fin n × Fin n} (h : N.Near p.1 p.2) (hne : p.1 ≠ p.2) :
    p ∈ dirEdges N.faces := by
  rcases h with h | h
  · exact absurd h hne
  · exact h

theorem rowLenL_le_length (l : List (Fin n)) : rowLenL l ≤ l.length := by
  rw [rowLenL, ← length_cpairs]
  induction cpairs l with
  | nil => simp
  | cons p P ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; split_ifs <;> omega

theorem sum_moves_eq_length : ∀ (P : List (Fin n × Fin n)), (∀ p ∈ P, p.1 ≠ p.2) →
    (P.map fun p => if p.1 ≠ p.2 then 1 else 0).sum = P.length
  | [], _ => rfl
  | p :: P, h => by
    simp only [List.forall_mem_cons] at h
    simp only [List.map_cons, List.sum_cons, List.length_cons, if_pos h.1, sum_moves_eq_length P h.2]
    omega

theorem rowLenL_eq_length {l : List (Fin n)} (h : ∀ p ∈ cpairs l, p.1 ≠ p.2) : rowLenL l = l.length := by
  rw [rowLenL, ← length_cpairs]
  exact sum_moves_eq_length _ h

/-- **Pause removal.** A balanced row with `k` moves is matched by a balanced list with no pause, of length `k`. -/
theorem exists_walk_of_bal (N : Net n) :
    ∀ (m : ℕ) (l : List (Fin n)), l.length = m → 2 ≤ rowLenL l → Bal N (cpairs l) l →
      ∃ w : List (Fin n), w.length = rowLenL l ∧ (∀ p ∈ cpairs w, p ∈ dirEdges N.faces) ∧
        Bal N (cpairs w) w := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro l hl h2 hb
    by_cases hp : ∃ a, (a, a) ∈ cpairs l
    · obtain ⟨a, ha⟩ := hp
      have hlen : 2 ≤ l.length := (h2.trans (rowLenL_le_length l))
      obtain ⟨k, t, hk⟩ := exists_rotate_pause hlen ha
      have hb' := (bal_rotate N l k).mpr hb
      rw [hk, cpairs_pause, bal_pause] at hb'
      have hb'' : Bal N (cpairs (a :: t)) (a :: t) := by
        refine (bal_congr N _ fun v => ?_).mp hb'
        simp only [List.mem_cons]
        tauto
      have hr : rowLenL (a :: t) = rowLenL l := by
        rw [← rowLenL_pause, ← hk, rowLenL_rotate]
      have hm : (a :: t).length < m := by
        have := congrArg List.length hk
        simp only [List.length_rotate, List.length_cons] at this
        simp; omega
      obtain ⟨w, hw1, hw2, hw3⟩ := ih _ hm (a :: t) rfl (by rw [hr]; exact h2) hb''
      exact ⟨w, hw1.trans hr, hw2, hw3⟩
    · push Not at hp
      have hne : ∀ p ∈ cpairs l, p.1 ≠ p.2 := by
        rintro ⟨x, y⟩ hpl (heq : x = y)
        subst heq
        exact hp x hpl
      refine ⟨l, (rowLenL_eq_length hne).symm, fun p hpl => dart_of_near (hb.1 p hpl) (hne p hpl), hb⟩

/-- Every balanced row with `k` moves gives a closed walk of `k` steps, each a directed edge, which is balanced. -/
theorem exists_walk_of_balanced (N : Net n) {c : ℕ} {r : Fin c → Fin n} (hb : N.Balanced r) :
    ∃ w : List (Fin n), w.length = Net.rowLen r ∧ (∀ p ∈ cpairs w, p ∈ dirEdges N.faces) ∧
      N.Balanced (rowOf w) := by
  have h2 := R180.balanced_two_le_rowLen hb
  rw [balanced_iff_bal] at hb
  rw [rowLen_eq] at h2 ⊢
  obtain ⟨w, hw1, hw2, hw3⟩ := exists_walk_of_bal N _ _ rfl h2 hb
  exact ⟨w, hw1, hw2, (balanced_rowOf_iff N w).mpr hw3⟩

end Tetvol.Bridge
