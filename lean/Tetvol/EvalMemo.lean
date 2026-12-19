import Tetvol.EvalPot

/-!
# The certified evaluator with a cache (spec notes/lean-spec-L3-M5-leaves.md, amendment 2)

`tvM L k F c` is `tvC` (EvalPot.lean) with a cache `c` of values keyed by the face list sorted (`normL`), threaded
through both branches of F4; a value is stored only once computed. `Good c`: every stored `(K, v)` has
`Zvol (chainL K) = v`. `tvM_sound` keeps `Good` and gives the value; `tetvol_of_tvM` starts from the empty cache.
The comparator of `normL` matters only for cache hits: `normL F` is a permutation of `F` whatever it is.
-/

namespace Tetvol
open Taut

variable {n : ℕ}

lemma chainL_normL (F : List (Tri n)) : chainL (normL F) = chainL F := by
  simp only [chainL, normL]; exact ((List.mergeSort_perm F _).map _).sum_eq

/-- every stored value is the filling volume of its key -/
def Good (c : Cache n) : Prop := ∀ K v, c.get? K = some v → Zvol (chainL K) = v

lemma Good.insert {c : Cache n} (hc : Good c) {K : List (Tri n)} {v : ℕ} (h : Zvol (chainL K) = v) :
    Good (c.insert K v) := by
  intro K' v' h'
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at h'
  split_ifs at h' with hK
  · simp only [beq_iff_eq] at hK; subst hK; simp only [Option.some.injEq] at h'; rw [← h', h]
  · exact hc K' v' (by rw [Std.HashMap.get?_eq_getElem?]; exact h')

lemma Good.empty : Good (∅ : Cache n) := by
  intro K v h; rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_empty] at h; cases h

lemma Good.store {c : Cache n} (hc : Good c) {F : List (Tri n)} {r : Option ℕ}
    (h : ∀ m, r = some m → Zvol (chainL F) = m) : Good (store c (normL F) r) := by
  cases r with
  | none => exact hc
  | some v => exact hc.insert (by rw [chainL_normL]; exact h v rfl)

/-- **Soundness of the cached evaluator.** -/
theorem tvM_sound (L : List (Tri n) → List LeafCert) : ∀ (k : ℕ) (F : List (Tri n)) (c : Cache n),
    bdry (chainL F) = 0 → Good c →
    Good (tvM L k F c).2 ∧ ∀ m, (tvM L k F c).1 = some m → Zvol (chainL F) = m := by
  intro k
  induction k with
  | zero =>
    intro F c _ hc
    cases F with
    | nil => exact ⟨hc, fun m h => by simp [tvM] at h; subst h; simp [Zvol_zero']⟩
    | cons f F => exact ⟨hc, fun m h => by simp [tvM] at h⟩
  | succ k ih =>
    intro F c hX hc
    cases F with
    | nil => exact ⟨hc, fun m h => by simp [tvM] at h; subst h; simp [Zvol_zero']⟩
    | cons f F' =>
      simp only [tvM]
      split
      · rename_i v hv
        refine ⟨hc, fun m h => ?_⟩
        simp only [Option.some.injEq] at h; subst h
        rw [← chainL_normL]; exact hc _ _ hv
      · split
        · rename_i G hG
          obtain ⟨x, -, hx⟩ := List.exists_of_findSome?_eq_some hG
          obtain ⟨a, b, c', h1, h2, h3, h4, h5, h6, hS, hGc⟩ := step3_spec hx
          have hGcl : bdry (chainL G) = 0 := by
            rw [hGc, bdry_flat (by rw [cone_bdry_deg3, hS]), hX]
          obtain ⟨ih1, ih2⟩ := ih G c hGcl hc
          have hval : ∀ m, (tvM L k G c).1.map (1 + ·) = some m → Zvol (chainL (f :: F')) = m := by
            intro m h
            obtain ⟨m', hm', rfl⟩ := Option.map_eq_some_iff.mp h
            rw [Zvol_deg3 h1 h2 h3 h4 h5 h6 hX (pure_chainL _) hS, ← hGc, ih2 m' hm']
          exact ⟨ih1.store hval, hval⟩
        · split
          · rename_i G1 G2 hG
            obtain ⟨x, -, hx⟩ := List.exists_of_findSome?_eq_some hG
            obtain ⟨y, p, z, q, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hS, hG1, hG2⟩ := step4_spec hx
            have c1 : bdry (chainL G1) = 0 := by rw [hG1, bdry_flat (by rw [cone_bdry_deg4a, hS]), hX]
            have c2 : bdry (chainL G2) = 0 := by rw [hG2, bdry_flat (by rw [cone_bdry_deg4b, hS]), hX]
            obtain ⟨g1, v1⟩ := ih G1 c c1 hc
            obtain ⟨g2, v2⟩ := ih G2 (tvM L k G1 c).2 c2 g1
            have hval : ∀ m, (match (tvM L k G1 c).1, (tvM L k G2 (tvM L k G1 c).2).1 with
                | some a, some b => some (2 + min a b)
                | _, _ => none) = some m → Zvol (chainL (f :: F')) = m := by
              intro m h
              split at h
              · rename_i a b ha hb
                simp only [Option.some.injEq] at h; subst h
                rw [Zvol_deg4 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hX (pure_chainL _) hS, ← hG1, ← hG2,
                  v1 a ha, v2 b hb]
              · simp at h
            exact ⟨g2.store hval, hval⟩
          · have hval : ∀ m, (if (L (f :: F')).any (fun c => leafOK n c (f :: F') (coneBound (f :: F')))
                then some (coneBound (f :: F')) else none) = some m → Zvol (chainL (f :: F')) = m := by
              intro m h
              split_ifs at h with hL
              simp only [Option.some.injEq] at h; subst h
              obtain ⟨c0, -, hc0⟩ := List.any_eq_true.mp hL
              exact le_antisymm (Zvol_le_coneBound hX) (le_Zvol_of_leafOK hc0 hX f.1)
            exact ⟨hc.store hval, hval⟩

/-- tetvol of a net given as a duplicate-free face list, from the cached evaluator -/
theorem tetvol_of_tvM {F : List (Tri n)} (hd : F.Nodup) (hN : IsNet (⟨F.toFinset⟩ : Net (Fin n))) {k m : ℕ}
    {L : List (Tri n) → List LeafCert} (h : (tvM L k F ∅).1 = some m) :
    tetvol (⟨F.toFinset⟩ : Net (Fin n)) = m := by
  rw [tetvol, ← chainL_eq_chain_toFinset hd]
  exact (tvM_sound L k F ∅ (by rw [chainL_eq_chain_toFinset hd]; exact hN.closed) Good.empty).2 m h

end Tetvol
