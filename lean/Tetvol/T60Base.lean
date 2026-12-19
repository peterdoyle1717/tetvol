import Tetvol.T60Step
import Tetvol.DirectBridge

/-!
# The base of Theorem T (spec notes/lean-spec-T60.md §9.7)

The states where neither cap's certificate applies (`T < 6(k + 2)` at both caps) are checked directly: the gluing
exists, its labels are below its vertex count `V`, its face list over `Fin V` has no repeats, and `tvM` returns a
value at least `2 Vof − 10`. `tvM_sound` makes that value the `Zvol` of the chain over `Fin V` when it is closed;
`base_lower` carries it to the chain of the raw gluing over ℕ.
-/

namespace Tetvol.T60
open Taut Tetvol TetvolCore

/-- the ring bound of a terminal cap's certificate -/
def kOf (i : ℕ) : ℕ := if i = 6 then 3 else if i = 35 then 1 else 2

/-- the direct check of one state -/
def baseOK (refs : List RefData) (i j T s : ℕ) : Bool :=
  match caps60[i]?, caps60[j]? with
  | some X, some Y =>
    match glueTSN X Y T s with
    | some (V, F) =>
      decide (0 < V) && allLt V F && decide (finL V F).Nodup &&
        match (tvM (cands refs) V (finL V F) ∅).1 with
        | some t => decide (2 * VofC i j T - 10 ≤ (t : ℤ))
        | none => false
    | none => false
  | _, _ => false

/-- the base states of one pair of terminal caps: `T ∈ {12, 18, 24}`, `s < 6`, where neither certificate applies -/
def basePair (refs : List RefData) (i j : ℕ) : Bool :=
  [12, 18, 24].all fun T => (List.range 6).all fun s =>
    !(decide (T < 6 * (kOf i + 2)) && decide (T < 6 * (kOf j + 2))) || baseOK refs i j T s

/-- the base: every pair of terminal caps -/
def baseAll (refs : List RefData) : Bool := terms.all fun i => terms.all fun j => basePair refs i j

lemma pure_netOf (R : List (ℕ × ℕ × ℕ)) : Pure 3 (netOf R).chain :=
  Finset.sum_induction _ (Pure 3) (fun _ _ hx hy => SuppP.add hx hy) (SuppP.zero _) fun _ _ => pure_ori' _ _ _

lemma vert_netOf {R : List (ℕ × ℕ × ℕ)} {a : ℕ} (ha : a ∈ vert (netOf R).chain) : ∃ u ∈ R, a ∈ tri u := by
  classical
  obtain ⟨s, hs, has⟩ := mem_vert.1 ha
  have h1 := Finsupp.support_finset_sum hs
  rw [Finset.mem_biUnion] at h1
  obtain ⟨f, hf, hsf⟩ := h1
  have h2 := support_ori _ _ _ hsf
  rw [Finset.mem_singleton] at h2
  subst h2
  exact ⟨f, List.mem_toFinset.1 hf, by simpa [tri] using has⟩

/-- `ℕ → Fin n`, the identity below `n` -/
def toFin (n : ℕ) (h : 0 < n) (a : ℕ) : Fin n := if ha : a < n then ⟨a, ha⟩ else ⟨0, h⟩

lemma finL_eq_map {n : ℕ} (h : 0 < n) {F : List (ℕ × ℕ × ℕ)} (hF : allLt n F = true) :
    finL n F = F.map (map3 (toFin n h)) := by
  induction F with
  | nil => rfl
  | cons t F ih =>
    simp only [allLt, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hF
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, hF⟩ := hF
    have ht : t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n := ⟨h1, h2, h3⟩
    have hc : finL n (t :: F) = (⟨t.1, h1⟩, ⟨t.2.1, h2⟩, ⟨t.2.2, h3⟩) :: finL n F := by simp [finL, ht]
    rw [hc, ih hF, List.map_cons]
    simp [map3, toFin, h1, h2, h3]

/-- **The base states.** -/
theorem base_lower {refs : List RefData} {i j T s : ℕ} (h : baseOK refs i j T s = true) : LowerAt i j T s := by
  intro X Y R hX hY hR hbd
  simp only [baseOK, hX, hY] at h
  rcases hg : glueTSN X Y T s with _ | ⟨V, F⟩
  · simp [hg] at h
  rw [hg] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hV, hlt⟩, hnd⟩, ht⟩ := h
  rcases htv : (tvM (cands refs) V (finL V F) ∅).1 with _ | t
  · simp [htv] at ht
  rw [htv] at ht
  simp only [decide_eq_true_eq] at ht
  -- the gluing's faces are the raw gluing's
  obtain ⟨R0, hR0, hFR⟩ := glue_raw X Y _ hg
  have hRR : R0 = R := Option.some.inj (hR0.symm.trans hR)
  subst hRR
  have hnet : netOf F = netOf R0 := by unfold netOf; rw [hFR]
  rw [← hnet] at hbd ⊢
  -- the net over `Fin V` is the relabelling by `toFin V`
  set g := toFin V hV with hgdef
  have hFn : finL V F = F.map (map3 g) := finL_eq_map hV hlt
  have hFnd : F.Nodup := by rw [hFn] at hnd; exact hnd.of_map _
  have hlt' : ∀ u ∈ F, ∀ a ∈ tri u, a < V := by
    intro u hu a ha
    have := List.all_eq_true.1 hlt u hu
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> omega
  have hinj : Set.InjOn g (vert (netOf F).chain : Set ℕ) := by
    intro a ha b hb hab
    obtain ⟨u, hu, hau⟩ := vert_netOf ha
    obtain ⟨v, hv, hbv⟩ := vert_netOf hb
    have h1 := hlt' u hu a hau
    have h2 := hlt' v hv b hbv
    simpa [hgdef, toFin, h1, h2] using hab
  have hchain : chainL (finL V F) = relabelOn g (netOf F).chain := by
    rw [hFn, Net.chain, netOf, List.sum_toFinset _ hFnd, chainL, map_list_sum, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun f _ => ?_
    simp [map3, relabelOn_ori]
  have hbd' : bdry (chainL (finL V F)) = 0 := by
    rw [hchain, bdry_relabelOn g (injOn_of_vert hinj), hbd, map_zero]
  have hZ := (tvM_sound (cands refs) V (finL V F) ∅ hbd' Good.empty).2 t htv
  rw [hchain, Zvol_relabelOn hbd (pure_netOf F) hinj] at hZ
  rw [hZ]; exact ht

end Tetvol.T60
