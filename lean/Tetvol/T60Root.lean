import Tetvol.PlayList
import Tetvol.T60Targets
import Tetvol.RelabelCone

/-!
# The patch of a long gluing as a list of faces (spec notes/lean-spec-T60.md §9.3–§9.4)

For a gluing longer than `M + c`, with a list `IL` of inner vertices (`B`'s and lattice points at most `M` up) that
meets every face of the patch `SX ++ latUpTo (M + c)`, and patch faces with pairwise different vertex sets: the
chain of the numbered gluing is the list sum of the numbered patch plus the chain `cF` of the faces through no
vertex of `IL` (`chain_split`), which has no simplex at any numbered inner vertex (`nbhd_restL`). The play of a
certificate runs on the patch and leaves the rest alone. `relabelOn_cF` relabels such chains.
-/

namespace Tetvol
open Taut TetvolCore

variable {p q : ℕ}

/-- every vertex of `u` is a vertex of `v` -/
def sameSet (u v : STri) : Bool := STri.has v u.1 && STri.has v u.2.1 && STri.has v u.2.2

lemma sameSet_of_tri (hc : 0 < p + q) {n0 n1 : ℕ} {T : ℤ} {u v : STri} (hu : TriDom p q n0 n1 T u)
    (hv : TriDom p q n0 n1 T v) (h : tri (map3' (labS p q n0 n1) u) = tri (map3' (labS p q n0 n1) v)) :
    sameSet u v = true := by
  have m : ∀ s, InDom p q n0 n1 T s → labS p q n0 n1 s ∈ tri (map3' (labS p q n0 n1) u) → STri.has v s = true := by
    intro s hs hm
    rw [h] at hm
    exact (mem_tri_lab hc hv hs).1 hm
  simp only [sameSet, Bool.and_eq_true]
  refine ⟨⟨m _ hu.1 ?_, m _ hu.2.1 ?_⟩, m _ hu.2.2 ?_⟩ <;> simp [mem_tri_map3]

/-! ### Chains of face lists, each face once up to rotation -/

/-- the chain of a list of numbered faces, each face counted once up to rotation (`netOf` of the rotated list) -/
noncomputable def cF (A : List (ℕ × ℕ × ℕ)) : Chain ℕ :=
  ∑ f ∈ (A.map TetvolCore.rot).toFinset, (ori f.1 f.2.1 f.2.2 : Chain ℕ)

lemma netOf_chain_eq_cF (S : List STri) (lab : SV → ℕ) :
    (netOf (S.map fun u => TetvolCore.rot (map3' lab u))).chain = cF (S.map (map3' lab)) := by
  simp only [Net.chain, netOf, cF, List.map_map, Function.comp_def]

lemma cF_congr {A B : List (ℕ × ℕ × ℕ)} (h : ∀ u ∈ A, ∃ v ∈ B, TetvolCore.rot v = TetvolCore.rot u)
    (h' : ∀ v ∈ B, ∃ u ∈ A, TetvolCore.rot u = TetvolCore.rot v) : cF A = cF B := by
  classical
  unfold cF
  congr 1
  ext f
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact h u hu
  · rintro ⟨v, hv, rfl⟩; exact h' v hv

lemma cF_append {A B : List (ℕ × ℕ × ℕ)} (h : ∀ u ∈ A, ∀ v ∈ B, TetvolCore.rot u ≠ TetvolCore.rot v) :
    cF (A ++ B) = cF A + cF B := by
  classical
  unfold cF
  rw [List.map_append, List.toFinset_append, Finset.sum_union]
  rw [Finset.disjoint_left]
  intro f hfA hfB
  simp only [List.mem_toFinset, List.mem_map] at hfA hfB
  obtain ⟨u, hu, rfl⟩ := hfA
  obtain ⟨v, hv, e⟩ := hfB
  exact h u hu v hv e.symm

lemma cF_eq_sum {A : List (ℕ × ℕ × ℕ)} (h : A.Pairwise fun s t => tri s ≠ tri t) :
    cF A = (A.map fun l => (ori l.1 l.2.1 l.2.2 : Chain ℕ)).sum :=
  sum_list_toFinset_rot h

lemma nbhd_cF {x : ℕ} {A : List (ℕ × ℕ × ℕ)} (h : ∀ u ∈ A, x ∉ tri u) : nbhd x (cF A) = 0 := by
  rw [cF, nbhd_finset_sum]
  refine Finset.sum_eq_zero fun f hf => ?_
  simp only [List.mem_toFinset, List.mem_map] at hf
  obtain ⟨u, hu, rfl⟩ := hf
  have hn := h u hu
  rw [← tri_rot] at hn
  simp only [tri, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  exact nbhd_ori_of_ne hn.1 hn.2.1 hn.2.2

/-- faces whose images are rotations of each other, under a map injective on their vertices, are rotations of
each other -/
lemma cycR_of_map {g : ℕ → ℕ} {u v : ℕ × ℕ × ℕ} (hg : Set.InjOn g (↑(tri u ∪ tri v) : Set ℕ))
    (h : CycR (map3' g u) (map3' g v)) : CycR u v := by
  obtain ⟨a, b, c⟩ := u
  obtain ⟨a', b', c'⟩ := v
  have I : ∀ x y, x ∈ tri (a, b, c) ∪ tri (a', b', c') → y ∈ tri (a, b, c) ∪ tri (a', b', c') → g x = g y → x = y :=
    fun x y hx hy e => hg (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy) e
  simp only [CycR, rot1, rot2, map3', Prod.mk.injEq] at h ⊢
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left; exact ⟨I _ _ (by simp [tri]) (by simp [tri]) h1, I _ _ (by simp [tri]) (by simp [tri]) h2,
      I _ _ (by simp [tri]) (by simp [tri]) h3⟩
  · right; left; exact ⟨I _ _ (by simp [tri]) (by simp [tri]) h1, I _ _ (by simp [tri]) (by simp [tri]) h2,
      I _ _ (by simp [tri]) (by simp [tri]) h3⟩
  · right; right; exact ⟨I _ _ (by simp [tri]) (by simp [tri]) h1, I _ _ (by simp [tri]) (by simp [tri]) h2,
      I _ _ (by simp [tri]) (by simp [tri]) h3⟩

lemma relabelOn_cF_of_nd (g : ℕ → ℕ) {A : List (ℕ × ℕ × ℕ)} (hd : ∀ u ∈ A, u.1 ≠ u.2.1 ∧ u.2.1 ≠ u.2.2 ∧ u.1 ≠ u.2.2)
    (hg : Set.InjOn g {a | ∃ u ∈ A, a ∈ tri u}) :
    relabelOn g (cF A) = cF (A.map (map3' g)) := by
  classical
  have hgu : ∀ u ∈ A, ∀ v ∈ A, Set.InjOn g (↑(tri u ∪ tri v) : Set ℕ) := by
    intro u hu v hv
    refine hg.mono ?_
    intro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h | h
    · exact ⟨u, hu, h⟩
    · exact ⟨v, hv, h⟩
  have hdg : ∀ u ∈ A, (map3' g u).1 ≠ (map3' g u).2.1 ∧ (map3' g u).2.1 ≠ (map3' g u).2.2 ∧
      (map3' g u).1 ≠ (map3' g u).2.2 := by
    intro u hu
    obtain ⟨h1, h2, h3⟩ := hd u hu
    have I := hgu u hu u hu
    refine ⟨fun e => h1 (I ?_ ?_ e), fun e => h2 (I ?_ ?_ e), fun e => h3 (I ?_ ?_ e)⟩ <;> simp [tri]
  have key : ∀ u ∈ A, TetvolCore.rot (map3' g (TetvolCore.rot u)) = TetvolCore.rot (map3' g u) :=
    fun u hu => rot_of_cycR (hdg u hu) ((cycR_rot u).map g)
  unfold cF
  rw [map_sum]
  simp only [relabelOn_ori]
  have e1 : ∀ f ∈ (A.map TetvolCore.rot).toFinset, (ori (g f.1) (g f.2.1) (g f.2.2) : Chain ℕ) =
      ori (TetvolCore.rot (map3' g f)).1 (TetvolCore.rot (map3' g f)).2.1 (TetvolCore.rot (map3' g f)).2.2 :=
    fun f _ => (ori_rot (map3' g f)).symm
  rw [Finset.sum_congr rfl e1, ← Finset.sum_image (f := fun f : ℕ × ℕ × ℕ => (ori f.1 f.2.1 f.2.2 : Chain ℕ))
    (g := fun f => TetvolCore.rot (map3' g f))]
  · congr 1
    ext t
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨map3' g u, ⟨u, hu, rfl⟩, (key u hu).symm⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨TetvolCore.rot u, ⟨u, hu, rfl⟩, key u hu⟩
  · intro f hf f' hf' e
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hf hf'
    obtain ⟨u, hu, rfl⟩ := hf
    obtain ⟨v, hv, rfl⟩ := hf'
    simp only at e
    rw [key u hu, key v hv] at e
    have hc : CycR (map3' g u) (map3' g v) :=
      (cycR_rot _).trans (by rw [e]; exact (cycR_rot _).symm)
    exact (rot_of_cycR (hd u hu) (cycR_of_map (hgu u hu v hv) hc)).symm

/-- three different vertices -/
def nd3 (u : ℕ × ℕ × ℕ) : Bool := decide (u.1 ≠ u.2.1 ∧ u.2.1 ≠ u.2.2 ∧ u.1 ≠ u.2.2)

lemma ori_of_not_nd3 {u : ℕ × ℕ × ℕ} (h : nd3 u = false) : (ori u.1 u.2.1 u.2.2 : Chain ℕ) = 0 := by
  obtain ⟨a, b, c⟩ := u
  simp only [nd3, decide_eq_false_iff_not, ne_eq, not_and_or, not_not] at h
  rcases h with h | h | h
  · rw [h]; exact ori_self12 _ _
  · rw [h]; exact ori_self23 _ _
  · rw [h]; exact ori_self13 _ _

/-- degenerate faces do not count -/
lemma cF_filter (A : List (ℕ × ℕ × ℕ)) : cF A = cF (A.filter nd3) := by
  classical
  unfold cF
  symm
  refine Finset.sum_subset ?_ ?_
  · intro f hf
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hf ⊢
    obtain ⟨u, ⟨hu, -⟩, rfl⟩ := hf
    exact ⟨u, hu, rfl⟩
  · intro f hf hf'
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hf hf'
    obtain ⟨u, hu, rfl⟩ := hf
    have hn : nd3 u = false := by
      by_contra h
      exact hf' ⟨u, ⟨hu, by simpa using h⟩, rfl⟩
    rw [ori_rot]
    exact ori_of_not_nd3 hn

/-- **Relabelling a face list's chain** along a map injective on its vertices relabels the faces. -/
theorem relabelOn_cF (g : ℕ → ℕ) {A : List (ℕ × ℕ × ℕ)} (hg : Set.InjOn g {a | ∃ u ∈ A, a ∈ tri u}) :
    relabelOn g (cF A) = cF (A.map (map3' g)) := by
  have hfg : (A.filter nd3).map (map3' g) = (A.map (map3' g)).filter nd3 := by
    rw [List.filter_map]
    congr 1
    refine List.filter_congr fun u hu => ?_
    obtain ⟨a, b, c⟩ := u
    have I : ∀ x ∈ tri (a, b, c), ∀ y ∈ tri (a, b, c), g x = g y → x = y :=
      fun x hx y hy e => hg ⟨_, hu, hx⟩ ⟨_, hu, hy⟩ e
    have h1 : g a = g b ↔ a = b := ⟨I a (by simp [tri]) b (by simp [tri]), fun h => h ▸ rfl⟩
    have h2 : g b = g c ↔ b = c := ⟨I b (by simp [tri]) c (by simp [tri]), fun h => h ▸ rfl⟩
    have h3 : g a = g c ↔ a = c := ⟨I a (by simp [tri]) c (by simp [tri]), fun h => h ▸ rfl⟩
    simp only [nd3, Function.comp_apply, map3', ne_eq, h1, h2, h3]
  rw [cF_filter A, relabelOn_cF_of_nd g (fun u hu => by simpa [nd3] using (List.mem_filter.1 hu).2)
    (hg.mono fun a ⟨u, hu, h⟩ => ⟨u, (List.mem_filter.1 hu).1, h⟩), hfg, ← cF_filter]

/-- lists with the same faces up to rotation have the same chain -/
lemma cF_congr_cyc {A B : List (ℕ × ℕ × ℕ)} (h : ∀ u ∈ A, ∃ v ∈ B, CycR v u) (h' : ∀ v ∈ B, ∃ u ∈ A, CycR u v) :
    cF A = cF B := by
  rw [cF_filter A, cF_filter B]
  refine cF_congr ?_ ?_
  · intro u hu
    obtain ⟨hu, hnd⟩ := List.mem_filter.1 hu
    obtain ⟨v, hv, hvu⟩ := h u hu
    have hdu : u.1 ≠ u.2.1 ∧ u.2.1 ≠ u.2.2 ∧ u.1 ≠ u.2.2 := by simpa [nd3] using hnd
    have hdv := distinct_of_cycR hvu.symm hdu
    exact ⟨v, List.mem_filter.2 ⟨hv, by simpa [nd3] using hdv⟩, (rot_of_cycR hdv hvu).symm⟩
  · intro v hv
    obtain ⟨hv, hnd⟩ := List.mem_filter.1 hv
    obtain ⟨u, hu, huv⟩ := h' v hv
    have hdv : v.1 ≠ v.2.1 ∧ v.2.1 ≠ v.2.2 ∧ v.1 ≠ v.2.2 := by simpa [nd3] using hnd
    have hdu := distinct_of_cycR huv.symm hdv
    exact ⟨u, List.mem_filter.2 ⟨hu, by simpa [nd3] using hdu⟩, (rot_of_cycR hdu huv).symm⟩

/-! ### The split of a long gluing -/

/-- the faces of a symbolic gluing through none of the vertices `IL` -/
def restL (IL : List SV) (S : List STri) : List STri := S.filter fun u => !IL.any (STri.has u)

lemma nbhd_restL (hc : 0 < p + q) {n0 n1 : ℕ} {T : ℤ} {S : List STri} (hdom : ∀ u ∈ S, TriDom p q n0 n1 T u)
    {IL : List SV} {v : SV} (hv : v ∈ IL) (hvD : InDom p q n0 n1 T v) :
    nbhd (labS p q n0 n1 v) (cF ((restL IL S).map (map3' (labS p q n0 n1)))) = 0 := by
  refine nbhd_cF fun u hu h => ?_
  obtain ⟨u0, hu0, rfl⟩ := List.mem_map.1 hu
  rw [restL, List.mem_filter] at hu0
  have hhas := (mem_tri_lab hc (hdom u0 hu0.1) hvD).1 h
  have : IL.any (STri.has u0) = true := List.any_eq_true.2 ⟨v, hv, hhas⟩
  simp [this] at hu0

/-- **The numbered gluing is its patch plus the faces away from the inner vertices.** -/
theorem chain_split (hc : 0 < p + q) {X Y : Cap p q} (hFX : F2 X) (hFY : F2 Y) {w : ℤ × ℤ} {M : ℤ} (hM : 0 ≤ M)
    (hT : M + ((p : ℤ) + q) < level p q w) {S : List STri} (hS : symG X Y w = some S) {SX : List STri}
    (hSX : capS X = some SX) {IL : List SV}
    (hIL : ∀ v ∈ IL, LowM p q M v ∧ InDom p q X.deg.length Y.deg.length (level p q w) v)
    (hmeet : ∀ u ∈ SX ++ latUpTo p q (M + ((p : ℤ) + q)), ∃ v ∈ IL, STri.has u v = true)
    (hdist : (SX ++ latUpTo p q (M + ((p : ℤ) + q))).Pairwise fun u v => sameSet u v = false) :
    (netOf (S.map fun u => TetvolCore.rot (map3' (labS p q X.deg.length Y.deg.length) u))).chain =
      lsum (labS p q X.deg.length Y.deg.length) (SX ++ latUpTo p q (M + ((p : ℤ) + q))) +
        cF ((restL IL S).map (map3' (labS p q X.deg.length Y.deg.length))) := by
  set T := level p q w with hTdef
  set lab := labS p q X.deg.length Y.deg.length with hlab
  set P0 := SX ++ latUpTo p q (M + ((p : ℤ) + q)) with hP0
  have hdom : ∀ u ∈ S, TriDom p q X.deg.length Y.deg.length T u := symG_dom hc hFX hFY hS
  -- the patch lies in the gluing
  have hP0S : ∀ u ∈ P0, u ∈ S := by
    obtain ⟨SY, hSe, -⟩ := symG_parts hc hFX hFY (by omega) hS hSX
    intro u hu
    rw [hSe, List.mem_append, List.mem_append]
    rcases List.mem_append.1 hu with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr ((mem_latS_split hc hT u).2 (Or.inl h))
  have hRS : ∀ u ∈ restL IL S, u ∈ S := fun u hu => (List.mem_filter.1 hu).1
  rw [netOf_chain_eq_cF]
  have hsplit : cF (S.map (map3' lab)) = cF ((P0 ++ restL IL S).map (map3' lab)) := by
    refine cF_congr ?_ ?_
    · intro f hf
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hf
      refine ⟨map3' lab u, List.mem_map.2 ⟨u, ?_, rfl⟩, rfl⟩
      by_cases hm : IL.any (STri.has u) = true
      · obtain ⟨v, hv, hhas⟩ := List.any_eq_true.1 hm
        exact List.mem_append.2 (Or.inl (mem_patch_of_low hc hFX hFY hM hT hS hSX hu (hIL v hv).1 hhas))
      · exact List.mem_append.2 (Or.inr (List.mem_filter.2 ⟨hu, by simpa using hm⟩))
    · intro f hf
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hf
      refine ⟨map3' lab u, List.mem_map.2 ⟨u, ?_, rfl⟩, rfl⟩
      rcases List.mem_append.1 hu with h | h
      · exact hP0S u h
      · exact hRS u h
  rw [hsplit, List.map_append, cF_append, cF_eq_sum]
  · simp only [lsum, List.map_map, Function.comp_def, map3']
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hdist
    intro u v hu hv huv htri
    rw [sameSet_of_tri hc (hdom u (hP0S u hu)) (hdom v (hP0S v hv)) htri] at huv
    cases huv
  · intro f hf f' hf' e
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hf
    obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hf'
    have htri : tri (map3' lab u) = tri (map3' lab u') := by rw [← tri_rot, e, tri_rot]
    obtain ⟨v, hv, hhas⟩ := hmeet u hu
    have h1 := (mem_tri_lab hc (hdom u (hP0S u hu)) (hIL v hv).2).2 hhas
    rw [htri] at h1
    have h2 := (mem_tri_lab hc (hdom u' (hRS u' hu')) (hIL v hv).2).1 h1
    have : IL.any (STri.has u') = true := List.any_eq_true.2 ⟨v, hv, h2⟩
    simp [restL, this] at hu'

end Tetvol
