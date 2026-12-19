import Tetvol.LocSym
import Tetvol.CycNet

/-!
# The half turn of a capped tube (spec notes/lean-spec-L3-M3-locality.md §4 "Half turn", §10.7)

The tube with bottom cap `X` and top cap `Y` placed at `w` is the tube with bottom cap `Y` and top cap `X` placed at
the same `w`, turned over: `hv p q w` sends `B i ↦ U i`, `U k ↦ B k`, and the reduced lattice point `z` to the
reduced `w − z`. On symbolic gluings (`symG_half`): the bottom cap's faces of one become the top cap's faces of the
other, and the lattice band goes to itself, the two elementary triangle shapes being exchanged up to a cyclic
rotation. On labelled gluings (`rawG_half`, `rawTS_half`): through `transfer`, the turned net is a 6-net with as many
vertices and the same tetrahedral volume.
-/

namespace Tetvol
open TetvolCore Taut

section
variable {p q : ℕ}

/-- the half turn on symbolic vertices: `B i ↔ U i`, `L z ↦ L r(w − z)` -/
def hv (p q : ℕ) (w : ℤ × ℤ) : SV → SV
  | .B i => .U i
  | .U k => .B k
  | .L x y => lv p q (w.1 - x, w.2 - y)

lemma reduceMod_sub_rm (hc : 0 < p + q) (a b : ℤ) (z : ℤ × ℤ) :
    reduceMod p q (a - (reduceMod p q z).1, b - (reduceMod p q z).2) = reduceMod p q (a - z.1, b - z.2) := by
  rw [← reduceMod_shift hc (a - z.1, b - z.2) ((z.1 + z.2) / ((p : ℤ) + q))]
  congr 1; simp only [reduceMod]; ext <;> simp <;> ring

lemma hv_lv (hc : 0 < p + q) (w u : ℤ × ℤ) : hv p q w (lv p q u) = lv p q (w.1 - u.1, w.2 - u.2) := by
  simp only [lv, hv, reduceMod_sub_rm hc]

/-- `atvS` under the half turn -/
lemma atvS_half (hc : 0 < p + q) (X Y : Cap p q) {w : ℤ × ℤ} {T : ℤ} (hw : level p q w = T) (hT : T ≠ 0)
    (z : ℤ × ℤ) : (atvS X Y w T z).map (hv p q w) = atvS Y X w T (w.1 - z.1, w.2 - z.2) := by
  have l1 : level p q (w.1 - z.1, w.2 - z.2) = T - level p q z := by rw [← hw]; simp only [level]; ring
  have e1 : reduceMod p q (w.1 - (reduceMod p q (w.1 - z.1, w.2 - z.2)).1,
      w.2 - (reduceMod p q (w.1 - z.1, w.2 - z.2)).2) = reduceMod p q z :=
    reduceMod_sub_reduceMod hc w.1 w.2 z.1 z.2
  have e2 := reduceMod_sub_rm hc (p := p) (q := q) w.1 w.2 z
  simp only [atvS, l1]
  by_cases h1 : 0 < level p q z ∧ level p q z < T
  · rw [if_pos h1, if_pos (show 0 < T - level p q z ∧ T - level p q z < T by omega)]
    simp only [Option.map_some, hv, lv, e2]
  · by_cases h0 : level p q z = 0
    · rw [if_neg h1, if_pos h0, if_neg (show ¬(0 < T - level p q z ∧ T - level p q z < T) by omega),
        if_neg (show ¬(T - level p q z = 0) by omega), if_pos (show T - level p q z = T by omega), e1,
        Option.map_map]
      rfl
    · by_cases h2 : level p q z = T
      · rw [if_neg h1, if_neg h0, if_pos h2, if_neg (show ¬(0 < T - level p q z ∧ T - level p q z < T) by omega),
          if_pos (show T - level p q z = 0 by omega), e2, Option.map_map]
        rfl
      · rw [if_neg h1, if_neg h0, if_neg h2, if_neg (show ¬(0 < T - level p q z ∧ T - level p q z < T) by omega),
          if_neg (show ¬(T - level p q z = 0) by omega), if_neg (show ¬(T - level p q z = T) by omega)]
        rfl

lemma v0S_half (hc : 0 < p + q) (X Y : Cap p q) {w : ℤ × ℤ} {T : ℤ} (hw : level p q w = T) (hT : T ≠ 0)
    (x : CV) : (v0S X Y w T x).map (hv p q w) = v1S Y X w T x := by
  cases x with
  | K i => rfl
  | L x y => exact atvS_half hc X Y hw hT (x, y)

lemma v1S_half (hc : 0 < p + q) (X Y : Cap p q) {w : ℤ × ℤ} {T : ℤ} (hw : level p q w = T) (hT : T ≠ 0)
    (x : CV) : (v1S X Y w T x).map (hv p q w) = v0S Y X w T x := by
  cases x with
  | K i => rfl
  | L x y =>
    have := atvS_half hc X Y hw hT (w.1 - x, w.2 - y)
    simp only [sub_sub_cancel] at this
    exact this

/-! ### The lattice band -/

/-- the level condition of `latS` -/
def latPred (T : ℤ) : ℤ → ℤ → ℤ → Bool :=
  fun l1 l2 l3 => decide (0 < l1 ∧ l1 < T) && decide (0 < l2 ∧ l2 < T) && decide (0 < l3 ∧ l3 < T)

lemma mem_latS (hc : 0 < p + q) {T : ℤ} (t : STri) :
    t ∈ latS p q T ↔ ∃ z sh, levP p q (latPred T) (triSh sh z) = true ∧ t = lvT p q (triSh sh z) :=
  mem_latF hc hP_latS t

/-- the half turn of an elementary triangle is, up to rotation, the other shape at `w − z − (1, 1)` -/
lemma lat_key (hc : 0 < p + q) {w : ℤ × ℤ} {T : ℤ} (hw : level p q w = T) (z : ℤ × ℤ) (sh : Bool)
    (h : levP p q (latPred T) (triSh sh z) = true) :
    levP p q (latPred T) (triSh (!sh) (w.1 - z.1 - 1, w.2 - z.2 - 1)) = true ∧
      CycR (lvT p q (triSh (!sh) (w.1 - z.1 - 1, w.2 - z.2 - 1))) (map3' (hv p q w) (lvT p q (triSh sh z))) := by
  have hw' : (q : ℤ) * w.1 - (p : ℤ) * w.2 = T := hw
  cases sh
  · simp only [levP, latPred, triSh, tri0, tri1, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq, level] at h ⊢
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
    any_goals linarith
    refine Or.inr (Or.inl ?_)
    simp only [lvT, map3', hv_lv hc, rot1, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> (congr 1; ext <;> simp only <;> ring)
  · simp only [levP, latPred, triSh, tri0, tri1, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq, level] at h ⊢
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
    any_goals linarith
    refine Or.inr (Or.inr ?_)
    simp only [lvT, map3', hv_lv hc, rot2, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> (congr 1; ext <;> simp only <;> ring)

/-- **The lattice band goes to itself under the half turn**, as cyclic triangles. -/
lemma lat_half (hc : 0 < p + q) {w : ℤ × ℤ} {T : ℤ} (hw : level p q w = T) (t : STri) :
    MemC t ((latS p q T).map (map3' (hv p q w))) ↔ MemC t (latS p q T) := by
  rw [memC_map]
  constructor
  · rintro ⟨u, hu, hut⟩
    obtain ⟨z, sh, hp, rfl⟩ := (mem_latS hc u).1 hu
    obtain ⟨hp', hc'⟩ := lat_key hc hw z sh hp
    exact ⟨_, (mem_latS hc _).2 ⟨_, _, hp', rfl⟩, hc'.trans hut⟩
  · rintro ⟨u, hu, hut⟩
    obtain ⟨z, sh, hp, rfl⟩ := (mem_latS hc u).1 hu
    obtain ⟨hp', -⟩ := lat_key hc hw z sh hp
    obtain ⟨-, hc2⟩ := lat_key hc hw _ _ hp'
    have hzz : ((w.1 - (w.1 - z.1 - 1, w.2 - z.2 - 1).1 - 1, w.2 - (w.1 - z.1 - 1, w.2 - z.2 - 1).2 - 1) :
        ℤ × ℤ) = z := by ext <;> simp only <;> ring
    rw [Bool.not_not, hzz] at hc2
    exact ⟨_, (mem_latS hc _).2 ⟨_, _, hp', rfl⟩, hc2.symm.trans hut⟩

/-! ### The symbolic half turn -/

/-- **The half turn, symbolic.** The gluing with `X` at the bottom and `Y` at the top placed at `w`, turned over by
`hv`, has the cyclic triangles of the gluing with `Y` at the bottom and `X` at the top placed at `w`. -/
theorem symG_half (hc : 0 < p + q) (X Y : Cap p q) {w : ℤ × ℤ} (hT : 0 < level p q w) {S : List STri}
    (hS : symG X Y w = some S) :
    ∃ S', symG Y X w = some S' ∧ ∀ t, MemC t (S.map (map3' (hv p q w))) ↔ MemC t S' := by
  obtain ⟨T, hw⟩ : ∃ T, level p q w = T := ⟨_, rfl⟩
  have hT0 : T ≠ 0 := by omega
  simp only [symG, hw] at hS
  rcases hA : X.faces.mapM (triS (v0S X Y w T)) with _ | A
  · rw [hA] at hS; simp at hS
  rcases hB : Y.faces.mapM (triS (v1S X Y w T)) with _ | B
  · rw [hA, hB] at hS; simp at hS
  rw [hA, hB] at hS
  obtain rfl := (Option.some.inj hS).symm
  have hA' : Y.faces.mapM (triS (v0S Y X w T)) = some (B.map (map3' (hv p q w))) := by
    have : triS (v0S Y X w T) = fun t => (triS (v1S X Y w T) t).map (map3' (hv p q w)) :=
      funext (triS_map fun x => (v1S_half hc X Y hw hT0 x).symm)
    rw [this, mapM_map_eq, hB]; rfl
  have hB' : X.faces.mapM (triS (v1S Y X w T)) = some (A.map (map3' (hv p q w))) := by
    have : triS (v1S Y X w T) = fun t => (triS (v0S X Y w T) t).map (map3' (hv p q w)) :=
      funext (triS_map fun x => (v0S_half hc X Y hw hT0 x).symm)
    rw [this, mapM_map_eq, hA]; rfl
  refine ⟨B.map (map3' (hv p q w)) ++ A.map (map3' (hv p q w)) ++ latS p q T, ?_, ?_⟩
  · simp only [symG, hw, hA', hB']
  intro t
  simp only [List.map_append, memC_append, lat_half hc hw t]
  tauto

/-! ### The vertices of a gluing -/

lemma lookup_mem {l : List ((ℤ × ℤ) × ℕ)} {z : ℤ × ℤ} {k : ℕ} (h : lookup l z = some k) :
    ∃ e ∈ l, e.2 = k := by
  simp only [lookup] at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨e, List.mem_of_find?_eq_some he, rfl⟩

lemma ht_atvS_dom (hc : 0 < p + q) {X Y : Cap p q} (hFX : F2 X) (hFY : F2 Y) {w : ℤ × ℤ} {T : ℤ} {z : ℤ × ℤ}
    {u : SV} (h : atvS X Y w T z = some u) : InDom p q X.deg.length Y.deg.length T u := by
  simp only [atvS] at h
  split_ifs at h with h1 h2 h3
  · obtain rfl := (Option.some.inj h).symm
    show Red p q (reduceMod p q z) ∧ 0 < level p q (reduceMod p q z) ∧ level p q (reduceMod p q z) < T
    rw [level_reduceMod]
    exact ⟨red_reduceMod hc z, h1.1, h1.2⟩
  · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨e, he, rfl⟩ := lookup_mem hk
    exact hFX.epts e he
  · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨e, he, rfl⟩ := lookup_mem hk
    exact hFY.epts e he

lemma ht_v0S_dom (hc : 0 < p + q) {X Y : Cap p q} (hFX : F2 X) (hFY : F2 Y) {w : ℤ × ℤ} {T : ℤ} {x : CV}
    (hx : OkCV X x) {u : SV} (h : v0S X Y w T x = some u) : InDom p q X.deg.length Y.deg.length T u := by
  cases x with
  | K i => obtain rfl := (Option.some.inj h).symm; exact hx
  | L x y => exact ht_atvS_dom hc hFX hFY h

lemma ht_v1S_dom (hc : 0 < p + q) {X Y : Cap p q} (hFX : F2 X) (hFY : F2 Y) {w : ℤ × ℤ} {T : ℤ} {x : CV}
    (hx : OkCV Y x) {u : SV} (h : v1S X Y w T x = some u) : InDom p q X.deg.length Y.deg.length T u := by
  cases x with
  | K i => obtain rfl := (Option.some.inj h).symm; exact hx
  | L x y => exact ht_atvS_dom hc hFX hFY h

/-- every vertex of a face of the symbolic gluing is in the domain of `labS` -/
lemma ht_symG_dom (hc : 0 < p + q) {X Y : Cap p q} (hFX : F2 X) (hFY : F2 Y) {w : ℤ × ℤ} {T : ℤ}
    (hw : level p q w = T) {S : List STri} (hS : symG X Y w = some S) :
    ∀ s ∈ S, InDom p q X.deg.length Y.deg.length T s.1 ∧ InDom p q X.deg.length Y.deg.length T s.2.1 ∧
      InDom p q X.deg.length Y.deg.length T s.2.2 := by
  simp only [symG, hw] at hS
  rcases hA : X.faces.mapM (triS (v0S X Y w T)) with _ | A
  · rw [hA] at hS; simp at hS
  rcases hB : Y.faces.mapM (triS (v1S X Y w T)) with _ | B
  · rw [hA, hB] at hS; simp at hS
  rw [hA, hB] at hS
  obtain rfl := (Option.some.inj hS).symm
  intro s hs
  rcases List.mem_append.1 hs with hs | hs
  · rcases List.mem_append.1 hs with hs | hs
    · obtain ⟨x, hx, hxs⟩ := mem_mapM hA hs
      obtain ⟨h1, h2, h3⟩ := triS_some hxs
      obtain ⟨o1, o2, o3⟩ := hFX.ok x hx
      exact ⟨ht_v0S_dom hc hFX hFY o1 h1, ht_v0S_dom hc hFX hFY o2 h2, ht_v0S_dom hc hFX hFY o3 h3⟩
    · obtain ⟨x, hx, hxs⟩ := mem_mapM hB hs
      obtain ⟨h1, h2, h3⟩ := triS_some hxs
      obtain ⟨o1, o2, o3⟩ := hFY.ok x hx
      exact ⟨ht_v1S_dom hc hFX hFY o1 h1, ht_v1S_dom hc hFX hFY o2 h2, ht_v1S_dom hc hFX hFY o3 h3⟩
  · obtain ⟨z, sh, hp, rfl⟩ := (mem_latS hc s).1 hs
    simp only [levP, latPred, Bool.and_eq_true, decide_eq_true_eq] at hp
    have hl : ∀ u : ℤ × ℤ, 0 < level p q u → level p q u < T →
        InDom p q X.deg.length Y.deg.length T (lv p q u) := by
      intro u h1 h2
      show Red p q (reduceMod p q u) ∧ 0 < level p q (reduceMod p q u) ∧ level p q (reduceMod p q u) < T
      rw [level_reduceMod]
      exact ⟨red_reduceMod hc u, h1, h2⟩
    exact ⟨hl _ hp.1.1.1 hp.1.1.2, hl _ hp.1.2.1 hp.1.2.2, hl _ hp.2.1 hp.2.2⟩

lemma hv_dom (hc : 0 < p + q) {w : ℤ × ℤ} {T : ℤ} (hw : level p q w = T) {n0 n1 : ℕ} {u : SV}
    (h : InDom p q n0 n1 T u) : InDom p q n1 n0 T (hv p q w u) := by
  cases u with
  | B i => exact h
  | U k => exact h
  | L x y =>
    obtain ⟨-, h1, h2⟩ := h
    show Red p q (reduceMod p q (w.1 - x, w.2 - y)) ∧ 0 < level p q (reduceMod p q (w.1 - x, w.2 - y)) ∧
      level p q (reduceMod p q (w.1 - x, w.2 - y)) < T
    have l1 : level p q (w.1 - x, w.2 - y) = T - level p q (x, y) := by rw [← hw]; simp only [level]; ring
    rw [level_reduceMod, l1]
    exact ⟨red_reduceMod hc _, by omega, by omega⟩

lemma hv_hv (hc : 0 < p + q) (w : ℤ × ℤ) {T : ℤ} {n0 n1 : ℕ} {u : SV} (h : InDom p q n0 n1 T u) :
    hv p q w (hv p q w u) = u := by
  cases u with
  | B i => rfl
  | U k => rfl
  | L x y =>
    obtain ⟨hr, -, -⟩ := h
    show hv p q w (lv p q (w.1 - x, w.2 - y)) = .L x y
    rw [hv_lv hc]
    simp only [sub_sub_cancel, lv, reduceMod_of_red hr]

/-! ### The labelled half turn -/

/-- **The half turn, labelled.** If the gluing with `X` at the bottom and `Y` at the top placed at `w` is a 6-net,
so is the gluing with `Y` at the bottom and `X` at the top placed at `w`, with as many vertices and the same
tetrahedral volume. -/
theorem rawG_half (hc : 0 < p + q) {X Y : Cap p q} (hFX : F2 X) (hFY : F2 Y) {w : ℤ × ℤ}
    (hT : 0 < level p q w) {R : List (ℕ × ℕ × ℕ)} (hR : rawG X Y w = some R) (hN : IsNet (netOf R)) :
    ∃ R', rawG Y X w = some R' ∧ IsNet (netOf R') ∧ (netOf R').verts.card = (netOf R).verts.card ∧
      tetvol (netOf R') = tetvol (netOf R) := by
  classical
  obtain ⟨T, hw⟩ : ∃ T, level p q w = T := ⟨_, rfl⟩
  unfold rawG at hR
  obtain ⟨S, hS, rfl⟩ := Option.map_eq_some_iff.1 hR
  obtain ⟨S', hS', hcyc⟩ := symG_half hc X Y hT hS
  refine ⟨S'.map fun t => TetvolCore.rot (map3' (labS p q Y.deg.length X.deg.length) t), by simp [rawG, hS'], ?_⟩
  set n0 := X.deg.length
  set n1 := Y.deg.length
  set D : Set SV := {u | InDom p q n0 n1 T u} with hD
  have hdom := ht_symG_dom hc hFX hFY hw hS
  have hinj : Set.InjOn (labS p q n0 n1) D := labS_injOn hc n0 n1 T
  have hinj' := labS_injOn hc n1 n0 T
  set g : ℕ → ℕ := fun n => labS p q n1 n0 (hv p q w (Function.invFunOn (labS p q n0 n1) D n)) with hgdef
  have hg : ∀ u ∈ D, g (labS p q n0 n1 u) = labS p q n1 n0 (hv p q w u) := fun u hu => by
    simp only [hgdef, hinj.leftInvOn_invFunOn hu]
  have hverts : ∀ v ∈ (netOf (S.map fun t => TetvolCore.rot (map3' (labS p q n0 n1) t))).verts,
      ∃ u ∈ D, v = labS p q n0 n1 u := by
    intro v hv'
    rw [Net.verts, mem_vertsOf] at hv'
    obtain ⟨f, hf, hvf⟩ := hv'
    simp only [Net.σ, netOf, Finset.mem_image, List.mem_toFinset, List.mem_map] at hf
    obtain ⟨_, ⟨s, hs, rfl⟩, rfl⟩ := hf
    rw [tri_rot] at hvf
    obtain ⟨d1, d2, d3⟩ := hdom s hs
    simp only [tri, map3', Finset.mem_insert, Finset.mem_singleton] at hvf
    rcases hvf with rfl | rfl | rfl
    exacts [⟨_, d1, rfl⟩, ⟨_, d2, rfl⟩, ⟨_, d3, rfl⟩]
  have hgi : Set.InjOn g (netOf (S.map fun t => TetvolCore.rot (map3' (labS p q n0 n1) t))).verts := by
    intro a ha b hb hab
    obtain ⟨u, hu, rfl⟩ := hverts a ha
    obtain ⟨v, hv', rfl⟩ := hverts b hb
    rw [hg u hu, hg v hv'] at hab
    have e := hinj' (hv_dom hc hw hu) (hv_dom hc hw hv') hab
    have : u = v := by
      calc u = hv p q w (hv p q w u) := (hv_hv hc w hu).symm
        _ = hv p q w (hv p q w v) := by rw [e]
        _ = v := hv_hv hc w hv'
    rw [this]
  have hM : ∀ u ∈ (netOf (S'.map fun t => TetvolCore.rot (map3' (labS p q n1 n0) t))).faces,
      TetvolCore.rot u = u := by
    intro u hu
    simp only [netOf, List.mem_toFinset, List.mem_map] at hu
    obtain ⟨s, -, rfl⟩ := hu
    exact rot_rot _
  have hcyc' : ∀ t, (∃ u ∈ (netOf (S.map fun t => TetvolCore.rot (map3' (labS p q n0 n1) t))).faces,
      CycR (map3 g u) t) ↔
      (∃ u ∈ (netOf (S'.map fun t => TetvolCore.rot (map3' (labS p q n1 n0) t))).faces, CycR u t) := by
    intro t
    have hgs : ∀ s ∈ S, map3' g (map3' (labS p q n0 n1) s) = map3' (labS p q n1 n0) (map3' (hv p q w) s) := by
      intro s hs
      obtain ⟨d1, d2, d3⟩ := hdom s hs
      simp only [map3', hg _ d1, hg _ d2, hg _ d3]
    have e1 : (∃ u ∈ (netOf (S.map fun t => TetvolCore.rot (map3' (labS p q n0 n1) t))).faces,
        CycR (map3 g u) t) ↔
        ∃ s ∈ S, CycR (map3' (labS p q n1 n0) (map3' (hv p q w) s)) t := by
      simp only [netOf, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, h⟩
        have h1 := (cycR_rot (map3' (labS p q n0 n1) s)).map g
        rw [hgs s hs] at h1
        exact ⟨s, hs, h1.trans h⟩
      · rintro ⟨s, hs, h⟩
        have h1 := (cycR_rot (map3' (labS p q n0 n1) s)).map g
        rw [hgs s hs] at h1
        exact ⟨_, ⟨s, hs, rfl⟩, h1.symm.trans h⟩
    have e2 : (∃ u ∈ (netOf (S'.map fun t => TetvolCore.rot (map3' (labS p q n1 n0) t))).faces, CycR u t) ↔
        ∃ s ∈ S', CycR (map3' (labS p q n1 n0) s) t := by
      simp only [netOf, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, h⟩
        exact ⟨s, hs, (cycR_rot _).trans h⟩
      · rintro ⟨s, hs, h⟩
        exact ⟨_, ⟨s, hs, rfl⟩, (cycR_rot _).symm.trans h⟩
    have e3 : (∃ s ∈ S, CycR (map3' (labS p q n1 n0) (map3' (hv p q w) s)) t) ↔
        ∃ s ∈ S', CycR (map3' (labS p q n1 n0) s) t := by
      constructor
      · rintro ⟨s, hs, h⟩
        obtain ⟨s', hs', h'⟩ := (hcyc (map3' (hv p q w) s)).1 ⟨_, List.mem_map.2 ⟨s, hs, rfl⟩, CycR.refl _⟩
        exact ⟨s', hs', (h'.map _).trans h⟩
      · rintro ⟨s', hs', h⟩
        obtain ⟨_, hm, h'⟩ := (hcyc s').2 ⟨s', hs', CycR.refl _⟩
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hm
        exact ⟨s, hs, (h'.map _).trans h⟩
    exact e1.trans (e3.trans e2.symm)
  exact transfer hN hgi hM hcyc'

/-- the half turn at length `T > 0` and position `s` (the same placement `wposN a b T s` for both orders) -/
theorem rawTS_half {a b : ℕ} (hc : 0 < a + b) {X Y : Cap a b} (hFX : F2 X) (hFY : F2 Y) {T s : ℕ}
    (hT : 0 < level a b (wposN a b T s)) {R : List (ℕ × ℕ × ℕ)} (hR : rawTS X Y T s = some R)
    (hN : IsNet (netOf R)) :
    ∃ R', rawTS Y X T s = some R' ∧ IsNet (netOf R') ∧ (netOf R').verts.card = (netOf R).verts.card ∧
      tetvol (netOf R') = tetvol (netOf R) :=
  rawG_half hc hFX hFY hT hR hN

end

/-- the placement `wposN` has level `T`, given that `unitLevel` found its point of level `d` -/
theorem level_wposN {a b : ℕ} (hu : level a b (unitLevel a b) = (Nat.gcd a b : ℤ)) (T : ℕ)
    (hT : Nat.gcd a b ∣ T) (v : ℕ) : level a b (wposN a b T v) = T := by
  obtain ⟨a', ha⟩ := Nat.gcd_dvd_left a b
  obtain ⟨b', hb⟩ := Nat.gcd_dvd_right a b
  obtain ⟨k, hk⟩ := hT
  simp only [level, wposN] at hu ⊢
  set d := Nat.gcd a b with hd
  rcases Nat.eq_zero_or_pos d with h0 | hdpos
  · simp [h0] at hk; subst hk
    have ha0 : a = 0 := by rw [ha, h0]; simp
    have hb0 : b = 0 := by rw [hb, h0]; simp
    simp [ha0, hb0]
  · have e1 : v * a / d = v * a' := by
      rw [ha, show v * (d * a') = d * (v * a') by ring, Nat.mul_div_cancel_left _ hdpos]
    have e2 : v * b / d = v * b' := by
      rw [hb, show v * (d * b') = d * (v * b') by ring, Nat.mul_div_cancel_left _ hdpos]
    have e3 : T / d = k := by rw [hk, Nat.mul_div_cancel_left _ hdpos]
    rw [e1, e2, e3]
    push_cast
    have hu' : (b : ℤ) * (unitLevel a b).1 - (a : ℤ) * (unitLevel a b).2 = d := hu
    have : (b : ℤ) * (k * (unitLevel a b).1 + v * a') - a * (k * (unitLevel a b).2 + v * b')
        = k * ((b : ℤ) * (unitLevel a b).1 - (a : ℤ) * (unitLevel a b).2) + v * ((b : ℤ) * a' - a * b') := by
      ring
    rw [this, hu', hk]
    push_cast
    have ha' : (a : ℤ) = d * a' := by exact_mod_cast ha
    have hb' : (b : ℤ) = d * b' := by exact_mod_cast hb
    rw [ha', hb']; ring

/-- the half turn at an admissible length: `d ∣ T`, `0 < T` -/
theorem rawTS_half' {a b : ℕ} (hc : 0 < a + b) (hu : level a b (unitLevel a b) = (Nat.gcd a b : ℤ))
    {X Y : Cap a b} (hFX : F2 X) (hFY : F2 Y) {T s : ℕ} (hd : Nat.gcd a b ∣ T) (hT : 0 < T)
    {R : List (ℕ × ℕ × ℕ)} (hR : rawTS X Y T s = some R) (hN : IsNet (netOf R)) :
    ∃ R', rawTS Y X T s = some R' ∧ IsNet (netOf R') ∧ (netOf R').verts.card = (netOf R).verts.card ∧
      tetvol (netOf R') = tetvol (netOf R) :=
  rawTS_half hc hFX hFY (by rw [level_wposN hu T hd s]; exact_mod_cast hT) hR hN

end Tetvol
