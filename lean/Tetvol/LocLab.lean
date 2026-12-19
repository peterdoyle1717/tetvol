import Tetvol.LocSym
import Tetvol.CycNet
import Tetvol.Flat3
import TetvolCore.Tube

/-!
# Framed locality on numbered gluings (spec notes/lean-spec-L3-M3-locality.md §4 (iv), §10.5–10.7)

The symbolic branch theorem (`branch_sym`, Tetvol/LocSym.lean) carried to the numbered nets `netOf (rawG …)`:
every vertex of a symbolic gluing lies in the domain where the numbering `labS` is injective (`symG_dom`); the faces
at the bottom cap's vertex `B v` are the listed star (`star_faces`); the flattening there, relabelled by
`g = labS′ ∘ ψ ∘ labS⁻¹`, has the child's faces up to rotation; so the child is a 6-net with one vertex fewer and
the tetrahedral volume of the flattening.
-/

namespace Tetvol
open Taut TetvolCore

section dom
variable {p q : ℕ}

lemma lookup_some {l : List ((ℤ × ℤ) × ℕ)} {z : ℤ × ℤ} {k : ℕ} (h : lookup l z = some k) : ∃ e ∈ l, e.2 = k := by
  simp only [lookup, Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨e, List.mem_of_find?_eq_some he, rfl⟩

/-- the three vertices of a symbolic triangle lie in the domain of the numbering -/
def TriDom (p q n0 n1 : ℕ) (T : ℤ) (u : STri) : Prop :=
  InDom p q n0 n1 T u.1 ∧ InDom p q n0 n1 T u.2.1 ∧ InDom p q n0 n1 T u.2.2

lemma lv_dom (hc : 0 < p + q) {n0 n1 : ℕ} {T : ℤ} {z : ℤ × ℤ} (h0 : 0 < level p q z) (hT : level p q z < T) :
    InDom p q n0 n1 T (lv p q z) := by
  have e : level p q ((reduceMod p q z).1, (reduceMod p q z).2) = level p q z := level_reduceMod z
  exact ⟨red_reduceMod hc z, by rw [e]; exact h0, by rw [e]; exact hT⟩

lemma atvS_dom (hc : 0 < p + q) {X Y : Cap p q} (hFX : F2 X) (hFY : F2 Y) {w : ℤ × ℤ} {T : ℤ} {z : ℤ × ℤ}
    {u : SV} (h : atvS X Y w T z = some u) : InDom p q X.deg.length Y.deg.length T u := by
  simp only [atvS] at h
  split_ifs at h with h1 h2 h3
  · obtain rfl := (Option.some.inj h).symm
    exact lv_dom hc h1.1 h1.2
  · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨e, he, rfl⟩ := lookup_some hk
    exact hFX.epts e he
  · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨e, he, rfl⟩ := lookup_some hk
    exact hFY.epts e he

lemma v0S_dom (hc : 0 < p + q) {X Y : Cap p q} (hFX : F2 X) (hFY : F2 Y) {w : ℤ × ℤ} {T : ℤ} {x : CV}
    (hx : OkCV X x) {u : SV} (h : v0S X Y w T x = some u) : InDom p q X.deg.length Y.deg.length T u := by
  cases x with
  | K i => simp only [v0S, Option.some.injEq] at h; subst h; exact hx
  | L x y => exact atvS_dom hc hFX hFY h

lemma v1S_dom (hc : 0 < p + q) {X Y : Cap p q} (hFX : F2 X) (hFY : F2 Y) {w : ℤ × ℤ} {T : ℤ} {x : CV}
    (hx : OkCV Y x) {u : SV} (h : v1S X Y w T x = some u) : InDom p q X.deg.length Y.deg.length T u := by
  cases x with
  | K i => simp only [v1S, Option.some.injEq] at h; subst h; exact hx
  | L x y => exact atvS_dom hc hFX hFY h

/-- **Every vertex of a symbolic gluing is in the numbering's domain.** -/
theorem symG_dom (hc : 0 < p + q) {X Y : Cap p q} (hFX : F2 X) (hFY : F2 Y) {w : ℤ × ℤ} {S : List STri}
    (hS : symG X Y w = some S) : ∀ u ∈ S, TriDom p q X.deg.length Y.deg.length (level p q w) u := by
  simp only [symG] at hS
  rcases hA : X.faces.mapM (triS (v0S X Y w (level p q w))) with _ | A <;> rw [hA] at hS
  · simp at hS
  rcases hB : Y.faces.mapM (triS (v1S X Y w (level p q w))) with _ | B <;> rw [hB] at hS
  · simp at hS
  obtain rfl := (Option.some.inj hS).symm
  intro u hu
  rw [List.mem_append, List.mem_append] at hu
  rcases hu with (hu | hu) | hu
  · obtain ⟨t, ht, htu⟩ := mem_mapM hA hu
    obtain ⟨h1, h2, h3⟩ := triS_some htu
    obtain ⟨o1, o2, o3⟩ := hFX.ok t ht
    exact ⟨v0S_dom hc hFX hFY o1 h1, v0S_dom hc hFX hFY o2 h2, v0S_dom hc hFX hFY o3 h3⟩
  · obtain ⟨t, ht, htu⟩ := mem_mapM hB hu
    obtain ⟨h1, h2, h3⟩ := triS_some htu
    obtain ⟨o1, o2, o3⟩ := hFY.ok t ht
    exact ⟨v1S_dom hc hFX hFY o1 h1, v1S_dom hc hFX hFY o2 h2, v1S_dom hc hFX hFY o3 h3⟩
  · rw [latS, mem_latF hc hP_latS] at hu
    obtain ⟨z, sh, hp, rfl⟩ := hu
    simp only [levP, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact ⟨lv_dom hc hp.1.1.1 hp.1.1.2, lv_dom hc hp.1.2.1 hp.1.2.2, lv_dom hc hp.2.1 hp.2.2⟩

end dom

/-! ### The numbering on triangles -/

section lab
variable {p q : ℕ}

lemma has_iff {u : STri} {s : SV} : STri.has u s = true ↔ u.1 = s ∨ u.2.1 = s ∨ u.2.2 = s := by
  simp only [STri.has, Bool.or_eq_true, beq_iff_eq, or_assoc]

lemma mem_tri_map3 {f : SV → ℕ} {u : STri} {y : ℕ} :
    y ∈ tri (map3' f u) ↔ y = f u.1 ∨ y = f u.2.1 ∨ y = f u.2.2 := by
  simp only [tri, map3', Finset.mem_insert, Finset.mem_singleton]

lemma lab_eq_iff (hc : 0 < p + q) {n0 n1 : ℕ} {T : ℤ} {u v : SV} (hu : InDom p q n0 n1 T u)
    (hv : InDom p q n0 n1 T v) : labS p q n0 n1 u = labS p q n0 n1 v ↔ u = v :=
  ⟨fun h => labS_injOn hc n0 n1 T hu hv h, fun h => h ▸ rfl⟩

/-- a numbered vertex is in a numbered triangle iff the symbolic one is -/
lemma mem_tri_lab (hc : 0 < p + q) {n0 n1 : ℕ} {T : ℤ} {u : STri} (hu : TriDom p q n0 n1 T u) {s : SV}
    (hs : InDom p q n0 n1 T s) : labS p q n0 n1 s ∈ tri (map3' (labS p q n0 n1) u) ↔ STri.has u s = true := by
  rw [mem_tri_map3, has_iff, lab_eq_iff hc hs hu.1, lab_eq_iff hc hs hu.2.1, lab_eq_iff hc hs hu.2.2,
    @eq_comm _ s u.1, @eq_comm _ s u.2.1, @eq_comm _ s u.2.2]

/-- distinct symbolic vertices in the domain have distinct numbers -/
lemma lab_distinct (hc : 0 < p + q) {n0 n1 : ℕ} {T : ℤ} {u : STri} (hu : TriDom p q n0 n1 T u)
    (hd : u.1 ≠ u.2.1 ∧ u.2.1 ≠ u.2.2 ∧ u.1 ≠ u.2.2) :
    (map3' (labS p q n0 n1) u).1 ≠ (map3' (labS p q n0 n1) u).2.1 ∧
      (map3' (labS p q n0 n1) u).2.1 ≠ (map3' (labS p q n0 n1) u).2.2 ∧
      (map3' (labS p q n0 n1) u).1 ≠ (map3' (labS p q n0 n1) u).2.2 := by
  simp only [map3']
  exact ⟨fun h => hd.1 ((lab_eq_iff hc hu.1 hu.2.1).1 h), fun h => hd.2.1 ((lab_eq_iff hc hu.2.1 hu.2.2).1 h),
    fun h => hd.2.2 ((lab_eq_iff hc hu.1 hu.2.2).1 h)⟩

lemma distinct_of_cycR {α : Type} {s t : α × α × α} (h : CycR s t) (hd : s.1 ≠ s.2.1 ∧ s.2.1 ≠ s.2.2 ∧ s.1 ≠ s.2.2) :
    t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 := by
  obtain ⟨a, b, c⟩ := s
  obtain ⟨h1, h2, h3⟩ := hd
  rcases h with rfl | rfl | rfl <;> simp only [rot1, rot2, ne_eq] at * <;>
    exact ⟨by tauto, by tauto, by tauto⟩

lemma has_of_cycR {s t : STri} (h : CycR s t) {x : SV} (hx : STri.has s x = true) : STri.has t x = true := by
  obtain ⟨a, b, c⟩ := s
  rw [has_iff] at hx ⊢
  rcases h with rfl | rfl | rfl <;> simp only [rot1, rot2] at * <;> tauto

/-- faces of a numbered gluing -/
lemma mem_netOf_map {S : List STri} {f : SV → ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ (netOf (S.map fun u => TetvolCore.rot (map3' f u))).faces ↔ ∃ u ∈ S, TetvolCore.rot (map3' f u) = t := by
  simp [netOf]

end lab

/-! ### The parts of a gluing; low and high vertices -/

section parts
variable {p q : ℕ}

/-- a vertex of the bottom cap's piece: `B`, or a lattice point of level at most `c` -/
def Low (p q : ℕ) : SV → Prop
  | .B _ => True
  | .U _ => False
  | .L x y => level p q (x, y) ≤ (p : ℤ) + q

/-- a vertex away from the bottom cap: `U`, or a lattice point above level `c` -/
def High (p q : ℕ) : SV → Prop
  | .B _ => False
  | .U _ => True
  | .L x y => (p : ℤ) + q < level p q (x, y)

lemma not_low_of_high {u : SV} (h : High p q u) : ¬ Low p q u := by
  cases u <;> simp [High, Low] at h ⊢ <;> omega

lemma low_of_has {u : STri} (hu : Low p q u.1 ∧ Low p q u.2.1 ∧ Low p q u.2.2) {s : SV} (hs : STri.has u s = true) :
    Low p q s := by
  rw [has_iff] at hs
  rcases hs with rfl | rfl | rfl
  exacts [hu.1, hu.2.1, hu.2.2]

lemma not_has_of_high {u : STri} (hu : High p q u.1 ∧ High p q u.2.1 ∧ High p q u.2.2) {s : SV} (hs : Low p q s) :
    STri.has u s = false := by
  rcases h : STri.has u s with _ | _
  · rfl
  · rw [has_iff] at h
    rcases h with rfl | rfl | rfl
    exacts [absurd hs (not_low_of_high hu.1), absurd hs (not_low_of_high hu.2.1), absurd hs (not_low_of_high hu.2.2)]

/-- the bottom cap's faces have low vertices -/
lemma capS_low {X : Cap p q} (hFX : F2 X) {SX : List STri} (hSX : capS X = some SX) :
    ∀ u ∈ SX, Low p q u.1 ∧ Low p q u.2.1 ∧ Low p q u.2.2 := by
  have hv : ∀ x : CV, OkCV X x → ∀ s, v0S X X (0, 0) ((p : ℤ) + q + 1) x = some s → Low p q s := by
    intro x hx s h
    cases x with
    | K i => simp only [v0S, Option.some.injEq] at h; subst h; trivial
    | L x y =>
      simp only [OkCV] at hx
      simp only [v0S, atvS] at h
      split_ifs at h with h1 h2 h3
      · obtain rfl := (Option.some.inj h).symm
        show level p q ((reduceMod p q (x, y)).1, (reduceMod p q (x, y)).2) ≤ (p : ℤ) + q
        have e : level p q ((reduceMod p q (x, y)).1, (reduceMod p q (x, y)).2) = level p q (x, y) :=
          level_reduceMod (x, y)
        rw [e]; omega
      · obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 h; trivial
      · omega
  intro u hu
  obtain ⟨t, ht, htu⟩ := mem_mapM hSX hu
  obtain ⟨h1, h2, h3⟩ := triS_some htu
  obtain ⟨o1, o2, o3⟩ := hFX.ok t ht
  exact ⟨hv _ o1 _ h1, hv _ o2 _ h2, hv _ o3 _ h3⟩

/-- **The parts of a gluing longer than `c`**: the bottom cap's faces `capS X`, the top cap's (vertices `U` and
lattice points within `c` of the top), the lattice band -/
theorem symG_parts (hc : 0 < p + q) {X Y : Cap p q} (hFX : F2 X) (hFY : F2 Y) {w : ℤ × ℤ}
    (hT : (p : ℤ) + q < level p q w) {S : List STri} (hS : symG X Y w = some S) {SX : List STri}
    (hSX : capS X = some SX) :
    ∃ SY, S = SX ++ SY ++ latS p q (level p q w) ∧
      ∀ u ∈ SY, TopV p q (level p q w) u.1 ∧ TopV p q (level p q w) u.2.1 ∧ TopV p q (level p q w) u.2.2 := by
  simp only [symG, bottom_eq hFX Y w hT, hSX] at hS
  rcases hY : Y.faces.mapM (triS (v1S X Y w (level p q w))) with _ | SY <;> rw [hY] at hS
  · simp at hS
  refine ⟨SY, (Option.some.inj hS).symm, fun u hu => ?_⟩
  obtain ⟨t, ht, htu⟩ := mem_mapM hY hu
  obtain ⟨h1, h2, h3⟩ := triS_some htu
  obtain ⟨o1, o2, o3⟩ := hFY.ok t ht
  exact ⟨v1S_top hc hT rfl o1 h1, v1S_top hc hT rfl o2 h2, v1S_top hc hT rfl o3 h3⟩

lemma high_of_top {T : ℤ} (hT : 2 * ((p : ℤ) + q) < T) {u : SV} (h : TopV p q T u) : High p q u := by
  cases u <;> simp only [TopV, High] at h ⊢ <;> omega

/-- the faces of a gluing longer than `c` at `B v` are the bottom cap's -/
lemma mem_capS_of_has (hc : 0 < p + q) {X Y : Cap p q} (hFX : F2 X) (hFY : F2 Y) {w : ℤ × ℤ}
    (hT : (p : ℤ) + q < level p q w) {S : List STri} (hS : symG X Y w = some S) {SX : List STri}
    (hSX : capS X = some SX) {u : STri} (hu : u ∈ S) {i : ℕ} (hi : STri.has u (.B i) = true) : u ∈ SX := by
  obtain ⟨SY, rfl, hSY⟩ := symG_parts hc hFX hFY hT hS hSX
  rw [List.mem_append, List.mem_append] at hu
  rcases hu with (hu | hu) | hu
  · exact hu
  · obtain ⟨a1, a2, a3⟩ := hSY u hu
    rw [has_iff] at hi
    rcases hi with h | h | h
    · rw [h] at a1; exact a1.elim
    · rw [h] at a2; exact a2.elim
    · rw [h] at a3; exact a3.elim
  · rw [latS, mem_latF hc hP_latS] at hu
    obtain ⟨z, sh, -, rfl⟩ := hu
    simp [STri.has, lvT, lv] at hi

/-- for a gluing longer than `2c`, a face with a low vertex is in the bottom cap or the lattice up to `2c` -/
lemma mem_Q_of_low (hc : 0 < p + q) {X Y : Cap p q} (hFX : F2 X) (hFY : F2 Y) {w : ℤ × ℤ}
    (hT : 2 * ((p : ℤ) + q) < level p q w) {S : List STri} (hS : symG X Y w = some S) {SX : List STri}
    (hSX : capS X = some SX) {u : STri} (hu : u ∈ S) {s : SV} (hs : Low p q s) (hus : STri.has u s = true) :
    u ∈ SX ++ latUpTo p q (2 * ((p : ℤ) + q)) := by
  obtain ⟨SY, rfl, hSY⟩ := symG_parts hc hFX hFY (by omega) hS hSX
  rw [List.mem_append, List.mem_append] at hu
  rw [List.mem_append]
  rcases hu with (hu | hu) | hu
  · exact Or.inl hu
  · obtain ⟨a1, a2, a3⟩ := hSY u hu
    rw [not_has_of_high ⟨high_of_top hT a1, high_of_top hT a2, high_of_top hT a3⟩ hs] at hus
    cases hus
  · rcases (mem_latS_split hc hT u).1 hu with h | h
    · exact Or.inr h
    · obtain ⟨z, sh, rfl, h1, h2, h3⟩ := latMid_above hc h
      have hh : ∀ z' : ℤ × ℤ, (p : ℤ) + q < level p q z' → High p q (lv p q z') := by
        intro z' hz'
        show (p : ℤ) + q < level p q ((reduceMod p q z').1, (reduceMod p q z').2)
        have e : level p q ((reduceMod p q z').1, (reduceMod p q z').2) = level p q z' := level_reduceMod z'
        rw [e]; exact hz'
      rw [not_has_of_high ⟨hh _ (by omega), hh _ (by omega), hh _ (by omega)⟩ hs] at hus
      cases hus

end parts

/-! ### The star at `B v` in the numbered gluing -/

section star
variable {p q : ℕ}

lemma cycR_props {α : Type} {P : α → Prop} {s t : α × α × α} (h : CycR s t) (hs : P s.1 ∧ P s.2.1 ∧ P s.2.2) :
    P t.1 ∧ P t.2.1 ∧ P t.2.2 := by
  obtain ⟨a, b, c⟩ := s
  obtain ⟨h1, h2, h3⟩ := hs
  rcases h with rfl | rfl | rfl
  · exact ⟨h1, h2, h3⟩
  · exact ⟨h2, h3, h1⟩
  · exact ⟨h3, h1, h2⟩

lemma starFaces_distinct {x : SV} {l : List SV} (hnd : l.Nodup) (hx : x ∉ l) {st : STri}
    (hst : st ∈ starFaces x l) : st.1 ≠ st.2.1 ∧ st.2.1 ≠ st.2.2 ∧ st.1 ≠ st.2.2 := by
  match l, hnd, hx, hst with
  | [a, b, c], hnd, hx, hst =>
    simp only [starFaces, List.mem_cons, List.not_mem_nil, or_false] at hst
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd hx
    rcases hst with rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> intro h <;> subst h <;> simp_all
  | [y, p, z, q], hnd, hx, hst =>
    simp only [starFaces, List.mem_cons, List.not_mem_nil, or_false] at hst
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd hx
    rcases hst with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> intro h <;> subst h <;> simp_all

/-- the star faces of an F4 move contain neither diagonal -/
lemma starFaces4_diag {x y p z q : SV} (hnd : [y, p, z, q].Nodup) (hx : x ∉ [y, p, z, q]) {st : STri}
    (hst : st ∈ starFaces x [y, p, z, q]) :
    ¬ (STri.has st y = true ∧ STri.has st z = true) ∧ ¬ (STri.has st p = true ∧ STri.has st q = true) := by
  simp only [starFaces, List.mem_cons, List.not_mem_nil, or_false] at hst
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd hx
  rcases hst with rfl | rfl | rfl | rfl <;> simp only [has_iff] <;> constructor <;> rintro ⟨h1, h2⟩ <;>
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> simp_all

lemma sum_list_toFinset_rot {L : List (ℕ × ℕ × ℕ)} (hL : L.Pairwise fun s t => tri s ≠ tri t) :
    ∑ f ∈ (L.map TetvolCore.rot).toFinset, (ori f.1 f.2.1 f.2.2 : Chain ℕ) =
      (L.map fun l => (ori l.1 l.2.1 l.2.2 : Chain ℕ)).sum := by
  classical
  have hnd : (L.map TetvolCore.rot).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact hL.imp fun h e => h (by rw [← tri_rot, e, tri_rot])
  rw [List.sum_toFinset _ hnd, List.map_map]
  congr 1
  apply List.map_congr_left
  intro l _
  exact ori_rot l

/-- the link of a vertex as a sum, given its faces as a list (up to rotation) -/
lemma nbhd_eq_sum_list {N : Net ℕ} {x : ℕ} {L : List (ℕ × ℕ × ℕ)}
    (hF : ∀ f, (f ∈ N.faces ∧ x ∈ tri f) ↔ ∃ l ∈ L, TetvolCore.rot l = f)
    (hL : L.Pairwise fun s t => tri s ≠ tri t) :
    nbhd x N.chain = (L.map fun l => (ori l.1 l.2.1 l.2.2 : Chain ℕ)).sum := by
  classical
  rw [Net.nbhd_chain_eq, ← sum_list_toFinset_rot hL]
  congr 1
  ext f
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, hF]

lemma tri_ne {s t : ℕ × ℕ × ℕ} (y : ℕ) (h1 : y ∈ tri t) (h2 : y ∉ tri s) : tri s ≠ tri t := fun h => h2 (h ▸ h1)

lemma pairwise3 {v a b c : ℕ} (hxa : v ≠ a) (hxb : v ≠ b) (hxc : v ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    [(v, a, b), (v, b, c), (v, c, a)].Pairwise fun s t => tri s ≠ tri t := by
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ List.Pairwise.nil)) <;>
      intro t ht <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  · rcases ht with rfl | rfl
    · exact tri_ne c (by simp [tri]) (by simp [tri]; omega)
    · exact tri_ne c (by simp [tri]) (by simp [tri]; omega)
  · subst ht; exact tri_ne a (by simp [tri]) (by simp [tri]; omega)

lemma pairwise4 {v y p z q : ℕ} (hxy : v ≠ y) (hxp : v ≠ p) (hxz : v ≠ z) (hxq : v ≠ q) (hyp : y ≠ p)
    (hyz : y ≠ z) (hyq : y ≠ q) (hpz : p ≠ z) (hpq : p ≠ q) (hzq : z ≠ q) :
    [(v, y, p), (v, p, z), (v, z, q), (v, q, y)].Pairwise fun s t => tri s ≠ tri t := by
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
    (List.Pairwise.cons ?_ List.Pairwise.nil))) <;>
      intro t ht <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  · rcases ht with rfl | rfl | rfl
    · exact tri_ne z (by simp [tri]) (by simp [tri]; omega)
    · exact tri_ne z (by simp [tri]) (by simp [tri]; omega)
    · exact tri_ne q (by simp [tri]) (by simp [tri]; omega)
  · rcases ht with rfl | rfl
    · exact tri_ne q (by simp [tri]) (by simp [tri]; omega)
    · exact tri_ne q (by simp [tri]) (by simp [tri]; omega)
  · subst ht; exact tri_ne y (by simp [tri]) (by simp [tri]; omega)

variable (hc : 0 < p + q) {X Y : Cap p q} (hFX : F2 X) (hFY : F2 Y) {w : ℤ × ℤ}
  (hT : (p : ℤ) + q < level p q w) {S : List STri} (hS : symG X Y w = some S) {SX : List STri}
  (hSX : capS X = some SX) {v : ℕ} {link : List SV}
  (hstar : cycSetEq (SX.filter (·.has (.B v))) (starFaces (.B v) link) = true)
include hc hFX hFY hT hS hSX hstar

/-- the star faces are in the numbering's domain -/
lemma star_dom {st : STri} (hst : st ∈ starFaces (.B v) link) :
    TriDom p q X.deg.length Y.deg.length (level p q w) st := by
  obtain ⟨u, hu, hut⟩ := memC_of_cycSetEq_right hstar ⟨st, hst, CycR.refl st⟩
  obtain ⟨SY, rfl, -⟩ := symG_parts hc hFX hFY hT hS hSX
  have huS : u ∈ SX ++ SY ++ latS p q (level p q w) :=
    List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_filter.1 hu).1)))
  exact cycR_props hut (symG_dom hc hFX hFY hS u huS)

/-- **The faces at `v` of the numbered gluing are the numbered star faces**, up to rotation. -/
lemma star_net (hnd : link.Nodup) (hnv : SV.B v ∉ link)
    (hBv : InDom p q X.deg.length Y.deg.length (level p q w) (.B v)) (f : ℕ × ℕ × ℕ) :
    (f ∈ (netOf (S.map fun u => TetvolCore.rot (map3' (labS p q X.deg.length Y.deg.length) u))).faces ∧
      v ∈ tri f) ↔
    ∃ l ∈ (starFaces (.B v) link).map (map3' (labS p q X.deg.length Y.deg.length)), TetvolCore.rot l = f := by
  set lab := labS p q X.deg.length Y.deg.length
  have hdst : ∀ st ∈ starFaces (.B v) link, (map3' lab st).1 ≠ (map3' lab st).2.1 ∧
      (map3' lab st).2.1 ≠ (map3' lab st).2.2 ∧ (map3' lab st).1 ≠ (map3' lab st).2.2 := fun st hst =>
    lab_distinct hc (star_dom hc hFX hFY hT hS hSX hstar hst) (starFaces_distinct hnd hnv hst)
  have hdom := symG_dom hc hFX hFY hS
  obtain ⟨SY, hSeq, -⟩ := symG_parts hc hFX hFY hT hS hSX
  rw [mem_netOf_map]
  simp only [List.mem_map]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hv⟩
    rw [tri_rot] at hv
    have hhas : STri.has u (.B v) = true := (mem_tri_lab hc (hdom u hu) hBv).1 hv
    have huX := mem_capS_of_has hc hFX hFY hT hS hSX hu hhas
    obtain ⟨st, hst, hc'⟩ := memC_of_cycSetEq_left hstar ⟨u, List.mem_filter.2 ⟨huX, hhas⟩, CycR.refl u⟩
    exact ⟨_, ⟨st, hst, rfl⟩, (rot_of_cycR (hdst st hst) (hc'.map lab)).symm⟩
  · rintro ⟨_, ⟨st, hst, rfl⟩, rfl⟩
    obtain ⟨u, hu, hut⟩ := memC_of_cycSetEq_right hstar ⟨st, hst, CycR.refl st⟩
    obtain ⟨huX, hhas⟩ := List.mem_filter.1 hu
    have huS : u ∈ S := by rw [hSeq]; exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl huX)))
    have e : TetvolCore.rot (map3' lab u) = TetvolCore.rot (map3' lab st) :=
      rot_of_cycR (hdst st hst) (hut.symm.map lab)
    refine ⟨⟨u, huS, e⟩, ?_⟩
    rw [← e, tri_rot]
    exact (mem_tri_lab hc (hdom u huS) hBv).2 hhas

end star

/-! ### Star3, Star4 and the free diagonals in the numbered gluing -/

section star2
variable {p q : ℕ}

lemma freeP3_of_freeIn {B : Branch} {a b c : SV} (hl : B.link = [a, b, c]) {S : List STri}
    (h : TubeData.freeIn B S = true) : ∀ u ∈ S, ¬ (STri.has u a = true ∧ STri.has u b = true ∧ STri.has u c = true) := by
  simp only [TubeData.freeIn, hl, List.all_eq_true] at h
  rintro u hu ⟨h1, h2, h3⟩
  have := h u hu
  simp [h1, h2, h3] at this

lemma freeP4_of_freeIn {B : Branch} {y p z q : SV} (hl : B.link = [y, p, z, q]) {S : List STri}
    (h : TubeData.freeIn B S = true) : ∀ u ∈ S, STri.has u (.B B.v) = true ∨
      (¬ (STri.has u y = true ∧ STri.has u z = true) ∧ ¬ (STri.has u p = true ∧ STri.has u q = true)) := by
  simp only [TubeData.freeIn, hl, List.all_eq_true] at h
  intro u hu
  have := h u hu
  revert this
  rcases STri.has u (.B B.v) <;> rcases STri.has u y <;> rcases STri.has u z <;> rcases STri.has u p <;>
    rcases STri.has u q <;> simp

variable (hc : 0 < p + q) {X Y : Cap p q} (hFX : F2 X) (hFY : F2 Y) {w : ℤ × ℤ}
  (hT : (p : ℤ) + q < level p q w) {S : List STri} (hS : symG X Y w = some S) {SX : List STri}
  (hSX : capS X = some SX) {v : ℕ} {link : List SV}
  (hstar : cycSetEq (SX.filter (·.has (.B v))) (starFaces (.B v) link) = true)
include hc hFX hFY hT hS hSX hstar

/-- a vertex of the link is low -/
lemma link_low {s : SV} (hs : ∃ st ∈ starFaces (.B v) link, STri.has st s = true) : Low p q s := by
  obtain ⟨st, hst, hss⟩ := hs
  obtain ⟨u, hu, hut⟩ := memC_of_cycSetEq_right hstar ⟨st, hst, CycR.refl st⟩
  exact low_of_has (capS_low hFX hSX u (List.mem_filter.1 hu).1) (has_of_cycR hut.symm hss)

/-- a vertex of the link is in the domain -/
lemma link_dom {s : SV} (hs : ∃ st ∈ starFaces (.B v) link, STri.has st s = true) :
    InDom p q X.deg.length Y.deg.length (level p q w) s := by
  obtain ⟨st, hst, hss⟩ := hs
  have := star_dom hc hFX hFY hT hS hSX hstar hst
  rw [has_iff] at hss
  rcases hss with rfl | rfl | rfl
  exacts [this.1, this.2.1, this.2.2]

/-- **Star3.** -/
theorem star3_lab (hnd : link.Nodup) (hnv : SV.B v ∉ link) {a b c : SV} (hl : link = [a, b, c]) :
    Star3 (netOf (S.map fun u => TetvolCore.rot (map3' (labS p q X.deg.length Y.deg.length) u))) v
      (labS p q X.deg.length Y.deg.length a) (labS p q X.deg.length Y.deg.length b)
      (labS p q X.deg.length Y.deg.length c) := by
  set lab := labS p q X.deg.length Y.deg.length with hlab
  have hst1 : ((SV.B v, a, b) : STri) ∈ starFaces (.B v) link := by rw [hl]; simp [starFaces]
  have hst2 : ((SV.B v, b, c) : STri) ∈ starFaces (.B v) link := by rw [hl]; simp [starFaces]
  have d1 := star_dom hc hFX hFY hT hS hSX hstar hst1
  have d2 := star_dom hc hFX hFY hT hS hSX hstar hst2
  have hd : ∀ {s t : SV}, InDom p q X.deg.length Y.deg.length (level p q w) s →
      InDom p q X.deg.length Y.deg.length (level p q w) t → s ≠ t → lab s ≠ lab t :=
    fun hs ht hne h => hne ((lab_eq_iff hc hs ht).1 h)
  have hnd' := hnd; have hnv' := hnv
  rw [hl] at hnd' hnv'
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd' hnv'
  have hxa : v ≠ lab a := hd d1.1 d1.2.1 hnv'.1
  have hxb : v ≠ lab b := hd d1.1 d1.2.2 hnv'.2.1
  have hxc : v ≠ lab c := hd d1.1 d2.2.2 hnv'.2.2
  have hab : lab a ≠ lab b := hd d1.2.1 d1.2.2 hnd'.1.1
  have hac : lab a ≠ lab c := hd d1.2.1 d2.2.2 hnd'.1.2
  have hbc : lab b ≠ lab c := hd d1.2.2 d2.2.2 hnd'.2.1
  refine ⟨⟨hxa, hxb, hxc, hab, hac, hbc⟩, ?_⟩
  rw [nbhd_eq_sum_list (star_net hc hFX hFY hT hS hSX hstar hnd hnv d1.1)]
  · rw [hl]; simp only [starFaces, List.map, map3', List.sum_cons, List.sum_nil, add_zero, hlab, labS, add_assoc]
  · rw [hl]
    simp only [starFaces, List.map, map3', labS, ← hlab, show lab (SV.B v) = v from rfl]
    exact pairwise3 hxa hxb hxc hab hac hbc

/-- **Star4**, for both diagonals. -/
theorem star4_lab (hnd : link.Nodup) (hnv : SV.B v ∉ link) {y p' z q' : SV} (hl : link = [y, p', z, q']) :
    Star4 (netOf (S.map fun u => TetvolCore.rot (map3' (labS p q X.deg.length Y.deg.length) u))) v
      (labS p q X.deg.length Y.deg.length y) (labS p q X.deg.length Y.deg.length p')
      (labS p q X.deg.length Y.deg.length z) (labS p q X.deg.length Y.deg.length q') ∧
    Star4 (netOf (S.map fun u => TetvolCore.rot (map3' (labS p q X.deg.length Y.deg.length) u))) v
      (labS p q X.deg.length Y.deg.length p') (labS p q X.deg.length Y.deg.length z)
      (labS p q X.deg.length Y.deg.length q') (labS p q X.deg.length Y.deg.length y) := by
  set lab := labS p q X.deg.length Y.deg.length with hlab
  have hst1 : ((SV.B v, y, p') : STri) ∈ starFaces (.B v) link := by rw [hl]; simp [starFaces]
  have hst2 : ((SV.B v, z, q') : STri) ∈ starFaces (.B v) link := by rw [hl]; simp [starFaces]
  have d1 := star_dom hc hFX hFY hT hS hSX hstar hst1
  have d2 := star_dom hc hFX hFY hT hS hSX hstar hst2
  have hd : ∀ {s t : SV}, InDom p q X.deg.length Y.deg.length (level p q w) s →
      InDom p q X.deg.length Y.deg.length (level p q w) t → s ≠ t → lab s ≠ lab t :=
    fun hs ht hne h => hne ((lab_eq_iff hc hs ht).1 h)
  have hnd' := hnd; have hnv' := hnv
  rw [hl] at hnd' hnv'
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd' hnv'
  have hxy : v ≠ lab y := hd d1.1 d1.2.1 hnv'.1
  have hxp : v ≠ lab p' := hd d1.1 d1.2.2 hnv'.2.1
  have hxz : v ≠ lab z := hd d1.1 d2.2.1 hnv'.2.2.1
  have hxq : v ≠ lab q' := hd d1.1 d2.2.2 hnv'.2.2.2
  have hyp : lab y ≠ lab p' := hd d1.2.1 d1.2.2 hnd'.1.1
  have hyz : lab y ≠ lab z := hd d1.2.1 d2.2.1 hnd'.1.2.1
  have hyq : lab y ≠ lab q' := hd d1.2.1 d2.2.2 hnd'.1.2.2
  have hpz : lab p' ≠ lab z := hd d1.2.2 d2.2.1 hnd'.2.1.1
  have hpq : lab p' ≠ lab q' := hd d1.2.2 d2.2.2 hnd'.2.1.2
  have hzq : lab z ≠ lab q' := hd d2.2.1 d2.2.2 hnd'.2.2.1
  have hsum : nbhd v (netOf (S.map fun u => TetvolCore.rot (map3' lab u))).chain =
      ori v (lab y) (lab p') + ori v (lab p') (lab z) + ori v (lab z) (lab q') + ori v (lab q') (lab y) := by
    rw [nbhd_eq_sum_list (star_net hc hFX hFY hT hS hSX hstar hnd hnv d1.1)]
    · rw [hl]; simp only [starFaces, List.map, map3', List.sum_cons, List.sum_nil, add_zero, hlab, labS, add_assoc]
    · rw [hl]
      simp only [starFaces, List.map, map3', labS, ← hlab, show lab (SV.B v) = v from rfl]
      exact pairwise4 hxy hxp hxz hxq hyp hyz hyq hpz hpq hzq
  refine ⟨⟨⟨hxy, hxp, hxz, hxq, hyp, hyz, hyq, hpz, hpq, hzq⟩, hsum⟩,
    ⟨⟨hxp, hxz, hxq, hxy, hpz, hpq, hyp.symm, hzq, hyz.symm, hyq.symm⟩, ?_⟩⟩
  rw [hsum]; abel

/-- **F3: the face `{a, b, c}` is absent**, from the free check on the whole gluing -/
lemma habc_lab {a b c : SV} (hl : link = [a, b, c])
    (hfree : ∀ u ∈ S, ¬ (STri.has u a = true ∧ STri.has u b = true ∧ STri.has u c = true)) :
    ({labS p q X.deg.length Y.deg.length a, labS p q X.deg.length Y.deg.length b,
      labS p q X.deg.length Y.deg.length c} : Finset ℕ) ∉
      (netOf (S.map fun u => TetvolCore.rot (map3' (labS p q X.deg.length Y.deg.length) u))).σ := by
  intro h
  obtain ⟨f, hf, htf⟩ := Finset.mem_image.1 h
  obtain ⟨u, hu, rfl⟩ := mem_netOf_map.1 hf
  rw [tri_rot] at htf
  have hdom := symG_dom hc hFX hFY hS u hu
  have da := link_dom hc hFX hFY hT hS hSX hstar (s := a) ⟨(SV.B v, a, b), by rw [hl]; simp [starFaces], by simp [has_iff]⟩
  have db := link_dom hc hFX hFY hT hS hSX hstar (s := b) ⟨(SV.B v, a, b), by rw [hl]; simp [starFaces], by simp [has_iff]⟩
  have dc := link_dom hc hFX hFY hT hS hSX hstar (s := c) ⟨(SV.B v, b, c), by rw [hl]; simp [starFaces], by simp [has_iff]⟩
  refine hfree u hu ⟨(mem_tri_lab hc hdom da).1 ?_, (mem_tri_lab hc hdom db).1 ?_, (mem_tri_lab hc hdom dc).1 ?_⟩ <;>
    rw [htf] <;> simp

/-- **F4: the diagonals are not edges**, from the free check on the whole gluing -/
lemma nadj_lab (hnd : link.Nodup) (hnv : SV.B v ∉ link) {y p' z q' : SV} (hl : link = [y, p', z, q'])
    (hfree : ∀ u ∈ S, STri.has u (.B v) = true ∨
      (¬ (STri.has u y = true ∧ STri.has u z = true) ∧ ¬ (STri.has u p' = true ∧ STri.has u q' = true))) :
    ¬ (netOf (S.map fun u => TetvolCore.rot (map3' (labS p q X.deg.length Y.deg.length) u))).Adj
        (labS p q X.deg.length Y.deg.length y) (labS p q X.deg.length Y.deg.length z) ∧
    ¬ (netOf (S.map fun u => TetvolCore.rot (map3' (labS p q X.deg.length Y.deg.length) u))).Adj
        (labS p q X.deg.length Y.deg.length p') (labS p q X.deg.length Y.deg.length q') := by
  have hdom := symG_dom hc hFX hFY hS
  have dy := link_dom hc hFX hFY hT hS hSX hstar (s := y) ⟨(SV.B v, y, p'), by rw [hl]; simp [starFaces], by simp [has_iff]⟩
  have dp := link_dom hc hFX hFY hT hS hSX hstar (s := p') ⟨(SV.B v, y, p'), by rw [hl]; simp [starFaces], by simp [has_iff]⟩
  have dz := link_dom hc hFX hFY hT hS hSX hstar (s := z) ⟨(SV.B v, z, q'), by rw [hl]; simp [starFaces], by simp [has_iff]⟩
  have dq := link_dom hc hFX hFY hT hS hSX hstar (s := q') ⟨(SV.B v, z, q'), by rw [hl]; simp [starFaces], by simp [has_iff]⟩
  have hnd4 : [y, p', z, q'].Nodup := hl ▸ hnd
  have hnv4 : SV.B v ∉ [y, p', z, q'] := hl ▸ hnv
  -- a face containing both ends of a diagonal is at `B v`, hence a star face, which has neither diagonal
  have key : ∀ u ∈ S, STri.has u (.B v) = true → ¬ (STri.has u y = true ∧ STri.has u z = true) ∧
      ¬ (STri.has u p' = true ∧ STri.has u q' = true) := by
    intro u hu hB
    have huX := mem_capS_of_has hc hFX hFY hT hS hSX hu hB
    obtain ⟨st, hst, hsu⟩ := memC_of_cycSetEq_left hstar ⟨u, List.mem_filter.2 ⟨huX, hB⟩, CycR.refl u⟩
    rw [hl] at hst
    obtain ⟨h1, h2⟩ := starFaces4_diag hnd4 hnv4 hst
    exact ⟨fun ⟨a1, a2⟩ => h1 ⟨has_of_cycR hsu.symm a1, has_of_cycR hsu.symm a2⟩,
      fun ⟨a1, a2⟩ => h2 ⟨has_of_cycR hsu.symm a1, has_of_cycR hsu.symm a2⟩⟩
  have both : ∀ u ∈ S, ¬ (STri.has u y = true ∧ STri.has u z = true) ∧
      ¬ (STri.has u p' = true ∧ STri.has u q' = true) := by
    intro u hu
    rcases hfree u hu with hB | h
    · exact key u hu hB
    · exact h
  constructor
  · rintro ⟨-, t, ht, hy, hz⟩
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨u, hu, rfl⟩ := mem_netOf_map.1 hf
    rw [tri_rot] at hy hz
    exact (both u hu).1 ⟨(mem_tri_lab hc (hdom u hu) dy).1 hy, (mem_tri_lab hc (hdom u hu) dz).1 hz⟩
  · rintro ⟨-, t, ht, hy, hz⟩
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨u, hu, rfl⟩ := mem_netOf_map.1 hf
    rw [tri_rot] at hy hz
    exact (both u hu).2 ⟨(mem_tri_lab hc (hdom u hu) dp).1 hy, (mem_tri_lab hc (hdom u hu) dq).1 hz⟩

end star2

end Tetvol
