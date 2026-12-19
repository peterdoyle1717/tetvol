import Tetvol.Handoff.Label
import Tetvol.Handoff.Mirror
import Chambers.Tube.Turn

/-! # The net is the gluing of its two caps (spec notes/lean-spec-L8-handoff.md §3, S2)

`TwoCaps`: a tube with a cap matched at each end, the far one seen in the tube turned by the half turn `z ↦ w₁ − z`. `lab` numbers
the vertices as `glue` does; at `w = w₁ − (m + m') u` the vertex maps of `glue` are `lab` of the tube's map (`atv_lab`, `v0_lab`,
`v1_lab`), its faces are the faces of the net relabelled (`mem_raw`). -/

namespace Tetvol.Handoff
open Chambers Chambers.Tube TetvolCore TetvolCore.Marks Tetvol.Bridge

variable {n : ℕ} {N : Chambers.Net n} {a b T : ℕ} {ε : ℤ}

/-! ## Faces as triples -/

lemma rot_cyc {x y z : ℕ} (h1 : x ≠ y) (h2 : y ≠ z) (h3 : z ≠ x) : TetvolCore.rot (y, z, x) = TetvolCore.rot (x, y, z) := by
  simp only [TetvolCore.rot]
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega

lemma IsFace.ne (hε : ε = 1 ∨ ε = -1) {x y z : Fin n} (h : IsFace N ε x y z) : x ≠ y ∧ y ≠ z ∧ z ≠ x := by
  obtain ⟨⟨p, q, r⟩, hf, hm⟩ := h
  obtain ⟨h1, h2, h3⟩ := N.distinct _ hf
  simp only at h1 h2 h3
  simp only [faceMatch, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  split_ifs at hm with k1 k2
  · rcases k1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨h1, h2, h3⟩
    · exact ⟨h2, h3, h1⟩
    · exact ⟨h3, h1, h2⟩
  · rcases k2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨h3.symm, h2.symm, h1.symm⟩
    · exact ⟨h2.symm, h1.symm, h3.symm⟩
    · exact ⟨h1.symm, h3.symm, h2.symm⟩
  · rcases hε with rfl | rfl
    · exact absurd hm (by decide)
    · exact absurd hm (by decide)

lemma IsFace.rot {x y z : Fin n} (h : IsFace N ε x y z) : IsFace N ε y z x := by
  obtain ⟨f, hf, hm⟩ := h
  exact ⟨f, hf, by rw [match_rot]; exact hm⟩

/-- two triples on one face with one sign are rotations of each other -/
lemma rot_of_match (hε : ε = 1 ∨ ε = -1) {x y z x' y' z' : Fin n} {f : Tri n} (h : faceMatch (x, y, z) f = ε)
    (h' : faceMatch (x', y', z') f = ε) : (x, y, z) = (x', y', z') ∨ (x, y, z) = (y', z', x') ∨ (x, y, z) = (z', x', y') := by
  obtain ⟨p, q, r⟩ := f
  simp only [faceMatch, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h h' ⊢
  rcases hε with rfl | rfl
  · split_ifs at h with k1 k2
    on_goal 2 => omega
    split_ifs at h' with k1' k2'
    on_goal 2 => omega
    rcases k1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases k1' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
  · split_ifs at h with k1 k2
    split_ifs at h' with k1' k2'
    rcases k2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases k2' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp

/-- a row read through a vertex map -/
lemma triOf_row {f : CV → Option ℕ} {r s : CV × CV × CV} (hr : RotEq s r) {x y z : ℕ} (h1 : f s.1 = some x) (h2 : f s.2.1 = some y)
    (h3 : f s.2.2 = some z) (n1 : x ≠ y) (n2 : y ≠ z) (n3 : z ≠ x) : triOf f r = some (TetvolCore.rot (x, y, z)) := by
  obtain ⟨r1, r2, r3⟩ := r
  rcases hr with rfl | rfl | rfl <;> simp only at h1 h2 h3 <;> simp only [triOf, h1, h2, h3]
  · rw [← rot_cyc n3 n1 n2]
  · rw [← rot_cyc n1 n2 n3]

/-- the heights of the corners of a low triangle -/
lemma low_height {Δ : Bool × (ℤ × ℤ)} {z : ℤ × ℤ} (h : Low (per a b) Δ) (hz : IsCorner z Δ) : height (per a b) z ≤ a + b := by
  obtain ⟨o, x, y⟩ := Δ
  obtain ⟨-, w, hw, hw0⟩ := h
  unfold IsCorner at hz
  have ha : (0 : ℤ) ≤ a := by positivity
  have hb : (0 : ℤ) ≤ b := by positivity
  cases o <;> simp only [Tube.corners, List.mem_cons, List.not_mem_nil, or_false] at hw hz <;>
    rcases hw with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;> simp only [height, mul_add, mul_one] at hw0 ⊢ <;> omega

/-! ## The numbering -/

/-- a tube with a cap matched at each end -/
structure TwoCaps (Z : NetTube N (per a b) T ε) (K₀ K₁ : Finset (Fin n)) (X Y : Cap a b) (κ κ' : ℕ → Fin n) (m m' : ℤ)
    (w₁ : ℤ × ℤ) (hw₁ : height (per a b) w₁ = T) : Prop where
  pos : 0 < a + b
  long : a + b ≤ T
  ends : Z.Ends K₀ K₁
  cap0 : CapAt Z K₀ X κ m
  cap1 : CapAt (Z.turn w₁ hw₁) K₁ Y κ' m'

open Classical in
/-- the number of a vertex in `glue`: the pieces first, then the open tube -/
noncomputable def lab (Z : NetTube N (per a b) T ε) (X Y : Cap a b) (κ κ' : ℕ → Fin n) (m : ℤ) (v : Fin n) : ℕ :=
  if h : ∃ i, i < X.deg.length ∧ κ i = v then h.choose
  else if h : ∃ j, j < Y.deg.length ∧ κ' j = v then X.deg.length + h.choose
  else if h : ∃ z, 0 < height (per a b) z ∧ height (per a b) z < T ∧ Z.φ z = v then
    tid a b (X.deg.length + Y.deg.length) (reduceMod a b (h.choose - m • unit a b)) (height (per a b) h.choose)
  else 0

section
variable {Z : NetTube N (per a b) T ε} {K₀ K₁ : Finset (Fin n)} {X Y : Cap a b} {κ κ' : ℕ → Fin n} {m m' : ℤ}
  {w₁ : ℤ × ℤ} {hw₁ : height (per a b) w₁ = T}

lemma height_sub_unit (a b : ℕ) (m : ℤ) (z : ℤ × ℤ) : height (per a b) (z - m • unit a b) = height (per a b) z := by
  have := height_add_unit a b m (z - m • unit a b)
  rw [sub_add_cancel] at this; exact this.symm

lemma TwoCaps.lab0 (H : TwoCaps Z K₀ K₁ X Y κ κ' m m' w₁ hw₁) {i : ℕ} (hi : i < X.deg.length) : lab Z X Y κ κ' m (κ i) = i := by
  have h : ∃ j, j < X.deg.length ∧ κ j = κ i := ⟨i, hi, rfl⟩
  unfold lab
  rw [dif_pos h]
  exact H.cap0.inj _ _ h.choose_spec.1 hi h.choose_spec.2

lemma TwoCaps.lab1 (H : TwoCaps Z K₀ K₁ X Y κ κ' m m' w₁ hw₁) {j : ℕ} (hj : j < Y.deg.length) :
    lab Z X Y κ κ' m (κ' j) = X.deg.length + j := by
  have h0 : ¬ ∃ i, i < X.deg.length ∧ κ i = κ' j := fun h =>
    Finset.disjoint_left.mp H.ends.disjoint ((H.cap0.image _).mpr h) ((H.cap1.image _).mpr ⟨j, hj, rfl⟩)
  have h : ∃ i, i < Y.deg.length ∧ κ' i = κ' j := ⟨j, hj, rfl⟩
  unfold lab
  rw [dif_neg h0, dif_pos h, H.cap1.inj _ _ h.choose_spec.1 hj h.choose_spec.2]

lemma TwoCaps.lab2 (H : TwoCaps Z K₀ K₁ X Y κ κ' m m' w₁ hw₁) {z : ℤ × ℤ} (h0 : 0 < height (per a b) z)
    (h1 : height (per a b) z < T) : lab Z X Y κ κ' m (Z.φ z) =
      tid a b (X.deg.length + Y.deg.length) (reduceMod a b (z - m • unit a b)) (height (per a b) z) := by
  have hin : Z.Inner (Z.φ z) := ⟨z, h0, h1, rfl⟩
  have hno := (not_congr (H.ends.cover (Z.φ z))).mpr (not_not.mpr hin)
  have k0 : ¬ ∃ i, i < X.deg.length ∧ κ i = Z.φ z := fun h => hno (.inl ((H.cap0.image _).mpr h))
  have k1 : ¬ ∃ i, i < Y.deg.length ∧ κ' i = Z.φ z := fun h => hno (.inr ((H.cap1.image _).mpr h))
  have h : ∃ z', 0 < height (per a b) z' ∧ height (per a b) z' < T ∧ Z.φ z' = Z.φ z := ⟨z, h0, h1, rfl⟩
  unfold lab
  rw [dif_neg k0, dif_neg k1, dif_pos h]
  obtain ⟨e0, e1, e2⟩ := h.choose_spec
  obtain ⟨k, hk⟩ := Z.inner_inj e0 e1 h0 h1 e2
  have r1 : reduceMod a b (h.choose - m • unit a b) = reduceMod a b (z - m • unit a b) :=
    reduceMod_congr H.pos (k := k) (by rw [hk]; abel)
  have r2 : height (per a b) h.choose = height (per a b) z := by
    rw [hk]; exact level_add_per z k
  rw [r1, r2]

/-- where the far cap sits -/
def place (a b : ℕ) (m m' : ℤ) (w₁ : ℤ × ℤ) : ℤ × ℤ := w₁ - (m + m') • unit a b

lemma level_place (hw₁ : height (per a b) w₁ = T) : level a b (place a b m m' w₁) = T := by
  rw [← hw₁]; exact height_sub_unit a b (m + m') w₁

/-- **`glue`'s vertex at a point of the closed tube** is the number of the tube's vertex. -/
lemma TwoCaps.atv_lab (H : TwoCaps Z K₀ K₁ X Y κ κ' m m' w₁ hw₁) {z : ℤ × ℤ} (h0 : 0 ≤ height (per a b) z)
    (h1 : height (per a b) z ≤ T) :
    atv X Y (place a b m m' w₁) T (z - m • unit a b) = some (lab Z X Y κ κ' m (Z.φ z)) := by
  have hl : level a b (z - m • unit a b) = height (per a b) z := height_sub_unit a b m z
  have hT : (0 : ℤ) < T := by exact_mod_cast Z.T_pos
  rcases h0.lt_or_eq with h0 | h0
  · rcases h1.lt_or_eq with h1 | h1
    · rw [H.lab2 h0 h1]
      simp only [atv, hl]
      rw [if_pos ⟨h0, h1⟩]
    · obtain ⟨j, hj, hlk, hφ⟩ := H.cap1.epts (place a b m m' w₁ - (z - m • unit a b)) (by
        rw [height_turn, height_eq, level_place hw₁, height_eq, hl, h1, sub_self])
      have e : w₁ - (place a b m m' w₁ - (z - m • unit a b) + m' • unit a b) = z := by
        simp only [place, add_smul]; abel
      rw [NetTube.turn_φ, e] at hφ
      rw [hφ, H.lab1 hj]
      obtain ⟨k, hk⟩ := reduceMod_eq (a := a) (b := b) (z - m • unit a b)
      have r : reduceMod a b ((place a b m m' w₁).1 - (reduceMod a b (z - m • unit a b)).1,
          (place a b m m' w₁).2 - (reduceMod a b (z - m • unit a b)).2) = reduceMod a b (place a b m m' w₁ - (z - m • unit a b)) := by
        refine reduceMod_congr H.pos (k := -k) ?_
        rw [hk]; ext <;> simp <;> ring
      simp only [atv, hl, h1]
      rw [if_neg (by omega), if_neg (by omega), if_pos trivial, r, hlk]
      rfl
  · obtain ⟨i, hi, hlk, hφ⟩ := H.cap0.epts (z - m • unit a b) (by rw [height_sub_unit, ← h0])
    rw [sub_add_cancel] at hφ
    rw [hφ, H.lab0 hi]
    simp only [atv, hl, ← h0]
    rw [if_neg (by omega), if_pos trivial, hlk]

lemma atv_reduce (hab : 0 < a + b) (w z : ℤ × ℤ) : atv X Y w T (reduceMod a b z) = atv X Y w T z := by
  obtain ⟨k, hk⟩ := reduceMod_eq (a := a) (b := b) z
  rw [hk]; exact atv_shift_z hab X Y w T z k

/-- `glue`'s vertex at a symbol of the near cap -/
lemma TwoCaps.v0_lab (H : TwoCaps Z K₀ K₁ X Y κ κ' m m' w₁ hw₁) {z : ℤ × ℤ} {Δ : Bool × (ℤ × ℤ)} (hΔ : Low (per a b) Δ)
    (hz : IsCorner z Δ) {s : CV} (hs : Sees Z κ X.deg.length m z s) :
    v0 X Y (place a b m m' w₁) T s = some (lab Z X Y κ κ' m (Z.φ z)) := by
  have hc : height (per a b) z ≤ T := (low_height hΔ hz).trans (by exact_mod_cast H.long)
  cases s with
  | K i =>
    obtain ⟨hi, -, he⟩ := hs
    rw [he, H.lab0 hi]; rfl
  | L x y =>
    obtain ⟨z', h1, h2, h3⟩ := hs
    simp only [v0]
    rw [h1, atv_reduce H.pos]
    rcases h3 with rfl | ⟨-, -, h4, h5⟩
    · exact H.atv_lab h2.le hc
    · rw [H.atv_lab h2.le h4.le, h5]

/-- `glue`'s vertex at a symbol of the far cap -/
lemma TwoCaps.v1_lab (H : TwoCaps Z K₀ K₁ X Y κ κ' m m' w₁ hw₁) {z : ℤ × ℤ} {Δ : Bool × (ℤ × ℤ)} (hΔ : Low (per a b) Δ)
    (hz : IsCorner z Δ) {s : CV} (hs : Sees (Z.turn w₁ hw₁) κ' Y.deg.length m' z s) :
    v1 X Y (place a b m m' w₁) T s = some (lab Z X Y κ κ' m (Z.φ (w₁ - z))) := by
  have hc : height (per a b) z ≤ T := (low_height hΔ hz).trans (by exact_mod_cast H.long)
  cases s with
  | K i =>
    obtain ⟨hi, -, he⟩ := hs
    rw [NetTube.turn_φ] at he
    rw [he, H.lab1 hi]; rfl
  | L x y =>
    obtain ⟨z', h1, h2, h3⟩ := hs
    have key : height (per a b) z' ≤ T → v1 X Y (place a b m m' w₁) T (.L x y) = some (lab Z X Y κ κ' m (Z.φ (w₁ - z'))) := by
      intro h4
      obtain ⟨k, hk⟩ := reduceMod_eq (a := a) (b := b) (z' - m' • unit a b)
      rw [← h1, Prod.mk.injEq] at hk
      have e : ((place a b m m' w₁).1 - x, (place a b m m' w₁).2 - y) =
          ((w₁ - z' - m • unit a b).1 + (-k) * a, (w₁ - z' - m • unit a b).2 + (-k) * b) := by
        rw [hk.1, hk.2]
        ext <;> simp [place] <;> ring
      simp only [v1]
      rw [e, atv_shift_z H.pos]
      exact H.atv_lab (by rw [height_turn, hw₁]; omega) (by rw [height_turn, hw₁]; omega)
    rcases h3 with rfl | ⟨-, -, h4, h5⟩
    · exact key hc
    · rw [key h4.le]
      rw [NetTube.turn_φ, NetTube.turn_φ] at h5
      rw [h5]

/-! ## The faces -/

/-- `t` is a face of the net, relabelled and rotated -/
def Raw (Z : NetTube N (per a b) T ε) (X Y : Cap a b) (κ κ' : ℕ → Fin n) (m : ℤ) (t : ℕ × ℕ × ℕ) : Prop :=
  ∃ x y z, IsFace N ε x y z ∧ t = TetvolCore.rot (lab Z X Y κ κ' m x, lab Z X Y κ κ' m y, lab Z X Y κ κ' m z)

lemma TwoCaps.lab_spec (H : TwoCaps Z K₀ K₁ X Y κ κ' m m' w₁ hw₁) (v : Fin n) :
    (∃ i, i < X.deg.length ∧ v = κ i ∧ lab Z X Y κ κ' m v = i) ∨
    (∃ j, j < Y.deg.length ∧ v = κ' j ∧ lab Z X Y κ κ' m v = X.deg.length + j) ∨
    ∃ z, 0 < height (per a b) z ∧ height (per a b) z < T ∧ v = Z.φ z ∧ lab Z X Y κ κ' m v =
      tid a b (X.deg.length + Y.deg.length) (reduceMod a b (z - m • unit a b)) (level a b (reduceMod a b (z - m • unit a b))) := by
  by_cases hin : Z.Inner v
  · obtain ⟨z, h0, h1, rfl⟩ := hin
    refine .inr (.inr ⟨z, h0, h1, rfl, ?_⟩)
    rw [H.lab2 h0 h1, Handoff.level_reduceMod]
    congr 1
    exact (height_sub_unit a b m z).symm
  · rcases (H.ends.cover v).mpr hin with h | h
    · obtain ⟨i, hi, rfl⟩ := (H.cap0.image v).mp h
      exact .inl ⟨i, hi, rfl, H.lab0 hi⟩
    · obtain ⟨j, hj, rfl⟩ := (H.cap1.image v).mp h
      exact .inr (.inl ⟨j, hj, rfl, H.lab1 hj⟩)

lemma TwoCaps.lab_inj (H : TwoCaps Z K₀ K₁ X Y κ κ' m m' w₁ hw₁) : Function.Injective (lab Z X Y κ κ' m) := by
  have hge : ∀ z, 0 < height (per a b) z → X.deg.length + Y.deg.length ≤
      tid a b (X.deg.length + Y.deg.length) (reduceMod a b (z - m • unit a b)) (level a b (reduceMod a b (z - m • unit a b))) :=
    fun z h0 => tid_ge H.pos (reduceMod_idem H.pos _) (by
      rw [Handoff.level_reduceMod]; exact h0.trans_eq (height_sub_unit a b m z).symm)
  intro v v' h
  rcases H.lab_spec v with ⟨i, hi, e, l⟩ | ⟨i, hi, e, l⟩ | ⟨z, h0, h1, e, l⟩ <;>
    rcases H.lab_spec v' with ⟨i', hi', e', l'⟩ | ⟨i', hi', e', l'⟩ | ⟨z', h0', h1', e', l'⟩ <;> rw [l, l'] at h
  · rw [e, e', h]
  · omega
  · have := hge z' h0'; omega
  · omega
  · rw [e, e', Nat.add_left_cancel h]
  · have := hge z' h0'; omega
  · have := hge z h0; omega
  · have := hge z h0; omega
  · have hr := tid_inj H.pos (reduceMod_idem H.pos _) (by
      rw [Handoff.level_reduceMod]; exact h0.trans_eq (height_sub_unit a b m z).symm) (reduceMod_idem H.pos _) (by
      rw [Handoff.level_reduceMod]; exact h0'.trans_eq (height_sub_unit a b m z').symm) h
    obtain ⟨k, hk⟩ := reduceMod_eq (a := a) (b := b) (z - m • unit a b)
    obtain ⟨k', hk'⟩ := reduceMod_eq (a := a) (b := b) (z' - m • unit a b)
    rw [hk, hk', Prod.mk.injEq] at hr
    have : z = z' + (k' - k) • per a b := by
      refine Prod.ext ?_ ?_
      · have := hr.1; simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this ⊢; linarith
      · have := hr.2; simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this ⊢; linarith
    rw [e, e', this, Z.periodic_mul]

/-- the relabelled triple does not depend on the corner it starts at -/
lemma TwoCaps.rot3 (H : TwoCaps Z K₀ K₁ X Y κ κ' m m' w₁ hw₁) {x y z : Fin n} (h : x ≠ y ∧ y ≠ z ∧ z ≠ x) :
    TetvolCore.rot (lab Z X Y κ κ' m y, lab Z X Y κ κ' m z, lab Z X Y κ κ' m x) =
      TetvolCore.rot (lab Z X Y κ κ' m x, lab Z X Y κ κ' m y, lab Z X Y κ κ' m z) :=
  rot_cyc (H.lab_inj.ne h.1) (H.lab_inj.ne h.2.1) (H.lab_inj.ne h.2.2)

lemma TwoCaps.tri0 (H : TwoCaps Z K₀ K₁ X Y κ κ' m m' w₁ hw₁) {Δ : Bool × (ℤ × ℤ)} (hΔ : Low (per a b) Δ) {r s : CV × CV × CV}
    (hr : RotEq s r) (hs : SeesRow Z κ X.deg.length m Δ s) : triOf (v0 X Y (place a b m m' w₁) T) r =
      some (TetvolCore.rot (lab Z X Y κ κ' m (Z.φ (Tube.corners Δ).1), lab Z X Y κ κ' m (Z.φ (Tube.corners Δ).2.1),
        lab Z X Y κ κ' m (Z.φ (Tube.corners Δ).2.2))) := by
  obtain ⟨n1, n2, n3⟩ := IsFace.ne Z.eps (Z.faces Δ (hΔ.active Z.T_pos))
  exact triOf_row hr (H.v0_lab hΔ (by simp [IsCorner]) hs.1) (H.v0_lab hΔ (by simp [IsCorner]) hs.2.1)
    (H.v0_lab hΔ (by simp [IsCorner]) hs.2.2) (H.lab_inj.ne n1) (H.lab_inj.ne n2) (H.lab_inj.ne n3)

lemma TwoCaps.tri1 (H : TwoCaps Z K₀ K₁ X Y κ κ' m m' w₁ hw₁) {Δ : Bool × (ℤ × ℤ)} (hΔ : Low (per a b) Δ) {r s : CV × CV × CV}
    (hr : RotEq s r) (hs : SeesRow (Z.turn w₁ hw₁) κ' Y.deg.length m' Δ s) : triOf (v1 X Y (place a b m m' w₁) T) r =
      some (TetvolCore.rot (lab Z X Y κ κ' m (Z.φ (w₁ - (Tube.corners Δ).1)), lab Z X Y κ κ' m (Z.φ (w₁ - (Tube.corners Δ).2.1)),
        lab Z X Y κ κ' m (Z.φ (w₁ - (Tube.corners Δ).2.2)))) := by
  obtain ⟨n1, n2, n3⟩ := IsFace.ne Z.eps ((Z.turn w₁ hw₁).faces Δ (hΔ.active Z.T_pos))
  exact triOf_row hr (H.v1_lab hΔ (by simp [IsCorner]) hs.1) (H.v1_lab hΔ (by simp [IsCorner]) hs.2.1)
    (H.v1_lab hΔ (by simp [IsCorner]) hs.2.2) (H.lab_inj.ne n1) (H.lab_inj.ne n2) (H.lab_inj.ne n3)

/-- every row of the near cap is read, as a face of the net -/
lemma TwoCaps.row0 (H : TwoCaps Z K₀ K₁ X Y κ κ' m m' w₁ hw₁) : ∀ r ∈ X.faces, ∃ t, triOf (v0 X Y (place a b m m' w₁) T) r = some t ∧
    Raw Z X Y κ κ' m t := by
  intro r hr
  rcases H.cap0.rows r hr with ⟨Δ, hΔ, s, hs, hs'⟩ | ⟨i, j, k, rfl, hi, hj, hk, hf⟩
  · exact ⟨_, H.tri0 hΔ hs hs', _, _, _, Z.faces Δ (hΔ.active Z.T_pos), rfl⟩
  · exact ⟨TetvolCore.rot (i, j, k), rfl, _, _, _, hf, by rw [H.lab0 hi, H.lab0 hj, H.lab0 hk]⟩

lemma TwoCaps.row1 (H : TwoCaps Z K₀ K₁ X Y κ κ' m m' w₁ hw₁) : ∀ r ∈ Y.faces, ∃ t, triOf (v1 X Y (place a b m m' w₁) T) r = some t ∧
    Raw Z X Y κ κ' m t := by
  intro r hr
  rcases H.cap1.rows r hr with ⟨Δ, hΔ, s, hs, hs'⟩ | ⟨i, j, k, rfl, hi, hj, hk, hf⟩
  · exact ⟨_, H.tri1 hΔ hs hs', _, _, _, (Z.turn w₁ hw₁).faces Δ (hΔ.active Z.T_pos), rfl⟩
  · exact ⟨TetvolCore.rot (X.deg.length + i, X.deg.length + j, X.deg.length + k), rfl, _, _, _, hf, by
      rw [H.lab1 hi, H.lab1 hj, H.lab1 hk]⟩

/-- **The raw list of `glue` is the list of the faces of the net, relabelled.** -/
theorem TwoCaps.mem_raw (H : TwoCaps Z K₀ K₁ X Y κ κ' m m' w₁ hw₁) (t : ℕ × ℕ × ℕ) :
    ((∃ r ∈ X.faces, triOf (v0 X Y (place a b m m' w₁) T) r = some t) ∨ (∃ r ∈ Y.faces, triOf (v1 X Y (place a b m m' w₁) T) r = some t) ∨
      t ∈ latFaces X Y (place a b m m' w₁) T) ↔ Raw Z X Y κ κ' m t := by
  constructor
  · rintro (⟨r, hr, h⟩ | ⟨r, hr, h⟩ | h)
    · obtain ⟨t', h', ht'⟩ := H.row0 r hr
      rw [h, Option.some.injEq] at h'; exact h' ▸ ht'
    · obtain ⟨t', h', ht'⟩ := H.row1 r hr
      rw [h, Option.some.injEq] at h'; exact h' ▸ ht'
    · obtain ⟨Δ, hin, i, j, k, hi, hj, hk, rfl⟩ := (mem_latFaces H.pos).mp h
      have key : ∀ z ∈ [(Tube.corners Δ).1, (Tube.corners Δ).2.1, (Tube.corners Δ).2.2],
          0 < height (per a b) (z + m • unit a b) ∧ height (per a b) (z + m • unit a b) < T ∧
          atv X Y (place a b m m' w₁) T z = some (lab Z X Y κ κ' m (Z.φ (z + m • unit a b))) := by
        intro z hz
        have h1 := hin z hz
        have e := height_add_unit a b m z
        rw [height_eq a b z] at e
        refine ⟨by rw [e]; exact h1.1, by rw [e]; exact h1.2, ?_⟩
        have := H.atv_lab (z := z + m • unit a b) (by rw [e]; exact h1.1.le) (by rw [e]; exact h1.2.le)
        rwa [add_sub_cancel_right] at this
      have k1 := key _ (by simp : (Tube.corners Δ).1 ∈ _)
      have k2 := key _ (by simp : (Tube.corners Δ).2.1 ∈ _)
      have k3 := key _ (by simp : (Tube.corners Δ).2.2 ∈ _)
      have hact : Tube.Active (per a b) T (Δ.1, Δ.2 + m • unit a b) := by
        simp only [Tube.Active, corners_add]
        exact ⟨min_lt_iff.mpr (.inr k3.2.1), lt_max_iff.mpr (.inr k3.1)⟩
      have hf := Z.faces _ hact
      simp only [corners_add] at hf
      refine ⟨_, _, _, hf, ?_⟩
      rw [k1.2.2, Option.some.injEq] at hi
      rw [k2.2.2, Option.some.injEq] at hj
      rw [k3.2.2, Option.some.injEq] at hk
      rw [hi, hj, hk]
  · rintro ⟨x, y, z, ⟨f, hf, hm⟩, rfl⟩
    by_cases hc : Z.Covers f
    · obtain ⟨Δ, hΔ, h0⟩ := hc
      have hs := match_sign Z hΔ hf h0
      have hne := IsFace.ne Z.eps ⟨f, hf, hs⟩
      have e : TetvolCore.rot (lab Z X Y κ κ' m x, lab Z X Y κ κ' m y, lab Z X Y κ κ' m z) =
          TetvolCore.rot (lab Z X Y κ κ' m (Z.φ (Tube.corners Δ).1), lab Z X Y κ κ' m (Z.φ (Tube.corners Δ).2.1),
            lab Z X Y κ κ' m (Z.φ (Tube.corners Δ).2.2)) := by
        rcases rot_of_match Z.eps hm hs with h | h | h <;> obtain ⟨h1, h2⟩ := Prod.mk.inj h <;> obtain ⟨h2, h3⟩ := Prod.mk.inj h2 <;>
          rw [h1, h2, h3]
        · exact H.rot3 hne
        · exact (H.rot3 ⟨hne.2.2, hne.1, hne.2.1⟩).symm
      rw [e]
      by_cases hl : ∃ z ∈ [(Tube.corners Δ).1, (Tube.corners Δ).2.1, (Tube.corners Δ).2.2], height (per a b) z ≤ 0
      · have hlow := low_of_active hΔ ((low_iff Δ).mpr hl)
        obtain ⟨r, hr, s, hs, hs'⟩ := H.cap0.low Δ hlow
        exact .inl ⟨r, hr, H.tri0 hlow hs hs'⟩
      · by_cases hh : ∃ z ∈ [(Tube.corners Δ).1, (Tube.corners Δ).2.1, (Tube.corners Δ).2.2], (T : ℤ) ≤ height (per a b) z
        · obtain ⟨z, hz, hzT⟩ := hh
          have hlow : Low (per a b) (turnTri w₁ Δ) := low_of_active (active_turn hw₁ hΔ) ((low_iff _).mpr
            ⟨w₁ - z, mem_corners_turn hz, by rw [height_turn, hw₁]; omega⟩)
          obtain ⟨r, hr, s, hs, hs'⟩ := H.cap1.low _ hlow
          refine .inr (.inl ⟨r, hr, (H.tri1 hlow hs hs').trans ?_⟩)
          rcases corners_turn w₁ Δ with h | h <;> rw [h] <;> simp only [sub_sub_cancel]
          · rw [← H.rot3 ⟨hne.2.2, hne.1, hne.2.1⟩]
          · rw [H.rot3 hne]
        · simp only [not_exists, not_and, not_le] at hl hh
          refine .inr (.inr ((mem_latFaces H.pos).mpr ⟨(Δ.1, Δ.2 + (-m) • unit a b), ?_, ?_⟩))
          · simp only [corners_add, List.mem_cons, List.not_mem_nil, or_false]
            have key : ∀ z, 0 < height (per a b) z → height (per a b) z < T →
                0 < level a b (z + (-m) • unit a b) ∧ level a b (z + (-m) • unit a b) < T := fun z h1 h2 => by
              have e := height_add_unit a b (-m) z
              rw [height_eq a b (z + _)] at e
              rw [e]; exact ⟨h1, h2⟩
            rintro z (rfl | rfl | rfl)
            · exact key _ (hl _ (by simp)) (hh _ (by simp))
            · exact key _ (hl _ (by simp)) (hh _ (by simp))
            · exact key _ (hl _ (by simp)) (hh _ (by simp))
          · simp only [corners_add]
            have key : ∀ z, 0 < height (per a b) z → height (per a b) z < T →
                atv X Y (place a b m m' w₁) T (z + (-m) • unit a b) = some (lab Z X Y κ κ' m (Z.φ z)) := fun z h1 h2 => by
              rw [neg_smul, ← sub_eq_add_neg]; exact H.atv_lab h1.le h2.le
            exact ⟨_, _, _, key _ (hl _ (by simp)) (hh _ (by simp)), key _ (hl _ (by simp)) (hh _ (by simp)),
              key _ (hl _ (by simp)) (hh _ (by simp)), rfl⟩
    · have hε0 : faceMatch (x, y, z) f ≠ 0 := by rw [hm]; rcases Z.eps with rfl | rfl <;> decide
      have hv := verts_of_match hε0
      have n := IsFace.ne Z.eps ⟨f, hf, hm⟩
      rcases H.ends.beyond f hf hc with h | h
      · obtain ⟨i, hi, rfl⟩ := (H.cap0.image _).mp (h ((hv x).mpr (by simp)))
        obtain ⟨j, hj, rfl⟩ := (H.cap0.image _).mp (h ((hv y).mpr (by simp)))
        obtain ⟨k, hk, rfl⟩ := (H.cap0.image _).mp (h ((hv z).mpr (by simp)))
        obtain ⟨r, hr, hrot⟩ := H.cap0.inside i j k hi hj hk ⟨f, hf, hm⟩
        refine .inl ⟨r, hr, triOf_row hrot ?_ ?_ ?_ (H.lab_inj.ne n.1) (H.lab_inj.ne n.2.1) (H.lab_inj.ne n.2.2)⟩
        · rw [H.lab0 hi]; rfl
        · rw [H.lab0 hj]; rfl
        · rw [H.lab0 hk]; rfl
      · obtain ⟨i, hi, rfl⟩ := (H.cap1.image _).mp (h ((hv x).mpr (by simp)))
        obtain ⟨j, hj, rfl⟩ := (H.cap1.image _).mp (h ((hv y).mpr (by simp)))
        obtain ⟨k, hk, rfl⟩ := (H.cap1.image _).mp (h ((hv z).mpr (by simp)))
        obtain ⟨r, hr, hrot⟩ := H.cap1.inside i j k hi hj hk ⟨f, hf, hm⟩
        refine .inr (.inl ⟨r, hr, triOf_row hrot ?_ ?_ ?_ (H.lab_inj.ne n.1) (H.lab_inj.ne n.2.1) (H.lab_inj.ne n.2.2)⟩)
        · rw [H.lab1 hi]; rfl
        · rw [H.lab1 hj]; rfl
        · rw [H.lab1 hk]; rfl

end

end Tetvol.Handoff
