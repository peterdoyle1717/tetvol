import TetvolCore.FixCheck
import Tetvol.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Gluing caps (spec L3, M2): positions, translation, vertex count

`TetvolCore.glue` is the executable transcription of caplib's `glue` (`TetvolCore/Glue.lean`; the fixtures of
`TetvolCore/Fix` compare it with caplib on 195,226 gluings). Here:

* `wpos a b T s` for `s : ZMod d`, through the canonical lift `s.val ∈ [0, d)`, and `glueTS`;
* `glue_translate`: moving the top cap's placement by a multiple of `(p, q)` (a deck transformation of the tube)
  does not change the gluing;
* `glue_verts`: when a gluing succeeds, its net has `V` vertices, `V = 2 + T + (A6 X + A6 Y)/6` with
  `A6 = (sum of the prescribed degrees) - 3d`, provided the caps' prescribed degrees are positive and `X` has a vertex.
-/

namespace Tetvol
open TetvolCore Taut

/-- six times the area of a cap (caplib `cap_from_code`: `sum(deg) - 3d`) -/
def capA6 {p q : ℕ} (X : Cap p q) : ℤ := (X.deg.sum : ℤ) - 3 * (Nat.gcd p q : ℤ)

/-- the net of a face list -/
def netOf (F : List (ℕ × ℕ × ℕ)) : Net ℕ := ⟨F.toFinset⟩

/-- the placement of the top cap at length `T` and position `s ∈ ZMod d`, by the canonical lift `s.val` -/
def wpos (a b T : ℕ) (s : ZMod (Nat.gcd a b)) : ℤ × ℤ := wposN a b T s.val

/-- the capped tube `glue(X, Y, T, s)` -/
def glueTS {a b : ℕ} (X Y : Cap a b) (T : ℕ) (s : ZMod (Nat.gcd a b)) : Option (ℕ × List (ℕ × ℕ × ℕ)) :=
  glue X Y (wpos a b T s)

/-- the placement has level `T`, given that `unitLevel` found its point of level `d` (checked for the twelve types
in `unitLevel_ok`) -/
theorem level_wpos {a b : ℕ} (hu : level a b (unitLevel a b) = (Nat.gcd a b : ℤ)) (T : ℕ) (hT : Nat.gcd a b ∣ T)
    (s : ZMod (Nat.gcd a b)) : level a b (wpos a b T s) = T := by
  obtain ⟨a', ha⟩ := Nat.gcd_dvd_left a b
  obtain ⟨b', hb⟩ := Nat.gcd_dvd_right a b
  obtain ⟨k, hk⟩ := hT
  simp only [level, wpos, wposN] at hu ⊢
  generalize s.val = v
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
    have hab : (b : ℤ) * a' - a * b' = 0 := by
      rw [ha, hb]; push_cast; ring
    rw [hab]; push_cast; ring

/-- `unitLevel` finds a point of level `d` for each of the twelve types -/
theorem unitLevel_ok : ∀ ab ∈ [(2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1),
    (6, 0)], level ab.1 ab.2 (unitLevel ab.1 ab.2) = (Nat.gcd ab.1 ab.2 : ℤ) := by decide

/-! ## Translation by the period `(p, q)` -/

section translate
variable {p q : ℕ}

lemma level_shift (z : ℤ × ℤ) (m : ℤ) : level p q (z.1 + m * p, z.2 + m * q) = level p q z := by
  simp only [level]; ring

lemma reduceMod_shift (hc : 0 < p + q) (z : ℤ × ℤ) (m : ℤ) :
    reduceMod p q (z.1 + m * p, z.2 + m * q) = reduceMod p q z := by
  simp only [reduceMod]
  have hc' : ((p : ℤ) + q) ≠ 0 := by omega
  have : (z.1 + m * p + (z.2 + m * q)) / ((p : ℤ) + q) = (z.1 + z.2) / ((p : ℤ) + q) + m := by
    rw [show z.1 + m * p + (z.2 + m * q) = (z.1 + z.2) + m * ((p : ℤ) + q) by ring, Int.add_mul_ediv_right _ _ hc']
  rw [this]
  ext <;> simp <;> ring

lemma atv_shift_z (hc : 0 < p + q) (X Y : Cap p q) (w : ℤ × ℤ) (T : ℤ) (z : ℤ × ℤ) (m : ℤ) :
    atv X Y w T (z.1 + m * p, z.2 + m * q) = atv X Y w T z := by
  simp only [atv, level_shift, reduceMod_shift hc]

lemma atv_shift_w (hc : 0 < p + q) (X Y : Cap p q) (w : ℤ × ℤ) (T : ℤ) (z : ℤ × ℤ) (m : ℤ) :
    atv X Y (w.1 + m * p, w.2 + m * q) T z = atv X Y w T z := by
  simp only [atv]
  have : ∀ u : ℤ × ℤ, reduceMod p q (w.1 + m * p - u.1, w.2 + m * q - u.2) = reduceMod p q (w.1 - u.1, w.2 - u.2) :=
    fun u => by
      rw [← reduceMod_shift hc (w.1 - u.1, w.2 - u.2) m]
      congr 1; ext <;> simp <;> ring
  simp only [this]

theorem glue_translate (hc : 0 < p + q) (X Y : Cap p q) (w : ℤ × ℤ) (m : ℤ) :
    glue X Y (w.1 + m * p, w.2 + m * q) = glue X Y w := by
  have hat : atv X Y (w.1 + m * p, w.2 + m * q) = atv X Y w := by
    funext T z; exact atv_shift_w hc X Y w T z m
  have hv0 : v0 X Y (w.1 + m * p, w.2 + m * q) = v0 X Y w := by
    funext T x; cases x <;> simp [v0, hat]
  have hv1 : v1 X Y (w.1 + m * p, w.2 + m * q) = v1 X Y w := by
    funext T x
    cases x with
    | K i => simp [v1]
    | L x y =>
      simp only [v1, hat]
      rw [← atv_shift_z hc X Y w T (w.1 - x, w.2 - y) m]
      congr 1; ext <;> simp <;> ring
  have hlat : latFaces X Y (w.1 + m * p, w.2 + m * q) = latFaces X Y w := by
    funext T; simp only [latFaces, hat]
  simp only [glue, level_shift, hv0, hv1, hlat]

end translate

/-! ## The vertex count -/

section count

lemma sum_range_indicator (a : ℕ) :
    ∀ V : ℕ, ((List.range V).map (fun u => if a = u then 1 else 0)).sum = if a < V then 1 else 0
  | 0 => by simp
  | V + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_range_indicator a V]
    by_cases h1 : a < V
    · have : a ≠ V := by omega
      simp [h1, this, show a < V + 1 by omega]
    · by_cases h2 : a = V
      · subst h2; simp
      · simp [h1, h2, show ¬ a < V + 1 by omega]

/-- the face corners at `u`: summing their numbers over `u < V` counts every corner whose vertex is below `V` -/
lemma sum_count_eq_length {α : Type*} (V : ℕ) :
    ∀ l : List (ℕ × α), (∀ x ∈ l, x.1 < V) →
      ((List.range V).map (fun u => (l.filter (·.1 == u)).length)).sum = l.length
  | [], _ => by simp
  | x :: l, h => by
    have ih := sum_count_eq_length V l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx : x.1 < V := h x List.mem_cons_self
    have hsplit : (fun u => ((x :: l).filter (·.1 == u)).length)
        = (fun u => (l.filter (·.1 == u)).length + if x.1 = u then 1 else 0) := by
      funext u; by_cases hu : x.1 = u <;> simp [List.filter_cons, hu]
    rw [hsplit, List.sum_map_add, ih]
    have : ((List.range V).map (fun u => if x.1 = u then 1 else 0)).sum = 1 := by
      rw [sum_range_indicator]; simp [hx]
    simp [this]

lemma length_corners (F : List (ℕ × ℕ × ℕ)) : (corners F).length = 3 * F.length := by
  induction F with
  | nil => simp [corners]
  | cons f F ih =>
    simp only [corners, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

lemma mem_corners {F : List (ℕ × ℕ × ℕ)} {c : ℕ × ℕ × ℕ} (hc : c ∈ corners F) : ∃ f ∈ F, c.1 ∈ tri f := by
  simp only [corners, List.mem_flatMap] at hc
  obtain ⟨⟨a, b, d⟩, hf, hc⟩ := hc
  refine ⟨(a, b, d), hf, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> simp [tri]

lemma mem_verts_netOf {F : List (ℕ × ℕ × ℕ)} {u : ℕ} : u ∈ (netOf F).verts ↔ ∃ f ∈ F, u ∈ tri f := by
  simp [netOf, Net.verts, Net.σ, vertsOf]

/-- **The vertex count.** A successful gluing of caps with positive prescribed degrees, the bottom one with a
vertex, has vertex set `{0, …, V-1}` and `V = 2 + T + (A6 X + A6 Y)/6`, `T` the level of the placement. -/
theorem glue_verts {p q : ℕ} (hc : 0 < p + q) (X Y : Cap p q) (w : ℤ × ℤ) {V : ℕ} {F : List (ℕ × ℕ × ℕ)}
    (hX : ∀ k ∈ X.deg, 0 < k) (hY : ∀ k ∈ Y.deg, 0 < k) (hX0 : X.deg ≠ [])
    (h : glue X Y w = some (V, F)) :
    (netOf F).verts = Finset.range V ∧ (V : ℤ) = 2 + level p q w + (capA6 X + capA6 Y) / 6 := by
  have hg : 0 < Nat.gcd p q := by
    rcases Nat.eq_zero_or_pos p with hp | hp
    · subst hp; simp; omega
    · exact Nat.gcd_pos_of_pos_left _ hp
  simp only [glue] at h
  split_ifs at h with hT
  split at h
  · rename_i F0 F1 _ _
    split_ifs at h with hl hok
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp only [netOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne,
      ne_eq] at hok
    obtain ⟨⟨⟨⟨⟨h1, -⟩, -⟩, -⟩, h5⟩, -⟩ := hok
    set Fd := dedupAdj ((F0 ++ F1 ++ latFaces X Y w (level p q w)).mergeSort tleq) with hFd
    set n := nV X Y (level p q w) with hn
    have hlt : ∀ c ∈ corners Fd, c.1 < n := by
      intro c hc'
      obtain ⟨f, hf, hcf⟩ := mem_corners hc'
      have := h1 f hf
      simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hcf
      rcases hcf with h' | h' | h' <;> rw [h'] <;> omega
    have hsum := congrArg List.sum h5
    rw [sum_count_eq_length n _ hlt, length_corners] at hsum
    simp only [List.sum_append, List.sum_replicate, smul_eq_mul] at hsum
    have hSX : 0 < X.deg.sum := by
      obtain ⟨k, l, hkl⟩ := List.exists_cons_of_ne_nil hX0
      have := hX k (by simp [hkl])
      simp [hkl]; omega
    constructor
    · ext u
      rw [mem_verts_netOf, Finset.mem_range]
      constructor
      · rintro ⟨f, hf, hu⟩
        have := h1 f hf
        simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> omega
      · intro hu
        have hmem : ((corners Fd).filter (·.1 == u)).length ∈
            (X.deg ++ Y.deg ++ List.replicate (n - X.deg.length - Y.deg.length) 6) := by
          rw [← h5]; exact List.mem_map.mpr ⟨u, List.mem_range.mpr hu, rfl⟩
        have hpos : 0 < ((corners Fd).filter (·.1 == u)).length := by
          simp only [List.mem_append, List.mem_replicate] at hmem
          rcases hmem with (hm | hm) | ⟨-, hm⟩
          · exact hX _ hm
          · exact hY _ hm
          · omega
        obtain ⟨c, hc'⟩ := List.exists_mem_of_length_pos hpos
        rw [List.mem_filter, beq_iff_eq] at hc'
        obtain ⟨f, hf, hcf⟩ := mem_corners hc'.1
        exact ⟨f, hf, hc'.2 ▸ hcf⟩
    · have hd : ((Nat.gcd p q : ℕ) : ℤ) ∣ level p q w := by
        push_neg at hT; exact Int.dvd_of_emod_eq_zero hT.2
      push_neg at hT
      obtain ⟨k, hk⟩ := hd
      have hgz : (0 : ℤ) < (Nat.gcd p q : ℤ) := by exact_mod_cast hg
      have hk1 : 1 ≤ k := by
        by_contra hk1; push_neg at hk1
        have : (Nat.gcd p q : ℤ) * k ≤ 0 := by nlinarith
        omega
      have hdiv : level p q w / (Nat.gcd p q : ℤ) = k := by
        rw [hk]; exact Int.mul_ediv_cancel_left _ (ne_of_gt hgz)
      have hnV : (n : ℤ) = X.deg.length + Y.deg.length + (k - 1) * Nat.gcd p q := by
        have e : n = X.deg.length + Y.deg.length +
            (level p q w / (Nat.gcd p q : ℤ) - 1).toNat * Nat.gcd p q := rfl
        rw [e, hdiv]; push_cast; rw [Int.toNat_of_nonneg (by omega)]
      simp only [capA6]
      rw [hk]
      set G : ℤ := (Nat.gcd p q : ℤ) with hG
      have hlin : (k - 1) * G = G * k - G := by ring
      rw [hlin] at hnV
      have hge : X.deg.length + Y.deg.length ≤ n := by
        have : (0 : ℤ) ≤ G * k - G := by nlinarith
        omega
      have hFl : Fd.length = 2 * n - 4 := not_not.mp hl
      have hs := hsum
      rw [hFl] at hs
      have h3 : 3 ≤ n := by omega
      have hS : (X.deg.sum : ℤ) + Y.deg.sum = 6 * (X.deg.length + Y.deg.length) - 12 := by omega
      have h6 : ((X.deg.sum : ℤ) - 3 * G + ((Y.deg.sum : ℤ) - 3 * G)) / 6
          = X.deg.length + Y.deg.length - 2 - G := by
        rw [show (X.deg.sum : ℤ) - 3 * G + ((Y.deg.sum : ℤ) - 3 * G)
          = 6 * ((X.deg.length : ℤ) + Y.deg.length - 2 - G) by linarith]
        exact Int.mul_ediv_cancel_left _ (by norm_num)
      rw [h6]; linarith
  · simp at h

lemma capsOK_mem {a b : ℕ} {l : List (Cap a b)} (h : capsOK l = true) {X : Cap a b} (hX : X ∈ l) :
    (∀ k ∈ X.deg, 0 < k) ∧ X.deg ≠ [] := by
  simp only [capsOK, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq] at h
  exact ⟨(h X hX).2, (h X hX).1⟩

/-- the vertex count for listed caps: `l` is one of the twelve lists, which pass `capsOK` (`capsOK_all`) -/
theorem glueTS_verts {a b : ℕ} (hc : 0 < a + b) {l : List (Cap a b)} (hl : capsOK l = true) {X Y : Cap a b}
    (hX : X ∈ l) (hY : Y ∈ l) (T : ℕ) (s : ZMod (Nat.gcd a b)) {V : ℕ} {F : List (ℕ × ℕ × ℕ)}
    (h : glueTS X Y T s = some (V, F)) :
    (netOf F).verts = Finset.range V ∧ (V : ℤ) = 2 + level a b (wpos a b T s) + (capA6 X + capA6 Y) / 6 :=
  glue_verts hc X Y _ (capsOK_mem hl hX).1 (capsOK_mem hl hY).1 (capsOK_mem hl hX).2 h

end count

end Tetvol
