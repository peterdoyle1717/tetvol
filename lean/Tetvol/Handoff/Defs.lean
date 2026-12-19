import Tetvol.Glue
import Chambers.Tube.Faces

/-! # The end of a tube matches a cap (spec notes/lean-spec-L8-handoff.md §2, D2–D4)

`Z` is a tube of period `(a, b)` of a net `N`, `K₀` its closed piece at height 0. `CapAt Z K₀ X κ m`: the cap `X` of type
`(a, b)` is this end, its vertex `K i` being `κ i` and its lattice point `z` the point `z + m u` of the tube, `u = (a, b) / d`
the first lattice point on the end line. Faces are compared as rows of symbols, not by their images: at a folded end one
vertex has several lattice points, and `glue` reads only those strictly above the end line.

`EndMap`: the end of a tube of `N` and the end of a tube of `M`, with one period, carry one piece (the output asked of the
splice). `CapAt.pull`: a cap matched in `M` is matched in `N`. -/

namespace Tetvol.Handoff
open Chambers Chambers.Tube TetvolCore

/-- the period of type `(a, b)` -/
abbrev per (a b : ℕ) : ℤ × ℤ := ((a : ℤ), (b : ℤ))

/-- the first lattice point on the end line of height 0 -/
def unit (a b : ℕ) : ℤ × ℤ := (((a / Nat.gcd a b : ℕ) : ℤ), ((b / Nat.gcd a b : ℕ) : ℤ))

/-- the lattice triangle has a corner above the end line of height 0 and a corner on or below it -/
def Low (τ : ℤ × ℤ) (Δ : Bool × (ℤ × ℤ)) : Prop :=
  (∃ z ∈ [(Tube.corners Δ).1, (Tube.corners Δ).2.1, (Tube.corners Δ).2.2], 0 < height τ z) ∧
    ∃ z ∈ [(Tube.corners Δ).1, (Tube.corners Δ).2.1, (Tube.corners Δ).2.2], height τ z ≤ 0

/-- a corner of a triangle -/
def IsCorner (z : ℤ × ℤ) (Δ : Bool × (ℤ × ℤ)) : Prop :=
  z ∈ [(Tube.corners Δ).1, (Tube.corners Δ).2.1, (Tube.corners Δ).2.2]

/-- one row is a rotation of the other -/
def RotEq (r s : CV × CV × CV) : Prop := r = s ∨ r = (s.2.1, s.2.2, s.1) ∨ r = (s.2.2, s.1, s.2.1)

variable {n n' : ℕ} {N : Chambers.Net n} {M : Chambers.Net n'} {a b T T' : ℕ} {ε ε' : ℤ}

/-- the symbol of the corner `z` of a low triangle: `K i` for a vertex of the piece; for a point above the end line its
own reduced position; for a point on or beyond it whose image is on the open tube, the position of that image there,
of height less than `a + b` -/
def Sees (Z : NetTube N (per a b) T ε) (κ : ℕ → Fin n) (nK : ℕ) (m : ℤ) (z : ℤ × ℤ) : CV → Prop
  | .K i => i < nK ∧ height (per a b) z ≤ 0 ∧ Z.φ z = κ i
  | .L x y => ∃ z' : ℤ × ℤ, (x, y) = reduceMod a b (z' - m • unit a b) ∧ 0 < height (per a b) z' ∧
      (z' = z ∨ (height (per a b) z ≤ 0 ∧ height (per a b) z' < (a + b : ℕ) ∧ height (per a b) z' < T ∧ Z.φ z' = Z.φ z))

/-- the corners of the triangle `Δ` see the symbols of the row `r` -/
def SeesRow (Z : NetTube N (per a b) T ε) (κ : ℕ → Fin n) (nK : ℕ) (m : ℤ) (Δ : Bool × (ℤ × ℤ)) (r : CV × CV × CV) : Prop :=
  Sees Z κ nK m (Tube.corners Δ).1 r.1 ∧ Sees Z κ nK m (Tube.corners Δ).2.1 r.2.1 ∧ Sees Z κ nK m (Tube.corners Δ).2.2 r.2.2

/-- the triple is a face of the net with orientation `ε` -/
def IsFace (N : Chambers.Net n) (ε : ℤ) (x y z : Fin n) : Prop := ∃ f ∈ N.faces, faceMatch (x, y, z) f = ε

/-- **The end of height 0 of the tube `Z`, with closed piece `K₀`, matches the cap `X`.** -/
structure CapAt (Z : NetTube N (per a b) T ε) (K₀ : Finset (Fin n)) (X : Cap a b) (κ : ℕ → Fin n) (m : ℤ) : Prop where
  inj : ∀ i j, i < X.deg.length → j < X.deg.length → κ i = κ j → i = j
  image : ∀ v, v ∈ K₀ ↔ ∃ i < X.deg.length, κ i = v
  deg : ∀ i (h : i < X.deg.length), (linkOf N.faces (κ i)).length = X.deg[i]
  /-- every low triangle has a row -/
  low : ∀ Δ, Low (per a b) Δ → ∃ r ∈ X.faces, ∃ s, RotEq s r ∧ SeesRow Z κ X.deg.length m Δ s
  /-- every face inside the piece has a row -/
  inside : ∀ i j k, i < X.deg.length → j < X.deg.length → k < X.deg.length → IsFace N ε (κ i) (κ j) (κ k) →
    ∃ r ∈ X.faces, RotEq (.K i, .K j, .K k) r
  /-- every row is of one of these two kinds -/
  rows : ∀ r ∈ X.faces, (∃ Δ, Low (per a b) Δ ∧ ∃ s, RotEq s r ∧ SeesRow Z κ X.deg.length m Δ s) ∨
    ∃ i j k, r = (.K i, .K j, .K k) ∧ i < X.deg.length ∧ j < X.deg.length ∧ k < X.deg.length ∧ IsFace N ε (κ i) (κ j) (κ k)
  /-- the end points -/
  epts : ∀ z, height (per a b) z = 0 → ∃ i < X.deg.length, lookup X.epts (reduceMod a b z) = some i ∧
    Z.φ (z + m • unit a b) = κ i

/-- **One piece at the ends of two tubes**: `e` carries the closed piece `K₀` at height 0 of `Z` to the piece `K₀'` of `Z'` -/
structure EndMap (Z : NetTube N (per a b) T ε) (K₀ : Finset (Fin n)) (Z' : NetTube M (per a b) T' ε') (K₀' : Finset (Fin n'))
    (e : Fin n → Fin n') : Prop where
  inj : ∀ v ∈ K₀, ∀ w ∈ K₀, e v = e w → v = w
  image : ∀ v', v' ∈ K₀' ↔ ∃ v ∈ K₀, e v = v'
  deg : ∀ v ∈ K₀, (linkOf M.faces (e v)).length = (linkOf N.faces v).length
  piece : ∀ z Δ, Low (per a b) Δ → IsCorner z Δ → height (per a b) z ≤ 0 → (Z.φ z ∈ K₀ ↔ Z'.φ z ∈ K₀') ∧
    (Z.φ z ∈ K₀ → Z'.φ z = e (Z.φ z))
  folded : ∀ z Δ, Low (per a b) Δ → IsCorner z Δ → height (per a b) z ≤ 0 → ∀ z', 0 < height (per a b) z' →
    height (per a b) z' < T → height (per a b) z' < T' → (Z.φ z' = Z.φ z ↔ Z'.φ z' = Z'.φ z)
  faces : ∀ x ∈ K₀, ∀ y ∈ K₀, ∀ z ∈ K₀, IsFace N ε x y z ↔ IsFace M ε' (e x) (e y) (e z)

/-! ## A cap matched in `M` is matched in `N` -/

lemma height_unit (a b : ℕ) (m : ℤ) : height (per a b) (m • unit a b) = 0 := by
  have h1 : ((a / Nat.gcd a b : ℕ) : ℤ) * (Nat.gcd a b : ℕ) = a := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have h2 : ((b / Nat.gcd a b : ℕ) : ℤ) * (Nat.gcd a b : ℕ) = b := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  simp only [height, unit, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination (-(m * ((a / Nat.gcd a b : ℕ) : ℤ))) * h2 + (m * ((b / Nat.gcd a b : ℕ) : ℤ)) * h1

lemma height_add_unit (a b : ℕ) (m : ℤ) (z : ℤ × ℤ) : height (per a b) (z + m • unit a b) = height (per a b) z := by
  have := height_unit a b m
  simp only [height, Prod.fst_add, Prod.snd_add] at this ⊢
  linarith

/-- every lattice point of height 0 is a corner of a low triangle -/
lemma exists_low (hab : 0 < a + b) {z : ℤ × ℤ} (hz : height (per a b) z = 0) : ∃ Δ, Low (per a b) Δ ∧ IsCorner z Δ := by
  obtain ⟨x, y⟩ := z
  refine ⟨(false, (x, y - 1)), ⟨⟨(x + 1, y - 1), by simp [Tube.corners], ?_⟩, (x, y), by simp [Tube.corners], hz.le⟩, by
    simp [IsCorner, Tube.corners]⟩
  simp only [height] at hz ⊢
  have : (0 : ℤ) < (a : ℤ) + b := by exact_mod_cast hab
  linarith

theorem CapAt.pull {Z : NetTube N (per a b) T ε} {K₀ : Finset (Fin n)} {Z' : NetTube M (per a b) T' ε'} {K₀' : Finset (Fin n')}
    {e : Fin n → Fin n'} {X : Cap a b} {κ' : ℕ → Fin n'} {m : ℤ} (hab : 0 < a + b) (hT : a + b ≤ T)
    (hE : EndMap Z K₀ Z' K₀' e) (h : CapAt Z' K₀' X κ' m) : ∃ κ, CapAt Z K₀ X κ m := by
  classical
  haveI : Nonempty (Fin n) := ⟨Z.φ 0⟩
  have ex : ∀ i, i < X.deg.length → ∃ v ∈ K₀, e v = κ' i := fun i hi => (hE.image _).mp ((h.image _).mpr ⟨i, hi, rfl⟩)
  choose! κ hκ using ex
  -- the symbols seen in `M` are seen in `N`
  have key : ∀ z Δ, Low (per a b) Δ → IsCorner z Δ → ∀ s, Sees Z' κ' X.deg.length m z s → Sees Z κ X.deg.length m z s := by
    intro z Δ hΔ hz s hs
    cases s with
    | K i =>
      obtain ⟨hi, h0, he⟩ := hs
      have h1 := hE.piece z Δ hΔ hz h0
      have h2 : Z.φ z ∈ K₀ := h1.1.mpr ((h.image _).mpr ⟨i, hi, he.symm⟩)
      exact ⟨hi, h0, hE.inj _ h2 _ (hκ i hi).1 (by rw [← h1.2 h2, he, (hκ i hi).2])⟩
    | L x y =>
      obtain ⟨z', h1, h2, h3⟩ := hs
      refine ⟨z', h1, h2, h3.imp id fun ⟨h0, hc, hT', he⟩ => ?_⟩
      have hT2 : height (per a b) z' < T := lt_of_lt_of_le hc (by exact_mod_cast hT)
      exact ⟨h0, hc, hT2, (hE.folded z Δ hΔ hz h0 z' h2 hT2 hT').mpr he⟩
  have keyRow : ∀ Δ, Low (per a b) Δ → ∀ s, SeesRow Z' κ' X.deg.length m Δ s → SeesRow Z κ X.deg.length m Δ s :=
    fun Δ hΔ s hs => ⟨key _ Δ hΔ (by simp [IsCorner]) _ hs.1, key _ Δ hΔ (by simp [IsCorner]) _ hs.2.1,
      key _ Δ hΔ (by simp [IsCorner]) _ hs.2.2⟩
  have hface : ∀ i j k, i < X.deg.length → j < X.deg.length → k < X.deg.length →
      (IsFace N ε (κ i) (κ j) (κ k) ↔ IsFace M ε' (κ' i) (κ' j) (κ' k)) := fun i j k hi hj hk => by
    rw [hE.faces _ (hκ i hi).1 _ (hκ j hj).1 _ (hκ k hk).1, (hκ i hi).2, (hκ j hj).2, (hκ k hk).2]
  refine ⟨κ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i j hi hj hij => h.inj i j hi hj (by rw [← (hκ i hi).2, ← (hκ j hj).2, hij])
  · refine fun v => ⟨fun hv => ?_, fun ⟨i, hi, hv⟩ => hv ▸ (hκ i hi).1⟩
    obtain ⟨i, hi, he⟩ := (h.image _).mp ((hE.image _).mpr ⟨v, hv, rfl⟩)
    exact ⟨i, hi, hE.inj _ (hκ i hi).1 _ hv (by rw [(hκ i hi).2, he])⟩
  · intro i hi
    rw [← h.deg i hi, ← (hκ i hi).2, hE.deg _ (hκ i hi).1]
  · intro Δ hΔ
    obtain ⟨r, hr, s, hrs, hs⟩ := h.low Δ hΔ
    exact ⟨r, hr, s, hrs, keyRow Δ hΔ s hs⟩
  · exact fun i j k hi hj hk hf => h.inside i j k hi hj hk ((hface i j k hi hj hk).mp hf)
  · intro r hr
    rcases h.rows r hr with ⟨Δ, hΔ, s, hrs, hs⟩ | ⟨i, j, k, hr', hi, hj, hk, hf⟩
    · exact .inl ⟨Δ, hΔ, s, hrs, keyRow Δ hΔ s hs⟩
    · exact .inr ⟨i, j, k, hr', hi, hj, hk, (hface i j k hi hj hk).mpr hf⟩
  · intro z hz
    obtain ⟨i, hi, hl, he⟩ := h.epts z hz
    have h0 : height (per a b) (z + m • unit a b) = 0 := (height_add_unit a b m z).trans hz
    obtain ⟨Δ, hΔ, hc⟩ := exists_low hab h0
    exact ⟨i, hi, hl, (key _ Δ hΔ hc (.K i) ⟨hi, h0.le, he⟩).2.2⟩

end Tetvol.Handoff
