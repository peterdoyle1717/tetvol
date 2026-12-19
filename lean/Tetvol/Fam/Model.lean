import Tetvol.T60Half
import Tetvol.T60Step

/-!
# The explicit tubes of the terminal families (spec notes/lean-spec-families.md, Lemma 1)

Types (5,1), (4,2), (3,3), (5,0) have one terminal cap each. `Ty` records the type: `d = gcd`, `(p, q) = d (A, B)`,
the ring `hh z = B x − A y` and the place `lam z = lx x + ly y` (mod `d`) of a lattice point, and the labels `K` of the
cap's vertices. A point of ring `h` and place `j` has the label `ix h j = 30 + d h + (j mod d)`. `ML X t` is the list of
the faces of the tube of `t` rings: the cap's faces `BC`, the bands, and the cap's faces reflected (`refl t`, the half turn
on labels). `exists_relabel`: the raw gluing of the cap with itself at length `d t` is the tube `cF (ML X t)`, relabelled.
-/

namespace Tetvol.Fam
open Taut TetvolCore Tetvol

structure Ty where
  d : ℕ
  A : ℕ
  B : ℕ
  lx : ℤ
  ly : ℤ
  K : List ℕ
  x0 : ℤ
  y0 : ℤ

/-- add `e` to the place on every ring; the label 25 (the pole of type (5,0)) is fixed -/
def rotL (d e i : ℕ) : ℕ := if i = 25 then 25 else i / d * d + (i % d + e) % d

namespace Ty
variable (D : Ty)

def s0 : ℕ := D.A + D.B
def ix (h j : ℤ) : ℕ := (30 + D.d * h + j % D.d).toNat
def hh (z : ℤ × ℤ) : ℤ := D.B * z.1 - D.A * z.2
def lam (z : ℤ × ℤ) : ℤ := D.lx * z.1 + D.ly * z.2
def ixz (z : ℤ × ℤ) : ℕ := D.ix (D.hh z) (D.lam z)

/-- the label of a vertex of a cap face -/
def place : CV → ℕ
  | .K i => D.K.getD i 0
  | .L x y => D.ixz (x, y)

/-- the half turn on labels -/
def refl (t i : ℕ) : ℕ := D.d * t + D.d - 1 + 60 - i

/-- the cap's faces on labels -/
def BC {p q : ℕ} (X : Cap p q) : List (ℕ × ℕ × ℕ) := X.faces.map (map3' D.place)

/-- the faces of the band with lowest ring `m` -/
def band (m : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range D.d).flatMap fun (j : ℕ) =>
    [(D.ix (m + D.A) j, D.ix (m + D.A + D.B) (j + D.lx), D.ix m (j + D.ly)),
     (D.ix (m + D.A + D.B) (j + D.lx), D.ix (m + D.B) (j + D.lx + D.ly), D.ix m (j + D.ly))]

/-- the faces of the tube of `t` rings -/
def ML {p q : ℕ} (X : Cap p q) (t : ℕ) : List (ℕ × ℕ × ℕ) :=
  D.BC X ++ (List.range (t - D.s0 - 1)).flatMap (fun m => D.band (m + 1)) ++ (D.BC X).map (map3' (D.refl t))

/-- the same cyclic faces, as lists -/
def cycSub (L L' : List (ℕ × ℕ × ℕ)) : Bool := L.all fun u => L'.any fun v => u = v ∨ u = rot1 v ∨ u = rot2 v

structure OK {p q : ℕ} (X : Cap p q) : Prop where
  hd : 0 < D.d
  h30 : 30 % D.d = 0
  hp : p = D.d * D.A
  hq : q = D.d * D.B
  hg : Nat.gcd p q = D.d
  hc : 0 < p + q
  hb : D.B * D.x0 - D.A * D.y0 = 1
  hl : (D.lx * D.A + D.ly * D.B - 1) % D.d = 0
  hu : level p q (unitLevel p q) = (Nat.gcd p q : ℤ)
  hF2 : F2 X
  hKlen : D.K.length = X.deg.length
  hKnd : D.K.Nodup
  hKlt : ∀ k ∈ D.K, k < 30 + D.d
  hRnd : ∀ e < D.d, (D.K.map (rotL D.d e)).Nodup
  hRlt : ∀ e < D.d, ∀ k ∈ D.K, rotL D.d e k < 30 + D.d
  hept : ∀ e ∈ X.epts, D.hh e.1 = 0 ∧ D.K.getD e.2 0 = D.ixz e.1
  hrot : ∀ e < D.d, cycSub ((D.BC X).map (map3' (rotL D.d e))) (D.BC X) = true ∧
    cycSub (D.BC X) ((D.BC X).map (map3' (rotL D.d e))) = true

variable {D} {p q : ℕ} {X : Cap p q}

lemma ix_congr {h a b : ℤ} (hab : a % D.d = b % D.d) : D.ix h a = D.ix h b := by simp only [ix, hab]

namespace OK
variable (H : D.OK X)
include H

lemma dz : (0 : ℤ) < D.d := by exact_mod_cast H.hd

lemma level_eq (z : ℤ × ℤ) : level p q z = D.d * D.hh z := by
  simp only [level, hh, H.hp, H.hq]; push_cast; ring

lemma ix_val {h j : ℤ} (hh0 : 0 ≤ h) : ((D.ix h j : ℕ) : ℤ) = 30 + D.d * h + j % D.d := by
  have h1 := Int.emod_nonneg j (ne_of_gt H.dz)
  have h2 : 0 ≤ (D.d : ℤ) * h := mul_nonneg H.dz.le hh0
  rw [ix, Int.toNat_of_nonneg (by omega)]

lemma lam_dvd : (D.d : ℤ) ∣ D.lx * D.A + D.ly * D.B - 1 := Int.dvd_of_emod_eq_zero H.hl

lemma hh_shift (z : ℤ × ℤ) (k : ℤ) : D.hh (z.1 + k * D.A, z.2 + k * D.B) = D.hh z := by simp only [hh]; ring

lemma lam_shift (z : ℤ × ℤ) (k : ℤ) : D.lam (z.1 + k * D.A, z.2 + k * D.B) % D.d = (D.lam z + k) % D.d := by
  obtain ⟨c, hc⟩ := H.lam_dvd
  refine Int.ModEq.symm (Int.modEq_iff_dvd.2 ⟨k * c, ?_⟩)
  simp only [lam]; linear_combination k * hc

lemma reduceMod_eq (z : ℤ × ℤ) : reduceMod p q z =
    (z.1 + (-((z.1 + z.2) / ((p : ℤ) + q) * D.d)) * D.A, z.2 + (-((z.1 + z.2) / ((p : ℤ) + q) * D.d)) * D.B) := by
  have hp := H.hp
  have hq := H.hq
  simp only [reduceMod]
  set k := (z.1 + z.2) / ((p : ℤ) + q)
  rw [hp, hq]; push_cast; ext <;> simp only <;> ring

lemma hh_reduce (z : ℤ × ℤ) : D.hh (reduceMod p q z) = D.hh z := by rw [H.reduceMod_eq, H.hh_shift]

lemma ixz_reduce (z : ℤ × ℤ) : D.ixz (reduceMod p q z) = D.ixz z := by
  unfold ixz
  rw [H.hh_reduce]
  refine ix_congr ?_
  rw [H.reduceMod_eq, H.lam_shift, ← sub_eq_add_neg, Int.sub_mul_emod_self_right]

/-- the half turn, followed by a turn of the rings, on labels -/
lemma refl_rot {w z : ℤ × ℤ} {t e : ℕ} (hw : D.hh w = t) (he : (e : ℤ) = D.d - 1 - D.lam w % D.d)
    (h0 : 0 ≤ D.hh z) (h1 : D.hh z ≤ t) :
    D.refl t (rotL D.d e (D.ixz z)) = D.ixz (w.1 - z.1, w.2 - z.2) := by
  have hd := H.dz
  have eh : D.hh (w.1 - z.1, w.2 - z.2) = t - D.hh z := by rw [← hw]; simp only [hh]; ring
  have el : D.lam (w.1 - z.1, w.2 - z.2) = D.lam w - D.lam z := by simp only [lam]; ring
  have v1 := H.ix_val (h := D.hh z) (j := D.lam z) h0
  have v2 := H.ix_val (h := (t : ℤ) - D.hh z) (j := D.lam w - D.lam z) (by omega)
  have j0 := Int.emod_nonneg (D.lam z) (ne_of_gt hd)
  have j1 := Int.emod_lt_of_pos (D.lam z) hd
  have m0 : 0 ≤ (D.d : ℤ) * D.hh z := mul_nonneg hd.le h0
  have m1 : (D.d : ℤ) * D.hh z ≤ D.d * t := mul_le_mul_of_nonneg_left h1 hd.le
  obtain ⟨c, hc⟩ : D.d ∣ 30 := Nat.dvd_of_mod_eq_zero H.h30
  -- the turned label
  have hr : ((rotL D.d e (D.ixz z) : ℕ) : ℤ) = 30 + D.d * D.hh z + (D.lam z + e) % D.d := by
    have h25 : D.ixz z ≠ 25 := by unfold ixz; omega
    rw [rotL, if_neg h25]
    push_cast
    have e1 : ((D.ixz z : ℕ) : ℤ) = D.lam z % D.d + D.d * (c + D.hh z) := by
      unfold ixz; rw [v1]; have : (30 : ℤ) = D.d * c := by exact_mod_cast hc
      rw [this]; ring
    rw [e1, Int.add_mul_ediv_left _ _ (ne_of_gt hd), Int.ediv_eq_zero_of_lt j0 j1, Int.add_mul_emod_self_left,
      Int.emod_emod, Int.emod_add_emod]
    have : (30 : ℤ) = D.d * c := by exact_mod_cast hc
    rw [this]; ring
  -- the place of the half turn
  have hm : (D.lam w - D.lam z) % D.d = D.d - 1 - (D.lam z + e) % D.d := by
    have a0 := Int.emod_nonneg (D.lam z + e) (ne_of_gt hd)
    have a1 := Int.emod_lt_of_pos (D.lam z + e) hd
    have q1 := Int.emod_add_mul_ediv (D.lam z + e) D.d
    have q2 := Int.emod_add_mul_ediv (D.lam w) D.d
    have : D.lam w - D.lam z = (D.d - 1 - (D.lam z + e) % D.d) +
        D.d * (D.lam w / D.d - (D.lam z + e) / D.d) := by
      rw [mul_sub]; omega
    rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  have a0 := Int.emod_nonneg (D.lam z + e) (ne_of_gt hd)
  have a1 := Int.emod_lt_of_pos (D.lam z + e) hd
  have hgoal : ((D.ixz (w.1 - z.1, w.2 - z.2) : ℕ) : ℤ) = 30 + D.d * (t - D.hh z) + (D.lam w - D.lam z) % D.d := by
    unfold ixz; rw [eh, el, v2]
  rw [hm, mul_sub] at hgoal
  have hdt : ((D.d * t : ℕ) : ℤ) = D.d * t := by push_cast; ring
  have hd1 := H.hd
  unfold refl
  omega

/-! ### The labels of the symbolic vertices -/

omit H in
/-- the label of a symbolic vertex in the tube of `t` rings with twist `e` -/
def _root_.Tetvol.Fam.Ty.pi (D : Ty) (t e : ℕ) : SV → ℕ
  | .B k => D.K.getD k 0
  | .L x y => D.ixz (x, y)
  | .U k => D.refl t (rotL D.d e (D.K.getD k 0))

omit H in
lemma pi_lv (H : D.OK X) (t e : ℕ) (z : ℤ × ℤ) : D.pi t e (lv p q z) = D.ixz z := by
  simp only [lv, Ty.pi]; exact H.ixz_reduce z

lemma lookup_ept {z : ℤ × ℤ} {k : ℕ} (h : lookup X.epts (reduceMod p q z) = some k) :
    D.hh z = 0 ∧ D.K.getD k 0 = D.ixz z := by
  simp only [lookup, Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  have h1 := List.find?_some he
  have h2 := H.hept e (List.mem_of_find?_eq_some he)
  rw [beq_iff_eq] at h1
  rw [h1, H.hh_reduce, H.ixz_reduce] at h2
  exact h2

lemma pi_atvS {w : ℤ × ℤ} {t e : ℕ} (hw : D.hh w = t) (he : (e : ℤ) = D.d - 1 - D.lam w % D.d) {z : ℤ × ℤ} {u : SV}
    (h : atvS X X w (level p q w) z = some u) : D.pi t e u = D.ixz z := by
  simp only [atvS] at h
  split_ifs at h with h1 h2 h3
  · obtain rfl := (Option.some.inj h).symm
    exact H.ixz_reduce z
  · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (H.lookup_ept hk).2
  · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨e0, e1⟩ := H.lookup_ept hk
    simp only [Ty.pi]
    rw [e1, H.refl_rot hw he (by rw [e0]) (by rw [e0]; omega)]
    simp only [sub_sub_cancel]
    exact H.ixz_reduce z

lemma pi_v0S {w : ℤ × ℤ} {t e : ℕ} (hw : D.hh w = t) (he : (e : ℤ) = D.d - 1 - D.lam w % D.d) {x : CV} {u : SV}
    (h : v0S X X w (level p q w) x = some u) : D.pi t e u = D.place x := by
  cases x with
  | K i => obtain rfl := (Option.some.inj h).symm; rfl
  | L x y => exact H.pi_atvS hw he h

lemma pi_v1S {w : ℤ × ℤ} {t e : ℕ} (hw : D.hh w = t) (ht : D.s0 ≤ t) (he : (e : ℤ) = D.d - 1 - D.lam w % D.d) {x : CV}
    (hx : OkCV X x) {u : SV} (h : v1S X X w (level p q w) x = some u) :
    D.pi t e u = D.refl t (rotL D.d e (D.place x)) := by
  cases x with
  | K i => obtain rfl := (Option.some.inj h).symm; rfl
  | L x y =>
    have hd := H.dz
    obtain ⟨h0, h1, -⟩ := hx
    rw [H.level_eq] at h0 h1
    have h0' : 0 ≤ D.hh (x, y) := by by_contra hn; nlinarith
    have h1' : D.hh (x, y) ≤ t := by
      have e1 : (p : ℤ) + q = D.d * (D.s0 : ℕ) := by rw [s0]; have := H.hp; have := H.hq; subst p q; push_cast; ring
      rw [e1] at h1
      have := le_of_mul_le_mul_left h1 hd
      omega
    simp only [v1S] at h
    rw [H.pi_atvS hw he h, place, H.refl_rot hw he h0' h1']

/-! ### Injectivity -/

lemma K_mem {k : ℕ} (hk : k < X.deg.length) : D.K.getD k 0 ∈ D.K := by
  rw [← H.hKlen] at hk
  rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk

lemma K_inj {f : ℕ → ℕ} (hf : (D.K.map f).Nodup) {k l : ℕ} (hk : k < X.deg.length) (hl : l < X.deg.length)
    (h : f (D.K.getD k 0) = f (D.K.getD l 0)) : k = l := by
  rw [← H.hKlen] at hk hl
  rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hl] at h
  have hk' : k < (D.K.map f).length := by simpa using hk
  have hl' : l < (D.K.map f).length := by simpa using hl
  refine (List.Nodup.getElem_inj_iff hf (hi := hk') (hj := hl')).1 ?_
  simpa using h

lemma ixz_inj {z z' : ℤ × ℤ} (hz : Red p q z) (hz' : Red p q z') (h0 : 0 ≤ D.hh z) (h0' : 0 ≤ D.hh z')
    (h : D.ixz z = D.ixz z') : z = z' := by
  have hd := H.dz
  have v := H.ix_val (j := D.lam z) h0
  have v' := H.ix_val (j := D.lam z') h0'
  have hv : ((D.ixz z : ℕ) : ℤ) = D.ixz z' := by rw [h]
  unfold ixz at hv
  rw [v, v'] at hv
  have a0 := Int.emod_nonneg (D.lam z) (ne_of_gt hd)
  have a1 := Int.emod_lt_of_pos (D.lam z) hd
  have b0 := Int.emod_nonneg (D.lam z') (ne_of_gt hd)
  have b1 := Int.emod_lt_of_pos (D.lam z') hd
  have hhe : D.hh z = D.hh z' := by
    rcases lt_trichotomy (D.hh z) (D.hh z') with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  have hle : D.lam z % D.d = D.lam z' % D.d := by rw [hhe] at hv; omega
  have hb := H.hb
  -- z = z' + n (A, B)
  obtain ⟨n, h1, h2⟩ : ∃ n : ℤ, z.1 = z'.1 + n * D.A ∧ z.2 = z'.2 + n * D.B := by
    simp only [hh] at hhe
    refine ⟨(z.2 - z'.2) * D.x0 - (z.1 - z'.1) * D.y0, ?_, ?_⟩
    · linear_combination (-(z.1 - z'.1)) * hb + D.x0 * hhe
    · linear_combination (-(z.2 - z'.2)) * hb + D.y0 * hhe
  have hzz : z = (z'.1 + n * D.A, z'.2 + n * D.B) := by ext <;> simp [h1, h2]
  rw [hzz, H.lam_shift] at hle
  have hdn : (D.d : ℤ) ∣ n := by
    have := Int.emod_emod_of_dvd (D.lam z' + n) (dvd_refl (D.d : ℤ))
    have h3 := (Int.emod_emod_of_dvd (D.lam z' + n) (dvd_refl (D.d : ℤ)))
    have h4 : (D.lam z' + n) ≡ D.lam z' [ZMOD D.d] := hle
    have h5 := (Int.modEq_iff_dvd.1 h4.symm)
    simpa using h5
  obtain ⟨m, hm⟩ := hdn
  have hp := H.hp
  have hq := H.hq
  have hpq : z.1 + z.2 = z'.1 + z'.2 + m * ((p : ℤ) + q) := by rw [h1, h2, hm, hp, hq]; push_cast; ring
  have hcz : (0 : ℤ) < (p : ℤ) + q := by exact_mod_cast H.hc
  obtain ⟨r0, r1⟩ := hz
  obtain ⟨r0', r1'⟩ := hz'
  have hm0 : m = 0 := by
    rcases lt_trichotomy m 0 with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  rw [hm, hm0] at h1 h2
  ext <;> simp [h1, h2]

/-- **The labels are injective on the vertices of a gluing.** -/
lemma pi_injOn {t e : ℕ} (ht : 0 < t) (he : e < D.d) :
    Set.InjOn (D.pi t e) {u | InDom p q X.deg.length X.deg.length ((D.d * t : ℕ) : ℤ) u} := by
  have hd := H.dz
  have hd1 := H.hd
  -- where the labels lie
  have rB : ∀ k < X.deg.length, D.pi t e (.B k) < 30 + D.d := fun k hk => H.hKlt _ (H.K_mem hk)
  have rR : ∀ k < X.deg.length, rotL D.d e (D.K.getD k 0) < 30 + D.d := fun k hk => H.hRlt e he _ (H.K_mem hk)
  have hdt : D.d ≤ D.d * t := Nat.le_mul_of_pos_right _ ht
  have rU : ∀ k < X.deg.length, 30 + D.d * t ≤ D.pi t e (.U k) := fun k hk => by
    have := rR k hk
    simp only [Ty.pi, Ty.refl]; omega
  have rL : ∀ z : ℤ × ℤ, 0 < level p q z → level p q z < ((D.d * t : ℕ) : ℤ) →
      30 + D.d ≤ D.ixz z ∧ D.ixz z < 30 + D.d * t ∧ 0 ≤ D.hh z := by
    intro z h0 h1
    rw [H.level_eq] at h0 h1
    have h0' : 0 < D.hh z := by by_contra hn; nlinarith
    have h1' : D.hh z < t := by push_cast at h1; exact lt_of_mul_lt_mul_left h1 hd.le
    have v := H.ix_val (j := D.lam z) h0'.le
    have a0 := Int.emod_nonneg (D.lam z) (ne_of_gt hd)
    have a1 := Int.emod_lt_of_pos (D.lam z) hd
    have m1 : (D.d : ℤ) * 1 ≤ D.d * D.hh z := mul_le_mul_of_nonneg_left (by omega) hd.le
    have m2 : (D.d : ℤ) * (D.hh z + 1) ≤ D.d * t := mul_le_mul_of_nonneg_left (by omega) hd.le
    rw [mul_add] at m2
    have e1 : ((D.d * t : ℕ) : ℤ) = D.d * t := by push_cast; ring
    unfold ixz
    refine ⟨?_, ?_, h0'.le⟩ <;> omega
  rintro u hu v hv huv
  simp only [Set.mem_setOf_eq] at hu hv
  rcases u with i | i | ⟨x, y⟩ <;> rcases v with j | j | ⟨x', y'⟩ <;> simp only [InDom] at hu hv
  · congr 1
    refine H.K_inj (f := id) (by simpa using H.hKnd) hu hv huv
  · have := rB i hu; have := rU j hv; omega
  · have h1 := rB i hu; obtain ⟨h2, -⟩ := rL _ hv.2.1 hv.2.2; rw [huv] at h1; simp only [Ty.pi] at h1; omega
  · have := rB j hv; have := rU i hu; omega
  · congr 1
    have h1 := rR i hu
    have h2 := rR j hv
    refine H.K_inj (H.hRnd e he) hu hv ?_
    simp only [Ty.pi, Ty.refl] at huv; omega
  · have h1 := rU i hu; obtain ⟨-, h2, -⟩ := rL _ hv.2.1 hv.2.2; rw [huv] at h1; simp only [Ty.pi] at h1; omega
  · have h1 := rB j hv; obtain ⟨h2, -⟩ := rL _ hu.2.1 hu.2.2; rw [← huv] at h1; simp only [Ty.pi] at h1; omega
  · have h1 := rU j hv; obtain ⟨-, h2, -⟩ := rL _ hu.2.1 hu.2.2; rw [← huv] at h1; simp only [Ty.pi] at h1; omega
  · have h := H.ixz_inj hu.1 hv.1 (rL _ hu.2.1 hu.2.2).2.2 (rL _ hv.2.1 hv.2.2).2.2 huv
    simp only [Prod.mk.injEq] at h
    rw [h.1, h.2]

/-! ### The band -/

lemma ixz_eq (z : ℤ × ℤ) (a b : ℤ) (j : ℕ) (hj : (j : ℤ) % D.d = D.lam z % D.d) :
    D.ixz (z.1 + a, z.2 + b) = D.ix (D.hh z + D.B * a - D.A * b) (j + D.lx * a + D.ly * b) := by
  unfold ixz
  have e1 : D.hh (z.1 + a, z.2 + b) = D.hh z + D.B * a - D.A * b := by simp only [hh]; ring
  rw [e1]
  refine ix_congr ?_
  have e2 : D.lam (z.1 + a, z.2 + b) = D.lam z + (D.lx * a + D.ly * b) := by simp only [lam]; ring
  rw [e2, add_assoc, Int.add_emod, ← hj, ← Int.add_emod]

omit H in
/-- the labels of a lattice triangle -/
lemma map_lvT (H : D.OK X) (t e : ℕ) (sh : Bool) (z : ℤ × ℤ) : map3' (D.pi t e) (lvT p q (triSh sh z)) =
    (D.ixz (triSh sh z).1, D.ixz (triSh sh z).2.1, D.ixz (triSh sh z).2.2) := by
  simp only [map3', lvT, H.pi_lv]

lemma tri_label (sh : Bool) (z : ℤ × ℤ) (m : ℕ) (hm : D.hh z = m + D.A) (j : ℕ) (hj : (j : ℤ) % D.d = D.lam z % D.d) :
    (D.ixz (triSh sh z).1, D.ixz (triSh sh z).2.1, D.ixz (triSh sh z).2.2) =
      if sh then (D.ix (m + D.A + D.B) (j + D.lx), D.ix (m + D.B) (j + D.lx + D.ly), D.ix m (j + D.ly))
      else (D.ix (m + D.A) j, D.ix (m + D.A + D.B) (j + D.lx), D.ix m (j + D.ly)) := by
  have e00 := H.ixz_eq z 0 0 j hj
  have e10 := H.ixz_eq z 1 0 j hj
  have e01 := H.ixz_eq z 0 1 j hj
  have e11 := H.ixz_eq z 1 1 j hj
  simp only [mul_one, mul_zero, add_zero, sub_zero, hm] at e00 e10 e01 e11
  rw [show (m : ℤ) + D.A - D.A = m by ring] at e01
  rw [show (m : ℤ) + D.A + D.B - D.A = m + D.B by ring] at e11
  cases sh <;> simp only [triSh, tri0, tri1, Bool.false_eq_true, ↓reduceIte, e00, e10, e01, e11]

lemma levP_iff (sh : Bool) (z : ℤ × ℤ) (t : ℕ) :
    levP p q (latPred ((D.d * t : ℕ) : ℤ)) (triSh sh z) = true ↔ 1 ≤ D.hh z - D.A ∧ D.hh z + D.B < t := by
  have hd := H.dz
  have key : ∀ h : ℤ, (0 < (D.d : ℤ) * h ↔ 0 < h) ∧ ((D.d : ℤ) * h < ((D.d * t : ℕ) : ℤ) ↔ h < t) := fun h => by
    push_cast
    exact ⟨by constructor <;> intro _ <;> nlinarith, mul_lt_mul_iff_right₀ hd⟩
  have hA : (0 : ℤ) ≤ D.A := by positivity
  have hB : (0 : ℤ) ≤ D.B := by positivity
  have e10 : D.hh (z.1 + 1, z.2) = D.hh z + D.B := by simp only [hh]; ring
  have e01 : D.hh (z.1, z.2 + 1) = D.hh z - D.A := by simp only [hh]; ring
  have e11 : D.hh (z.1 + 1, z.2 + 1) = D.hh z + D.B - D.A := by simp only [hh]; ring
  have e00 : D.hh (z.1, z.2) = D.hh z := rfl
  cases sh <;>
    simp only [levP, latPred, triSh, tri0, tri1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      H.level_eq, key, e10, e01, e11, e00] <;> omega

/-- the band faces on labels -/
lemma mem_latS_iff {t : ℕ} (e : ℕ) (f : ℕ × ℕ × ℕ) :
    (∃ u ∈ latS p q ((D.d * t : ℕ) : ℤ), map3' (D.pi t e) u = f) ↔
      f ∈ (List.range (t - D.s0 - 1)).flatMap (fun m => D.band (m + 1)) := by
  have hd := H.dz
  simp only [List.mem_flatMap, List.mem_range, band, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨z, sh, hl, rfl⟩ := (mem_latS H.hc u).1 hu
    obtain ⟨h1, h2⟩ := (H.levP_iff sh z t).1 hl
    have j0 := Int.emod_nonneg (D.lam z) (ne_of_gt hd)
    have j1 := Int.emod_lt_of_pos (D.lam z) hd
    refine ⟨(D.hh z - D.A - 1).toNat, by simp only [s0]; omega, (D.lam z % D.d).toNat, by omega, ?_⟩
    rw [H.map_lvT, H.tri_label sh z ((D.hh z - D.A - 1).toNat + 1) (by omega) (D.lam z % D.d).toNat
      (by rw [Int.toNat_of_nonneg j0, Int.emod_emod])]
    cases sh <;> simp
  · rintro ⟨m, hm, j, hj, hf⟩
    -- a point of ring m + 1 + A and place j
    set z0 : ℤ × ℤ := ((m + 1 + D.A) * D.x0, (m + 1 + D.A) * D.y0)
    set z : ℤ × ℤ := (z0.1 + (j - D.lam z0) * D.A, z0.2 + (j - D.lam z0) * D.B)
    have hz : D.hh z = ((m + 1 : ℕ) : ℤ) + D.A := by
      rw [H.hh_shift]; simp only [z0, hh]; push_cast; linear_combination (m + 1 + D.A : ℤ) * H.hb
    have hlz : (j : ℤ) % D.d = D.lam z % D.d := by rw [H.lam_shift]; congr 1; ring
    have hl : ∀ sh, levP p q (latPred ((D.d * t : ℕ) : ℤ)) (triSh sh z) = true := fun sh =>
      (H.levP_iff sh z t).2 ⟨by rw [hz]; push_cast; omega, by rw [hz]; simp only [s0] at hm; push_cast; omega⟩
    rcases hf with rfl | rfl
    · refine ⟨_, (mem_latS H.hc _).2 ⟨z, false, hl false, rfl⟩, ?_⟩
      rw [H.map_lvT, H.tri_label false z (m + 1) hz j hlz]; simp
    · refine ⟨_, (mem_latS H.hc _).2 ⟨z, true, hl true, rfl⟩, ?_⟩
      rw [H.map_lvT, H.tri_label true z (m + 1) hz j hlz]; simp

/-! ### The gluing is the tube -/

omit H in
lemma mapM_map_eq {α β γ : Type} {f : α → Option β} {g : β → γ} {h : α → γ} :
    ∀ {l : List α} {m : List β}, l.mapM f = some m → (∀ x ∈ l, ∀ u, f x = some u → g u = h x) → m.map g = l.map h
  | [], m, hm, _ => by
    have h' : ([] : List β) = m := Option.some.inj hm
    subst h'; rfl
  | x :: l, m, hm, hfg => by
    simp only [List.mapM_cons] at hm
    rcases hx : f x with _ | b <;> rw [hx] at hm
    · simp at hm
    · rcases hl : l.mapM f with _ | m' <;> rw [hl] at hm
      · simp at hm
      · have h' : b :: m' = m := Option.some.inj hm
        subst h'
        rw [List.map_cons, List.map_cons, hfg x List.mem_cons_self b hx,
          mapM_map_eq hl fun y hy => hfg y (List.mem_cons_of_mem _ hy)]

omit H in
lemma cycSub_spec {L L' : List (ℕ × ℕ × ℕ)} (h : cycSub L L' = true) {u : ℕ × ℕ × ℕ} (hu : u ∈ L) :
    ∃ v ∈ L', CycR v u := by
  simp only [cycSub, List.all_eq_true, List.any_eq_true, Bool.decide_or, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨v, hv, h⟩ := h u hu
  exact ⟨v, hv, h⟩

/-- **Lemma 1.** -/
theorem exists_relabel {t s : ℕ} (ht : D.s0 ≤ t) {R : List (ℕ × ℕ × ℕ)} (hR : rawTS X X (D.d * t) s = some R) :
    ∃ g : ℕ → ℕ, Set.InjOn g (vert (netOf R).chain : Set ℕ) ∧ relabelOn g (netOf R).chain = cF (D.ML X t) := by
  classical
  have hd := H.dz
  have hs0 : 0 < D.s0 := by
    have := H.hc; have hp := H.hp; have hq := H.hq
    simp only [s0]
    by_contra h0
    have hA : D.A = 0 := by omega
    have hB : D.B = 0 := by omega
    rw [hA] at hp; rw [hB] at hq; omega
  have ht0 : 0 < t := by omega
  set w := wposN p q (D.d * t) s with hwdef
  have hlw : level p q w = ((D.d * t : ℕ) : ℤ) := level_wposN H.hu _ (by rw [H.hg]; exact dvd_mul_right _ _) s
  have hw : D.hh w = t := by
    rw [H.level_eq] at hlw
    push_cast at hlw
    exact mul_left_cancel₀ (ne_of_gt hd) hlw
  have l0 := Int.emod_nonneg (D.lam w) (ne_of_gt hd)
  have l1 := Int.emod_lt_of_pos (D.lam w) hd
  set e : ℕ := (D.d - 1 - D.lam w % D.d).toNat with hedef
  have he : (e : ℤ) = D.d - 1 - D.lam w % D.d := by omega
  have heD : e < D.d := by omega
  unfold rawTS rawG at hR
  obtain ⟨S, hS, rfl⟩ := Option.map_eq_some_iff.1 hR
  set n := X.deg.length
  set T : ℤ := ((D.d * t : ℕ) : ℤ)
  set Dm : Set SV := {u | InDom p q n n T u} with hDm
  have hdom : ∀ u ∈ S, TriDom p q n n T u := ht_symG_dom H.hc H.hF2 H.hF2 hlw hS
  have hinj : Set.InjOn (labS p q n n) Dm := labS_injOn H.hc n n T
  have hinj' : Set.InjOn (D.pi t e) Dm := H.pi_injOn ht0 heD
  set g : ℕ → ℕ := fun k => D.pi t e (Function.invFunOn (labS p q n n) Dm k) with hgdef
  have hg : ∀ u ∈ Dm, g (labS p q n n u) = D.pi t e u := fun u hu => by
    simp only [hgdef, hinj.leftInvOn_invFunOn hu]
  have hverts : ∀ a ∈ {a | ∃ u ∈ S.map (map3' (labS p q n n)), a ∈ tri u}, ∃ x ∈ Dm, a = labS p q n n x := by
    rintro a ⟨u, hu, ha⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hu
    obtain ⟨d1, d2, d3⟩ := hdom s hs
    simp only [tri, map3', Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    exacts [⟨_, d1, rfl⟩, ⟨_, d2, rfl⟩, ⟨_, d3, rfl⟩]
  have hgi : Set.InjOn g {a | ∃ u ∈ S.map (map3' (labS p q n n)), a ∈ tri u} := by
    intro a ha b hb hab
    obtain ⟨u, hu, rfl⟩ := hverts a ha
    obtain ⟨v, hv', rfl⟩ := hverts b hb
    rw [hg u hu, hg v hv'] at hab
    rw [hinj' hu hv' hab]
  refine ⟨g, fun a ha b hb hab => hgi (vert_cF (by rwa [netOf_chain_eq_cF] at ha))
    (vert_cF (by rwa [netOf_chain_eq_cF] at hb)) hab, ?_⟩
  rw [netOf_chain_eq_cF, relabelOn_cF g hgi, List.map_map]
  have hgs : ∀ s ∈ S, (map3' g ∘ map3' (labS p q n n)) s = map3' (D.pi t e) s := by
    intro s hs
    obtain ⟨d1, d2, d3⟩ := hdom s hs
    simp only [Function.comp, map3', hg _ d1, hg _ d2, hg _ d3]
  rw [List.map_congr_left hgs]
  -- the three parts
  simp only [symG] at hS
  rcases hA : X.faces.mapM (triS (v0S X X w (level p q w))) with _ | FA <;> rw [hA] at hS
  · simp at hS
  rcases hB : X.faces.mapM (triS (v1S X X w (level p q w))) with _ | FB <;> rw [hB] at hS
  · simp at hS
  obtain rfl := (Option.some.inj hS).symm
  have hFA : FA.map (map3' (D.pi t e)) = D.BC X := by
    refine mapM_map_eq hA fun x _ u hu => ?_
    obtain ⟨h1, h2, h3⟩ := triS_some hu
    simp only [map3', H.pi_v0S hw he h1, H.pi_v0S hw he h2, H.pi_v0S hw he h3]
  have hFB : FB.map (map3' (D.pi t e)) = ((D.BC X).map (map3' (rotL D.d e))).map (map3' (D.refl t)) := by
    rw [BC, List.map_map, List.map_map]
    refine mapM_map_eq hB fun x hx u hu => ?_
    obtain ⟨h1, h2, h3⟩ := triS_some hu
    obtain ⟨o1, o2, o3⟩ := H.hF2.ok x hx
    simp only [Function.comp, map3', H.pi_v1S hw ht he o1 h1, H.pi_v1S hw ht he o2 h2, H.pi_v1S hw ht he o3 h3]
  rw [List.map_append, List.map_append, hFA, hFB, hlw]
  obtain ⟨r1, r2⟩ := H.hrot e heD
  unfold ML
  refine cF_congr_cyc ?_ ?_
  · intro u hu
    simp only [List.mem_append] at hu ⊢
    rcases hu with (hu | hu) | hu
    · exact ⟨u, Or.inl (Or.inl hu), CycR.refl _⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
      obtain ⟨v, hv, hc⟩ := cycSub_spec r1 hx
      exact ⟨_, Or.inr (List.mem_map.2 ⟨v, hv, rfl⟩), hc.map _⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
      exact ⟨_, Or.inl (Or.inr ((H.mem_latS_iff e _).1 ⟨x, hx, rfl⟩)), CycR.refl _⟩
  · intro v hv
    simp only [List.mem_append] at hv ⊢
    rcases hv with (hv | hv) | hv
    · exact ⟨v, Or.inl (Or.inl hv), CycR.refl _⟩
    · obtain ⟨x, hx, rfl⟩ := (H.mem_latS_iff (t := t) e _).2 hv
      exact ⟨_, Or.inr (List.mem_map.2 ⟨x, hx, rfl⟩), CycR.refl _⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
      obtain ⟨u, hu, hc⟩ := cycSub_spec r2 hx
      exact ⟨_, Or.inl (Or.inr (List.mem_map.2 ⟨u, hu, rfl⟩)), hc.map _⟩

end OK
end Ty
end Tetvol.Fam
