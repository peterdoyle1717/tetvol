import Tetvol.Fam.Model
import Tetvol.T60Base

/-!
# The bounds for the explicit tubes (spec notes/lean-spec-families.md, Lemmas 2 and 3)

`lc L` is the list sum of the faces of `L`. For more than `s₀` rings the tube's faces are pairwise different (`cF_ML`).
`lower_lc`: an integer potential on increasing triples bounds `Zvol` below. `upper`: cutting off a block of `k` rings
costs a fixed closed chain `Y`, so the upper bound is proved by steps of `k` rings from finitely many evaluated cases.
-/

namespace Tetvol.Fam
open Taut TetvolCore Tetvol

abbrev Faces := List (ℕ × ℕ × ℕ)

/-! ### Face lists as chains -/

noncomputable def lc (L : Faces) : Chain ℕ := (L.map fun f => (ori f.1 f.2.1 f.2.2 : Chain ℕ)).sum

@[simp] lemma lc_nil : lc [] = 0 := rfl
@[simp] lemma lc_cons (f : ℕ × ℕ × ℕ) (L : Faces) : lc (f :: L) = ori f.1 f.2.1 f.2.2 + lc L := by simp [lc]
@[simp] lemma lc_append (L L' : Faces) : lc (L ++ L') = lc L + lc L' := by simp [lc]

lemma pure_lc : ∀ L : Faces, Pure 3 (lc L)
  | [] => by simpa using SuppP.zero _
  | f :: L => by rw [lc_cons]; exact SuppP.add (pure_ori' _ _ _) (pure_lc L)

lemma vert_lc : ∀ {L : Faces} {a : ℕ}, a ∈ vert (lc L) → ∃ u ∈ L, a ∈ tri u
  | [], a, h => by simp [vert] at h
  | f :: L, a, h => by
    rw [lc_cons] at h
    obtain ⟨s, hs, ha⟩ := mem_vert.1 h
    rcases Finset.mem_union.1 (Finsupp.support_add hs) with h1 | h1
    · exact ⟨f, List.mem_cons_self, by
      have h2 := support_ori _ _ _ h1
      rw [Finset.mem_singleton] at h2
      subst h2; simpa [tri] using ha⟩
    · obtain ⟨u, hu, hau⟩ := vert_lc (mem_vert.2 ⟨s, h1, ha⟩)
      exact ⟨u, List.mem_cons_of_mem _ hu, hau⟩

lemma relabelOn_lc (g : ℕ → ℕ) (L : Faces) : relabelOn g (lc L) = lc (L.map (map3' g)) := by
  induction L with
  | nil => simp
  | cons f L ih => simp [relabelOn_ori, ih, map3']

lemma cF_eq_lc_dedup (L : Faces) : cF L = lc (L.map TetvolCore.rot).dedup := by
  classical
  rw [cF, lc, ← List.sum_toFinset _ (List.nodup_dedup _)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext; simp

lemma cF_eq_lc {L : Faces} (h : L.Pairwise fun s t => tri s ≠ tri t) : cF L = lc L := cF_eq_sum h

/-! ### Lower bound -/

/-- the value of a potential on a face, `r` being read on increasing triples -/
def pv1 (r : ℕ → ℕ → ℕ → ℤ) (f : ℕ × ℕ × ℕ) : ℤ :=
  if f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.1 ≠ f.2.2 then tsign f.1 f.2.1 f.2.2 * rSorted r f.1 f.2.1 f.2.2 else 0

def pv (r : ℕ → ℕ → ℕ → ℤ) (L : Faces) : ℤ := (L.map (pv1 r)).sum

@[simp] lemma pv_append (r : ℕ → ℕ → ℕ → ℤ) (L L' : Faces) : pv r (L ++ L') = pv r L + pv r L' := by simp [pv]

lemma pair_lc (r : ℕ → ℕ → ℕ → ℤ) (M : ℕ) (L : Faces) :
    pair (fun s => (R3 r s : ℚ) / M) (lc L) = (pv r L : ℚ) / M := by
  induction L with
  | nil => simp [pv]
  | cons f L ih =>
    rw [lc_cons, map_add, ih]
    simp only [pv, List.map_cons, List.sum_cons]
    push_cast
    rw [add_div]
    congr 1
    unfold pv1
    split_ifs with h
    · rw [ori_eq_tsign h.1 h.2.1 h.2.2, map_zsmul, pair_single, zsmul_eq_mul, R3_eq_rSorted r h.1 h.2.1 h.2.2]
      push_cast; ring
    · have : (ori f.1 f.2.1 f.2.2 : Chain ℕ) = 0 := by
        by_cases h1 : f.1 = f.2.1
        · rw [h1]; exact ori_self12 _ _
        by_cases h2 : f.2.1 = f.2.2
        · rw [h2]; exact ori_self23 _ _
        have h3 : f.1 = f.2.2 := by tauto
        rw [h3]; exact ori_self13 _ _
      rw [this]; simp

/-- **Lemma 2.** -/
theorem lower_lc {r : ℕ → ℕ → ℕ → ℤ} {M : ℕ} (hM : 0 < M) {L : Faces} (hX : bdry (lc L) = 0)
    (hgood : ∀ a b c e : ℕ, a < b → b < c → c < e → (∃ u ∈ L, a ∈ tri u) → (∃ u ∈ L, b ∈ tri u) →
      (∃ u ∈ L, c ∈ tri u) → (∃ u ∈ L, e ∈ tri u) → |r b c e - r a c e + r a b e - r a b c| ≤ (M : ℤ)) :
    pv r L ≤ M * Zvol (lc L) := by
  have hMq : (0 : ℚ) < M := by exact_mod_cast hM
  have h := pair_le_Zvol (fun s => (R3 r s : ℚ) / M) 0 hX (pure_lc L) (fun t ht hc => by
    obtain ⟨a, b, c, e, hab, hbc, hce, rfl⟩ := exists_sorted4 hc
    rw [cobdry_of_lt _ hab hbc hce, R3_of_lt r hbc hce, R3_of_lt r (hab.trans hbc) hce, R3_of_lt r hab (hbc.trans hce),
      R3_of_lt r hab hbc]
    have hm : ∀ x ∈ ({a, b, c, e} : Finset ℕ), ∃ u ∈ L, x ∈ tri u := fun x hx => vert_lc (ht hx)
    have := hgood a b c e hab hbc hce (hm a (by simp)) (hm b (by simp)) (hm c (by simp)) (hm e (by simp))
    rw [← sub_div, ← add_div, ← sub_div, abs_div, abs_of_pos hMq, div_le_one hMq]
    exact_mod_cast this)
  rw [pair_lc, div_le_iff₀ hMq] at h
  have : (pv r L : ℚ) ≤ ((M * Zvol (lc L) : ℕ) : ℤ) := by push_cast; linarith
  exact_mod_cast this

lemma rSorted_map {r r' : ℕ → ℕ → ℕ → ℤ} {k : ℕ} {f : ℕ × ℕ × ℕ}
    (h : ∀ a ∈ tri f, ∀ b ∈ tri f, ∀ c ∈ tri f, a < b → b < c → r (a + k) (b + k) (c + k) = r' a b c) :
    pv1 r (map3' (· + k) f) = pv1 r' f := by
  obtain ⟨x, y, z⟩ := f
  simp only [pv1, map3', ne_eq, add_left_inj]
  split_ifs with hd
  · obtain ⟨h1, h2, h3⟩ := hd
    have ht : tsign (x + k) (y + k) (z + k) = tsign x y z := by unfold tsign; simp only [add_lt_add_iff_right]
    rw [ht]; congr 1
    simp only [rSorted, min_add_add_right, max_add_add_right]
    have mx : ∀ w, w = x ∨ w = y ∨ w = z → w ∈ tri (x, y, z) := fun w hw => by
      simpa [tri] using hw
    refine h _ (mx _ (by omega)) _ (mx _ (by omega)) _ (mx _ (by omega)) (by omega) (by omega)
  · rfl

lemma pv_map {r r' : ℕ → ℕ → ℕ → ℤ} {k : ℕ} {L : Faces}
    (h : ∀ f ∈ L, ∀ a ∈ tri f, ∀ b ∈ tri f, ∀ c ∈ tri f, a < b → b < c → r (a + k) (b + k) (c + k) = r' a b c) :
    pv r (L.map (map3' (· + k))) = pv r' L := by
  unfold pv
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun f hf => rSorted_map (h f hf)

/-! ### Upper bound -/

lemma Zvol_add_le {A B : Chain ℕ} (hA : bdry A = 0) (hB : bdry B = 0) : Zvol (A + B) ≤ Zvol A + Zvol B := by
  obtain ⟨M, hM, hMn⟩ := exists_fill 0 hA
  obtain ⟨N, hN, hNn⟩ := exists_fill 0 hB
  rw [← hMn, ← hNn]
  exact (Zvol_le (M := M + N) (by rw [map_add, hM, hN])).trans (nrm_add_le M N)

/-- the faces reversed -/
def revL (L : Faces) : Faces := L.map fun f => (f.1, f.2.2, f.2.1)

lemma lc_revL (L : Faces) : lc (revL L) = -lc L := by
  induction L with
  | nil => simp [revL]
  | cons f L ih =>
    have : revL (f :: L) = (f.1, f.2.2, f.2.1) :: revL L := rfl
    rw [this, lc_cons, lc_cons, ih, ori_swap23, neg_add]

/-- every directed edge is matched by its reverse -/
def closedB (L : Faces) : Bool := decide (((dedges L).map Prod.swap).Perm (dedges L))

lemma bdry_lc (L : Faces) : bdry (lc L) = ((dedges L).map fun e => (edg e.1 e.2 : Chain ℕ)).sum := by
  induction L with
  | nil => simp [dedges]
  | cons f L ih =>
    obtain ⟨a, b, c⟩ := f
    have : dedges ((a, b, c) :: L) = [(a, b), (b, c), (c, a)] ++ dedges L := by simp [dedges]
    rw [lc_cons, map_add, ih, bdry_ori_cyc, this]
    simp [add_assoc]

lemma closedB_spec {L : Faces} (h : closedB L = true) : bdry (lc L) = 0 := by
  rw [closedB, decide_eq_true_eq] at h
  have h1 := (h.map fun e : ℕ × ℕ => (edg e.1 e.2 : Chain ℕ)).sum_eq
  rw [List.map_map] at h1
  have h2 : ∀ l : List (ℕ × ℕ), (l.map ((fun e : ℕ × ℕ => (edg e.1 e.2 : Chain ℕ)) ∘ Prod.swap)).sum =
      -(l.map fun e => (edg e.1 e.2 : Chain ℕ)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons e l ih =>
      rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, neg_add]
      congr 1
      exact edg_anti _ _
  rw [h2, ← bdry_lc] at h1
  ext s
  have := DFunLike.congr_fun h1 s
  simp only [Finsupp.neg_apply] at this
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  omega

/-- the faces over `Fin n`, with opposite faces cancelled -/
def redL (n : ℕ) (L : Faces) : List (Tri n) := (finL n L).foldl addCancel []

lemma chainL_redL {n : ℕ} (L : Faces) : chainL (redL n L) = chainL (finL n L) := by
  have : ∀ (F G : List (Tri n)), chainL (F.foldl addCancel G) = chainL G + chainL F := by
    intro F
    induction F with
    | nil => simp
    | cons f F ih => intro G; rw [List.foldl_cons, ih, chainL_addCancel, chainL_cons, add_assoc]
  rw [redL, this, chainL_nil, zero_add]

theorem Zvol_le_ubL {n k m : ℕ} {cs : List Bool} {L : Faces} (hn : 0 < n) (hlt : allLt n L = true)
    (hX : bdry (lc L) = 0) (h : ub k cs (redL n L) ≤ m) : Zvol (lc L) ≤ m := by
  have hlt' : ∀ u ∈ L, ∀ a ∈ tri u, a < n := by
    intro u hu a ha
    have := List.all_eq_true.1 hlt u hu
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> omega
  have hinj : Set.InjOn (T60.toFin n hn) (vert (lc L) : Set ℕ) := by
    intro a ha b hb hab
    obtain ⟨u, hu, hau⟩ := vert_lc ha
    obtain ⟨v, hv, hbv⟩ := vert_lc hb
    have h1 := hlt' u hu a hau
    have h2 := hlt' v hv b hbv
    simpa [T60.toFin, h1, h2] using hab
  have hchain : chainL (finL n L) = relabelOn (T60.toFin n hn) (lc L) := by
    rw [T60.finL_eq_map hn hlt, lc, chainL, map_list_sum, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun f _ => ?_
    simp [map3, relabelOn_ori]
  have hb : bdry (chainL (redL n L)) = 0 := by
    rw [chainL_redL, hchain, bdry_relabelOn _ (injOn_of_vert hinj), hX, map_zero]
  have := ub_sound k cs (redL n L) hb
  rw [chainL_redL, hchain, Zvol_relabelOn hX (pure_lc L) hinj] at this
  omega

/-- a shift keeps and reflects closedness -/
lemma bdry_of_shift {k : ℕ} {L : Faces} (h : bdry (relabelOn (· + k) (lc L)) = 0) : bdry (lc L) = 0 := by
  have e : relabelOn (· - k) (relabelOn (· + k) (lc L)) = lc L := by
    rw [relabelOn_lc, relabelOn_lc, List.map_map]
    congr 1
    conv_rhs => rw [← List.map_id L]
    refine List.map_congr_left fun u _ => ?_
    simp [map3']
  rw [← e, bdry_relabelOn _ (injOn_of_vert ?_), h, map_zero]
  intro a ha b hb hab
  rw [relabelOn_lc] at ha hb
  have key : ∀ a, a ∈ vert (lc (L.map (map3' (· + k)))) → k ≤ a := by
    intro a ha
    obtain ⟨u, hu, hau⟩ := vert_lc ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    simp only [tri, map3', Finset.mem_insert, Finset.mem_singleton] at hau
    omega
  have h1 := key a ha
  have h2 := key b hb
  simp only at hab
  omega

/-! ### The tube -/

lemma tri_map3' (g : ℕ → ℕ) (u : ℕ × ℕ × ℕ) : tri (map3' g u) = (tri u).image g := by
  ext x; simp [tri, map3', Finset.image_insert]

lemma pw_map {g : ℕ → ℕ} {L : Faces} (h : L.Pairwise fun s t => tri s ≠ tri t)
    (hg : Set.InjOn g {a | ∃ u ∈ L, a ∈ tri u}) : (L.map (map3' g)).Pairwise fun s t => tri s ≠ tri t := by
  rw [List.pairwise_map]
  refine h.imp_of_mem ?_
  intro u v hu hv huv e
  rw [tri_map3', tri_map3'] at e
  refine huv (Finset.Subset.antisymm ?_ ?_)
  · intro a ha
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 (e ▸ Finset.mem_image_of_mem g ha)
    rwa [← hg ⟨v, hv, hb⟩ ⟨u, hu, ha⟩ hab]
  · intro a ha
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 (e.symm ▸ Finset.mem_image_of_mem g ha)
    rwa [← hg ⟨u, hu, hb⟩ ⟨v, hv, ha⟩ hab]

namespace Ty
variable {D : Ty} {p q : ℕ} {X : Cap p q}

/-- the finite facts about the cap's faces and the first band -/
structure Nums (D : Ty) {p q : ℕ} (X : Cap p q) : Prop where
  hd : 0 < D.d
  hpw : (D.BC X).Pairwise fun s t => tri s ≠ tri t
  hlow : ∀ u ∈ D.BC X, ∃ a ∈ tri u, a < 30 + D.d
  hhi : ∀ u ∈ D.BC X, ∀ a ∈ tri u, a < 30 + D.d * (D.s0 + 1)
  h60 : D.d * D.s0 ≤ 30
  hB0 : (D.band 0).Pairwise fun s t => tri s ≠ tri t

lemma ix_add (hd : 0 < D.d) (m h : ℕ) (j : ℤ) : D.ix (m + h) j = D.ix h j + D.d * m := by
  have hd' : (0 : ℤ) < D.d := by exact_mod_cast hd
  have h1 := Int.emod_nonneg j (ne_of_gt hd')
  have h2 : (0 : ℤ) ≤ (D.d : ℤ) * h := by positivity
  have h3 : (0 : ℤ) ≤ (D.d : ℤ) * m := by positivity
  have h4 : (((D.d * m : ℕ)) : ℤ) = D.d * m := by push_cast; ring
  simp only [ix]
  rw [mul_add]
  omega

lemma ix_lt (hd : 0 < D.d) (h : ℕ) (j : ℤ) : 30 + D.d * h ≤ D.ix h j ∧ D.ix h j < 30 + D.d * (h + 1) := by
  have hd' : (0 : ℤ) < D.d := by exact_mod_cast hd
  have h1 := Int.emod_nonneg j (ne_of_gt hd')
  have h2 := Int.emod_lt_of_pos j hd'
  have h4 : (((D.d * h : ℕ)) : ℤ) = D.d * h := by push_cast; ring
  simp only [ix]
  rw [mul_add, mul_one]
  omega

lemma band_shift (hd : 0 < D.d) (m : ℕ) : D.band m = (D.band 0).map (map3' (· + D.d * m)) := by
  simp only [band, List.map_flatMap]
  congr 1
  funext j
  have e1 : D.ix m (j + D.ly) = D.ix ((0 : ℕ) : ℤ) (j + D.ly) + D.d * m := by simpa using D.ix_add hd m 0 (j + D.ly)
  have e2 := D.ix_add hd m D.A j
  have e3 := D.ix_add hd m (D.A + D.B) (j + D.lx)
  have e4 := D.ix_add hd m D.B (j + D.lx + D.ly)
  push_cast at e3
  rw [← add_assoc] at e3
  simp [map3', e1, e2, e3, e4]

/-- the labels of a band -/
lemma band_labels (hd : 0 < D.d) {m : ℕ} {u : ℕ × ℕ × ℕ} (hu : u ∈ D.band m) :
    (∀ a ∈ tri u, 30 + D.d * m ≤ a ∧ a < 30 + D.d * (m + D.s0 + 1)) ∧ ∃ a ∈ tri u, a < 30 + D.d * (m + 1) := by
  simp only [band, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hu
  obtain ⟨j, hj, hu⟩ := hu
  have key : ∀ (h : ℕ) (i : ℤ), h ≤ D.s0 → 30 + D.d * m ≤ D.ix (m + h) i ∧ D.ix (m + h) i < 30 + D.d * (m + D.s0 + 1) := by
    intro h i hh
    have := D.ix_lt hd (m + h) i
    push_cast at this
    have h1 : D.d * m ≤ D.d * (m + h) := Nat.mul_le_mul_left _ (by omega)
    have h2 : D.d * (m + h + 1) ≤ D.d * (m + D.s0 + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have kA := key D.A j (by simp only [s0]; omega)
  have kAB := key (D.A + D.B) (j + D.lx) (by simp only [s0]; omega)
  have kB := key D.B (j + D.lx + D.ly) (by simp only [s0]; omega)
  have k0 := key 0 (j + D.ly) (by omega)
  have k0' := (D.ix_lt hd m (j + D.ly)).2
  push_cast at kAB k0
  rw [add_zero] at k0
  rw [← add_assoc] at kAB
  rcases hu with rfl | rfl
  · refine ⟨fun a ha => ?_, _, by simp [tri], k0'⟩
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  · refine ⟨fun a ha => ?_, _, by simp [tri], k0'⟩
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption

namespace Nums
variable (N : Nums D X)
include N

lemma refl_eq (t : ℕ) : (D.BC X).map (map3' (D.refl t)) =
    ((D.BC X).map (map3' (D.refl 0))).map (map3' (· + D.d * t)) := by
  rw [List.map_map]
  refine List.map_congr_left fun u hu => ?_
  have h60 := N.h60
  have key : ∀ a ∈ tri u, D.refl t a = D.refl 0 a + D.d * t := fun a ha => by
    have := N.hhi u hu a ha
    have hd := N.hd
    rw [mul_add, mul_one] at this
    simp only [refl, mul_zero, zero_add]
    omega
  simp only [Function.comp, map3']
  rw [key u.1 (by simp [tri]), key u.2.1 (by simp [tri]), key u.2.2 (by simp [tri])]

/-- **The faces of a tube of more than `s₀` rings are pairwise different.** -/
lemma cF_ML {t : ℕ} (ht : D.s0 + 1 ≤ t) : cF (D.ML X t) = lc (D.ML X t) := by
  refine cF_eq_lc ?_
  have hd := N.hd
  have hdt : D.d * (D.s0 + 1) ≤ D.d * t := Nat.mul_le_mul_left _ ht
  have hC : D.d * (D.s0 + 1) = D.d * D.s0 + D.d := by ring
  -- labels of the band and of the top
  have hband : ∀ u ∈ (List.range (t - D.s0 - 1)).flatMap (fun m => D.band (m + 1)), ∀ a ∈ tri u,
      30 + D.d ≤ a ∧ a < 30 + D.d * t := by
    intro u hu a ha
    simp only [List.mem_flatMap, List.mem_range] at hu
    obtain ⟨m, hm, hu⟩ := hu
    have h := (D.band_labels hd hu).1 a ha
    have h1 : D.d * 1 ≤ D.d * (m + 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : D.d * (m + 1 + D.s0 + 1) ≤ D.d * t := Nat.mul_le_mul_left _ (by omega)
    omega
  have htop : ∀ u ∈ (D.BC X).map (map3' (D.refl t)), (∀ a ∈ tri u, 30 + D.d ≤ a) ∧
      ∃ a ∈ tri u, 30 + D.d * t ≤ a := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    rw [tri_map3']
    constructor
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      have := N.hhi v hv b hb
      simp only [refl]; omega
    · obtain ⟨b, hb, hb'⟩ := N.hlow v hv
      exact ⟨_, Finset.mem_image_of_mem _ hb, by simp only [refl]; omega⟩
  unfold ML
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨⟨N.hpw, ?_, ?_⟩, ?_, ?_⟩
  · -- the bands
    rw [List.pairwise_flatMap]
    refine ⟨fun m _ => ?_, ?_⟩
    · rw [D.band_shift hd]
      exact pw_map N.hB0 fun a _ b _ hab => by simpa using hab
    · refine List.pairwise_lt_range.imp ?_
      intro m m' hmm u hu v hv e
      obtain ⟨a, ha, ha'⟩ := (D.band_labels hd hu).2
      rw [e] at ha
      have h1 := ((D.band_labels hd hv).1 a ha).1
      have : D.d * (m + 1 + 1) ≤ D.d * (m' + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
  · intro u hu v hv e
    obtain ⟨a, ha, ha'⟩ := N.hlow u hu
    rw [e] at ha
    have := (hband v hv a ha).1
    omega
  · refine pw_map N.hpw ?_
    rintro a ⟨u, hu, ha⟩ b ⟨v, hv, hb⟩ hab
    have h1 := N.hhi u hu a ha
    have h2 := N.hhi v hv b hb
    simp only [refl] at hab
    omega
  · intro u hu v hv e
    obtain ⟨a, ha, ha'⟩ := (htop v hv).2
    rw [List.mem_append] at hu
    rcases hu with hu | hu
    · have := N.hhi u hu a (e ▸ ha)
      omega
    · have := (hband u hu a (e ▸ ha)).2
      omega

/-- **The value of a potential on the tube**: `r` is, on the bands, `r'` up to the shift, and on the top `r''`. -/
lemma pv_ML {r r₀ r₁ : ℕ → ℕ → ℕ → ℤ} {t : ℕ}
    (h0 : ∀ f ∈ D.BC X, ∀ a ∈ tri f, ∀ b ∈ tri f, ∀ c ∈ tri f, a < b → b < c → r a b c = r₀ a b c)
    (hb : ∀ m, m < t - D.s0 - 1 → ∀ f ∈ D.band 0, ∀ a ∈ tri f, ∀ b ∈ tri f, ∀ c ∈ tri f, a < b → b < c →
      r (a + D.d * (m + 1)) (b + D.d * (m + 1)) (c + D.d * (m + 1)) = r₀ a b c)
    (h1 : ∀ f ∈ (D.BC X).map (map3' (D.refl 0)), ∀ a ∈ tri f, ∀ b ∈ tri f, ∀ c ∈ tri f, a < b → b < c →
      r (a + D.d * t) (b + D.d * t) (c + D.d * t) = r₁ a b c) :
    pv r (D.ML X t) = pv r₀ (D.BC X) + (t - D.s0 - 1 : ℕ) * pv r₀ (D.band 0) +
      pv r₁ ((D.BC X).map (map3' (D.refl 0))) := by
  unfold ML
  rw [pv_append, pv_append, N.refl_eq t, pv_map h1]
  congr 2
  · unfold pv
    congr 1
    refine List.map_congr_left fun f hf => ?_
    simpa [map3'] using rSorted_map (k := 0) (r := r) (r' := r₀) (f := f) (by simpa using h0 f hf)
  · generalize t - D.s0 - 1 = n at hb ⊢
    induction n with
    | zero => simp [pv]
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, pv_append, ih fun m hm => hb m (by omega), List.flatMap_cons,
        List.flatMap_nil, List.append_nil, D.band_shift N.hd (n + 1), pv_map (hb n (by omega))]
      push_cast; ring

/-! ### Cutting off `k` rings -/

omit N in
/-- the block of `k` rings with its cut closed by the cap -/
def _root_.Tetvol.Fam.Ty.Yb (D : Ty) {p q : ℕ} (X : Cap p q) (k : ℕ) : Faces :=
  D.BC X ++ (List.range k).flatMap (fun m => D.band (m + 1)) ++ revL ((D.BC X).map (map3' (· + D.d * k)))

lemma lc_split {t k : ℕ} (ht : D.s0 + 1 ≤ t) :
    lc (D.ML X (t + k)) = lc (D.Yb X k) + relabelOn (· + D.d * k) (lc (D.ML X t)) := by
  have hd := N.hd
  rw [relabelOn_lc]
  unfold ML Yb
  have hr : t + k - D.s0 - 1 = k + (t - D.s0 - 1) := by omega
  rw [hr, List.range_add, List.flatMap_append, List.map_append, List.map_append]
  simp only [lc_append, lc_revL]
  have e1 : ((List.range (t - D.s0 - 1)).map (k + ·)).flatMap (fun m => D.band (m + 1)) =
      ((List.range (t - D.s0 - 1)).flatMap fun m => D.band (m + 1)).map (map3' (· + D.d * k)) := by
    rw [List.flatMap_map, List.map_flatMap]
    congr 1
    funext m
    rw [D.band_shift hd, D.band_shift hd (m + 1), List.map_map]
    refine List.map_congr_left fun u _ => ?_
    simp only [Function.comp, map3']
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring
  have e2 : (D.BC X).map (map3' (D.refl (t + k))) =
      ((D.BC X).map (map3' (D.refl t))).map (map3' (· + D.d * k)) := by
    rw [N.refl_eq (t + k), N.refl_eq t, List.map_map, List.map_map, List.map_map]
    refine List.map_congr_left fun u _ => ?_
    simp only [Function.comp, map3']
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring
  rw [e1, e2]
  abel

/-- **Lemma 3.** -/
theorem upper {k y : ℕ} {W : ℕ → ℕ} (hk : 0 < k) (hYc : bdry (lc (D.Yb X k)) = 0) (hY : Zvol (lc (D.Yb X k)) ≤ y)
    (hW : ∀ t, D.s0 + 1 ≤ t → y + W t ≤ W (t + k))
    (hbase : ∀ t, D.s0 + 1 ≤ t → t ≤ D.s0 + k → bdry (lc (D.ML X t)) = 0 → Zvol (lc (D.ML X t)) ≤ W t) :
    ∀ t, D.s0 + 1 ≤ t → bdry (lc (D.ML X t)) = 0 → Zvol (lc (D.ML X t)) ≤ W t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht hX
    by_cases hs : t ≤ D.s0 + k
    · exact hbase t ht hs hX
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + k := ⟨t - k, by omega⟩
    have ht' : D.s0 + 1 ≤ t' := by omega
    have hsp := N.lc_split (k := k) ht'
    have hinj : ∀ A : Set ℕ, Set.InjOn (· + D.d * k) A := fun A a _ b _ hab => by simpa using hab
    have hbs : bdry (relabelOn (· + D.d * k) (lc (D.ML X t'))) = 0 := by
      have := hX
      rwa [hsp, map_add, hYc, zero_add] at this
    have hX' : bdry (lc (D.ML X t')) = 0 := by
      exact bdry_of_shift hbs
    have h1 := ih t' (by omega) ht' hX'
    have h2 := Zvol_add_le hYc hbs
    rw [Zvol_relabelOn hX' (pure_lc _) (hinj _), ← hsp] at h2
    have := hW t' ht'
    omega

end Nums
end Ty
end Tetvol.Fam
