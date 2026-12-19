import Tetvol.Handoff.Tables

/-! # A passing check proves the match (spec notes/lean-spec-L8-handoff.md §4, soundness)

`capAt_of_check`: if the table `L` is the map of the tube `Z` on the listed active triangles and `capCheck` passes at the
numbering `K`, then the end of height 0 of `Z` matches the cap: `CapAt Z K₀ X κ m`, `K₀` the closed piece there. -/

namespace Tetvol.Handoff
open Chambers Chambers.Tube TetvolCore TetvolCore.Marks

variable {n : ℕ} {N : Chambers.Net n} {a b T : ℕ} {ε : ℤ}

/-! ## Every active triangle has a listed representative -/

lemma tri_shift (D : Bool × (ℤ × ℤ)) (w : ℤ × ℤ) : Marks.tri (D.1, D.2 + w) =
    ((Marks.tri D).1 + w, (Marks.tri D).2.1 + w, (Marks.tri D).2.2 + w) := by
  obtain ⟨_ | _, i, j⟩ := D <;> obtain ⟨x, y⟩ := w <;> simp [Marks.tri] <;> constructor <;> ring

lemma level_add_per (z : ℤ × ℤ) (k : ℤ) : level a b (z + k • per a b) = level a b z := by
  simp only [level, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma mem_actives (hab : 0 < a + b) {t : Bool} {i j : ℤ} (h0 : 0 ≤ i + j) (h1 : i + j < a + b)
    (h : Marks.active a b T (t, (i, j)) = true) : (t, (i, j)) ∈ actives a b T := by
  have hc : (0 : ℤ) < (a : ℤ) + b := by exact_mod_cast hab
  have hb : (b : ℤ) * i - a * j - a < T ∧ 0 < (b : ℤ) * i - a * j + b := by
    simp only [Marks.active, lo3, hi3, Bool.and_eq_true, decide_eq_true_eq] at h
    cases t <;> simp only [Marks.tri, level, mul_add, mul_one] at h <;> generalize (b : ℤ) * i = u at * <;>
      generalize (a : ℤ) * j = v at * <;> omega
  have e : (b : ℤ) * i - a * j = (a + b) * i - a * (i + j) := by ring
  have ha : (0 : ℤ) ≤ a := by positivity
  have hT : (0 : ℤ) ≤ T := by positivity
  have hb0 : (0 : ℤ) ≤ b := by positivity
  have hi0 : 0 ≤ i := by
    by_contra hneg
    have : i ≤ -1 := by omega
    nlinarith [hb.2, mul_nonneg ha h0]
  have hi1 : i ≤ T + 2 * (a + b) := by
    by_contra hbig
    have : T + 2 * ((a : ℤ) + b) + 1 ≤ i := by omega
    nlinarith [hb.1, mul_nonneg ha (show 0 ≤ (a : ℤ) + b - 1 - (i + j) by omega), mul_nonneg hT (show 0 ≤ (a : ℤ) + b - 1 by omega)]
  simp only [actives, List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
  refine ⟨⟨(i + j).toNat, by omega, (i + (T + 2 * (a + b) : ℕ)).toNat, by push_cast; omega, ?_⟩, h⟩
  have e1 : (((i + (T + 2 * (a + b) : ℕ)).toNat : ℕ) : ℤ) - ((T + 2 * (a + b) : ℕ) : ℤ) = i := by
    rw [Int.toNat_of_nonneg (by push_cast; omega)]; ring
  have e2 : (((i + j).toNat : ℕ) : ℤ) - i = j := by rw [Int.toNat_of_nonneg h0]; ring
  rw [e1, e2]
  cases t <;> simp

lemma active_shift (D : Bool × (ℤ × ℤ)) (k : ℤ) : Marks.active a b T (D.1, D.2 + k • per a b) = Marks.active a b T D := by
  simp only [Marks.active, tri_shift, level_add_per]

/-- the representative of an active triangle in the list -/
lemma exists_rep (hab : 0 < a + b) {D : Bool × (ℤ × ℤ)} (h : Marks.active a b T D = true) :
    ∃ k : ℤ, (D.1, D.2 + k • per a b) ∈ actives a b T := by
  have hc : (0 : ℤ) < (a : ℤ) + b := by exact_mod_cast hab
  obtain ⟨t, i, j⟩ := D
  refine ⟨-((i + j) / ((a : ℤ) + b)), ?_⟩
  have h' := (active_shift (a := a) (b := b) (T := T) (t, (i, j)) (-((i + j) / ((a : ℤ) + b)))).trans h
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk] at h' ⊢
  have e := Int.emod_add_mul_ediv (i + j) ((a : ℤ) + b)
  have e0 := Int.emod_nonneg (i + j) hc.ne'
  have e1 := Int.emod_lt_of_pos (i + j) hc
  exact mem_actives hab (by nlinarith) (by nlinarith) h'

/-! ## The data of the check -/

/-- the table is the map of the tube on the listed active triangles -/
structure TableOf (Z : NetTube N (per a b) T ε) (L : Lay) : Prop where
  agrees : Agrees a b (fun z => (Z.φ z).val) L
  corner : ∀ D ∈ actives a b T, ∀ z ∈ [(Marks.tri D).1, (Marks.tri D).2.1, (Marks.tri D).2.2],
    Lay.at a b L z = some (Z.φ z).val

variable {Z : NetTube N (per a b) T ε} {L : Lay}

lemma φ_reduce (Z : NetTube N (per a b) T ε) (z : ℤ × ℤ) : Z.φ (reduceMod a b z) = Z.φ z := by
  obtain ⟨k, hk⟩ := reduceMod_eq (a := a) (b := b) z
  rw [hk, per_mul]

lemma TableOf.at_eq (hL : TableOf Z L) {z : ℤ × ℤ} {v : ℕ} (h : Lay.at a b L z = some v) : v = (Z.φ z).val := by
  have := (hL.agrees _ (placed_of_at h)).2
  simpa [φ_reduce] using this

/-- a lattice point strictly inside the tube is in the table -/
lemma TableOf.inner_mem (hab : 0 < a + b) (hL : TableOf Z L) {z : ℤ × ℤ} (h0 : 0 < level a b z) (h1 : level a b z < T) :
    (reduceMod a b z, (Z.φ z).val) ∈ L := by
  have hact : Marks.active a b T (false, (z.1, z.2 - 1)) = true := by
    simp only [Marks.active, Marks.tri, lo3, hi3, Bool.and_eq_true, decide_eq_true_eq, sub_add_cancel]
    exact ⟨min_lt_iff.mpr (.inr h1), lt_max_iff.mpr (.inr h0)⟩
  obtain ⟨k, hk⟩ := exists_rep hab hact
  have h2 := hL.corner _ hk (z + k • per a b) (by
    rw [tri_shift]; simp [Marks.tri])
  have h3 := placed_of_at h2
  rwa [Z.periodic_mul, show reduceMod a b (z + k • per a b) = reduceMod a b z from reduceMod_congr hab rfl] at h3

lemma insideP_iff (z : ℤ × ℤ) : insideP a b T z = true ↔ 0 < level a b z ∧ level a b z < T := by simp [insideP]

/-- **The open tube is read off the table.** -/
lemma TableOf.inner_iff (hab : 0 < a + b) (hL : TableOf Z L) (v : Fin n) : innerV a b T L v = true ↔ Z.Inner v := by
  simp only [innerV, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, insideP_iff]
  constructor
  · rintro ⟨e, he, hv, h0, h1⟩
    exact ⟨e.1, h0, h1, Fin.val_injective ((hL.agrees e he).2.symm.trans hv)⟩
  · rintro ⟨z, h0, h1, rfl⟩
    exact ⟨_, hL.inner_mem hab h0 h1, rfl, by rwa [level_reduceMod], by rwa [level_reduceMod]⟩

/-! ## Faces -/

/-- the listed form of a face -/
def oface (ε : ℤ) (f : Tri n) : ℕ × ℕ × ℕ := if ε = 1 then (f.1.val, f.2.1.val, f.2.2.val) else (f.1.val, f.2.2.val, f.2.1.val)

lemma mem_flist' (hε : ε = 1 ∨ ε = -1) {t : ℕ × ℕ × ℕ} : t ∈ flist N ε ↔ ∃ f ∈ N.faces, t = oface ε f := mem_flist hε

lemma match_iff (hε : ε = 1 ∨ ε = -1) {f : Tri n} (hf : f ∈ N.faces) (x y z : Fin n) : faceMatch (x, y, z) f = ε ↔
    (oface ε f = (x.val, y.val, z.val) ∨ oface ε f = (y.val, z.val, x.val) ∨ oface ε f = (z.val, x.val, y.val)) := by
  obtain ⟨p, q, r⟩ := f
  obtain ⟨h1, h2, h3⟩ := N.distinct _ hf
  simp only at h1 h2 h3
  simp only [faceMatch, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, oface]
  rcases hε with rfl | rfl
  · simp only [if_true, Prod.mk.injEq, Fin.val_inj]
    constructor
    · intro h
      split_ifs at h with k1 k2
      on_goal 2 => omega
      rcases k1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> simp
  · simp only [show ¬ ((-1 : ℤ) = 1) by decide, if_false, Prod.mk.injEq, Fin.val_inj]
    constructor
    · intro h
      split_ifs at h with k1 k2
      rcases k2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> simp [h1, h2, h3, h1.symm, h2.symm, h3.symm]

/-- a face that a triangle of the tube covers is covered with the sign of the tube -/
lemma match_sign (Z : NetTube N (per a b) T ε) {D : Bool × (ℤ × ℤ)} (hD : Tube.Active (per a b) T D) {f : Tri n} (hf : f ∈ N.faces)
    (h : faceMatch (Z.φ (Tube.corners D).1, Z.φ (Tube.corners D).2.1, Z.φ (Tube.corners D).2.2) f ≠ 0) :
    faceMatch (Z.φ (Tube.corners D).1, Z.φ (Tube.corners D).2.1, Z.φ (Tube.corners D).2.2) f = ε := by
  obtain ⟨f', hf', h'⟩ := Z.faces D hD
  have h0 : faceMatch (Z.φ (Tube.corners D).1, Z.φ (Tube.corners D).2.1, Z.φ (Tube.corners D).2.2) f' ≠ 0 := by
    rw [h']; rcases Z.eps with rfl | rfl <;> decide
  have verts : ∀ {x y z : Fin n} {g : Tri n}, faceMatch (x, y, z) g ≠ 0 → Chambers.Tri.verts g = {x, y, z} := by
    intro x y z g hg
    obtain ⟨p, q, r⟩ := g
    simp only [faceMatch, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hg
    simp only [Tri.verts]
    split_ifs at hg with h1 h2
    · rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> (ext w; simp; try tauto)
    · rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> (ext w; simp; try tauto)
    · exact absurd rfl hg
  rw [N.face_eq_of_verts hf hf' ((verts h).trans (verts h0).symm), h']

lemma onto_iff (hL : TableOf Z L) {D : Bool × (ℤ × ℤ)} (hD : D ∈ actives a b T) {f : Tri n} (hf : f ∈ N.faces) :
    onto a b L D (oface ε f) = true ↔
      faceMatch (Z.φ (Marks.tri D).1, Z.φ (Marks.tri D).2.1, Z.φ (Marks.tri D).2.2) f = ε := by
  rw [match_iff Z.eps hf]
  simp only [onto, hL.corner D hD _ (by simp : (Marks.tri D).1 ∈ _), hL.corner D hD _ (by simp : (Marks.tri D).2.1 ∈ _),
    hL.corner D hD _ (by simp : (Marks.tri D).2.2 ∈ _), Bool.or_eq_true, beq_iff_eq, or_assoc]

/-- **The faces the tube does not cover are read off the table.** -/
lemma uncov_iff (hab : 0 < a + b) (hL : TableOf Z L) {f : Tri n} (hf : f ∈ N.faces) :
    oface ε f ∈ uncov a b (flist N ε) (actives a b T) L ↔ ¬ Z.Covers f := by
  simp only [uncov, List.mem_filter, (mem_flist' Z.eps).mpr ⟨f, hf, rfl⟩, true_and, Bool.not_eq_true', ← Bool.not_eq_true,
    not_iff_not, List.any_eq_true]
  constructor
  · rintro ⟨D, hD, h⟩
    refine ⟨D, (active_iff D).mpr (actives_active hD), ?_⟩
    rw [corners_eq, (onto_iff hL hD hf).mp h]
    rcases Z.eps with rfl | rfl <;> decide
  · rintro ⟨D, hD, h⟩
    have h1 := match_sign Z hD hf h
    obtain ⟨k, hk⟩ := exists_rep hab ((active_iff D).mp hD)
    refine ⟨_, hk, (onto_iff hL hk hf).mpr ?_⟩
    rw [tri_shift]
    simp only [Z.periodic_mul]
    rwa [corners_eq] at h1

/-! ## Symbols -/

lemma shift_eq (m : ℕ) (z : ℤ × ℤ) : shift a b m z = z + (m : ℤ) • unit a b := by
  simp [shift, unit, Prod.ext_iff]

lemma unshift_eq (m : ℕ) (z : ℤ × ℤ) : unshift a b m z = z - (m : ℤ) • unit a b := by
  simp [unshift, unit, Prod.ext_iff]

/-- **A symbol given by the check is seen.** -/
lemma sees_sound (hL : TableOf Z L) {K : List ℕ} {κ : ℕ → Fin n} (hκ : ∀ i (h : i < K.length), (κ i).val = K[i]) {m : ℕ}
    {z : ℤ × ℤ} {s : CV} (h : sees a b T L K m z = some s) : Sees Z κ K.length m z s := by
  unfold sees at h
  split_ifs at h with h0
  · simp only [Option.some.injEq, symL, unshift_eq] at h
    subst h
    exact ⟨z, rfl, h0, .inl rfl⟩
  · have hz : height (per a b) z ≤ 0 := not_lt.mp h0
    split at h
    · exact absurd h (by simp)
    · rename_i v hv
      have hv' := hL.at_eq hv
      split at h
      · rename_i i hi
        obtain rfl : CV.K i = s := by simpa using h
        obtain ⟨h1, h2, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
        refine ⟨h1, hz, Fin.val_injective ?_⟩
        rw [hκ i h1, ← hv']
        exact (by simpa using h2 : K[i] = v).symm
      · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
        have h1 := List.mem_of_find?_eq_some he
        have h2 := List.find?_some he
        simp only [Bool.and_eq_true, beq_iff_eq, insideP_iff, decide_eq_true_eq] at h2
        obtain ⟨⟨h3, h4, h5⟩, h6⟩ := h2
        refine ⟨e.1, by simp only [unshift_eq], h4, .inr ⟨hz, h6, h5, Fin.val_injective ?_⟩⟩
        have h7 : e.2 = (Z.φ e.1).val := (hL.agrees e h1).2
        rw [← h7, h3, hv']

lemma seesRow_sound (hL : TableOf Z L) {K : List ℕ} {κ : ℕ → Fin n} (hκ : ∀ i (h : i < K.length), (κ i).val = K[i]) {m : ℕ}
    {D : Bool × (ℤ × ℤ)} {r : CV × CV × CV} (h : seesRow a b T L K m D = some r) : SeesRow Z κ K.length m D r := by
  unfold seesRow at h
  split at h
  · rename_i x y w hx hy hw
    obtain rfl : (x, y, w) = r := by simpa using h
    unfold SeesRow
    rw [corners_eq]
    exact ⟨sees_sound hL hκ hx, sees_sound hL hκ hy, sees_sound hL hκ hw⟩
  · exact absurd h (by simp)

/-- the symbols do not change under the period -/
lemma Sees.of_shift (hab : 0 < a + b) {κ : ℕ → Fin n} {nK : ℕ} {m : ℤ} {z : ℤ × ℤ} {k : ℤ} {s : CV}
    (h : Sees Z κ nK m (z + k • per a b) s) : Sees Z κ nK m z s := by
  have hh : ∀ w : ℤ × ℤ, ∀ k : ℤ, height (per a b) (w + k • per a b) = height (per a b) w := level_add_per
  cases s with
  | K i =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨h1, (hh z k) ▸ h2, by rw [← h3, Z.periodic_mul]⟩
  | L x y =>
    obtain ⟨z', h1, h2, h3⟩ := h
    refine ⟨z' + (-k) • per a b, ?_, by rwa [hh], ?_⟩
    · rw [h1]
      exact reduceMod_congr hab (k := k) (by simp only [neg_smul]; abel)
    · rcases h3 with rfl | ⟨h4, h5, h6, h7⟩
      · left; simp only [neg_smul]; abel
      · right
        rw [hh, Z.periodic_mul]
        rw [hh] at h4
        rw [Z.periodic_mul] at h7
        exact ⟨h4, h5, h6, h7⟩

lemma rotEq_iff (r s : CV × CV × CV) : rotEq r s = true ↔ RotEq r s := by
  simp [rotEq, RotEq, or_assoc]

lemma RotEq.trans {r s t : CV × CV × CV} (h1 : RotEq r s) (h2 : RotEq s t) : RotEq r t := by
  obtain ⟨r1, r2, r3⟩ := r
  obtain ⟨s1, s2, s3⟩ := s
  obtain ⟨t1, t2, t3⟩ := t
  simp only [RotEq, Prod.mk.injEq] at *
  rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp

lemma low_iff (D : Bool × (ℤ × ℤ)) : lowT a b D = true ↔ ∃ z ∈ [(Tube.corners D).1, (Tube.corners D).2.1, (Tube.corners D).2.2],
    height (per a b) z ≤ 0 := by
  rw [corners_eq]
  simp [lowT, height_eq, or_assoc]

lemma Low.active (hT : 0 < T) {D : Bool × (ℤ × ℤ)} (h : Low (per a b) D) : Tube.Active (per a b) T D := by
  obtain ⟨⟨z, hz, h0⟩, w, hw, h1⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hw
  have hT' : (0 : ℤ) < T := by exact_mod_cast hT
  refine ⟨?_, ?_⟩
  · rcases hw with rfl | rfl | rfl
    · exact min_lt_iff.mpr (.inl (min_lt_iff.mpr (.inl (by omega))))
    · exact min_lt_iff.mpr (.inl (min_lt_iff.mpr (.inr (by omega))))
    · exact min_lt_iff.mpr (.inr (by omega))
  · rcases hz with rfl | rfl | rfl
    · exact lt_max_iff.mpr (.inl (lt_max_iff.mpr (.inl h0)))
    · exact lt_max_iff.mpr (.inl (lt_max_iff.mpr (.inr h0)))
    · exact lt_max_iff.mpr (.inr h0)

lemma low_of_active {D : Bool × (ℤ × ℤ)} (h : Tube.Active (per a b) T D) (hl : lowT a b D = true) : Low (per a b) D := by
  refine ⟨?_, (low_iff D).mp hl⟩
  have h2 := h.2
  simp only [lt_max_iff] at h2
  rcases h2 with (h2 | h2) | h2
  · exact ⟨_, by simp, h2⟩
  · exact ⟨_, by simp, h2⟩
  · exact ⟨_, by simp, h2⟩

/-! ## The theorem -/

lemma verts_oface (hε : ε = 1 ∨ ε = -1) (f : Tri n) (v : Fin n) : v ∈ Chambers.Tri.verts f ↔
    (v.val = (oface ε f).1 ∨ v.val = (oface ε f).2.1 ∨ v.val = (oface ε f).2.2) := by
  obtain ⟨p, q, r⟩ := f
  rcases hε with rfl | rfl
  · simp [Chambers.Tri.verts, oface, Fin.val_inj]
  · simp only [Chambers.Tri.verts, oface, show ¬ ((-1 : ℤ) = 1) by decide, if_false, Fin.val_inj, Finset.mem_insert,
      Finset.mem_singleton]
    tauto

/-- **A passing check proves the match.** -/
theorem capAt_of_check (hab : 0 < a + b) (hL : TableOf Z L) {K₀ K₁ : Finset (Fin n)} (hE : Z.Ends K₀ K₁) {X : Cap a b} {m : ℕ}
    {K : List ℕ} (h : capCheck T (mkTab n (flist N ε)) (actives a b T) L X m K = true) : ∃ κ, CapAt Z K₀ X κ m := by
  classical
  simp only [capCheck, capCheck2, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hlen, hlt⟩, hnd⟩, hdeg⟩, ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩ := h
  have hF : (mkTab n (flist N ε)).F = flist N ε := rfl
  have hn : (mkTab n (flist N ε)).n = n := rfl
  rw [hF] at c2 c3 c7
  rw [hn] at hlt
  have hT := Z.T_pos
  -- the numbering
  let κ : ℕ → Fin n := fun i => if h : i < K.length then ⟨K[i], hlt _ (List.getElem_mem h)⟩ else Z.φ 0
  have hκ : ∀ i (h : i < K.length), (κ i).val = K[i] := fun i h => by simp only [κ, dif_pos h]
  have hidx : ∀ i (h : i < K.length), K.idxOf K[i] = i := fun i h => hnd.idxOf_getElem i h
  have hmem : ∀ v : Fin n, v.val ∈ K ↔ ∃ i < K.length, κ i = v := fun v => by
    constructor
    · intro hv
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hv
      exact ⟨i, hi, Fin.val_injective (by rw [hκ i hi, he])⟩
    · rintro ⟨i, hi, rfl⟩
      rw [hκ i hi]; exact List.getElem_mem hi
  -- faces not covered
  have hunc : ∀ f ∈ N.faces, ¬ Z.Covers f → oface ε f ∈ uncov a b (flist N ε) (actives a b T) L := fun f hf h =>
    (uncov_iff hab hL hf).mpr h
  -- the piece
  have hEnds : Z.Ends (Finset.univ.filter fun v => v.val ∈ K) (Finset.univ.filter fun v => ¬ Z.Inner v ∧ v.val ∉ K) := by
    have hKi : ∀ v : Fin n, v.val ∈ K → ¬ Z.Inner v := fun v hv hi => by
      have := c5 _ hv
      rw [(hL.inner_iff hab v).mpr hi] at this
      exact absurd this (by decide)
    have near : ∀ Δ, Tube.Active (per a b) T Δ → ∀ z ∈ [(Tube.corners Δ).1, (Tube.corners Δ).2.1, (Tube.corners Δ).2.2],
        ¬ Z.Inner (Z.φ z) → (height (per a b) z ≤ 0 → (Z.φ z).val ∈ K) ∧ ((T : ℤ) ≤ height (per a b) z → (Z.φ z).val ∉ K) := by
      intro Δ hΔ z hz hi
      obtain ⟨k, hk⟩ := exists_rep hab ((active_iff Δ).mp hΔ)
      have hz' : z + k • per a b ∈ [(Marks.tri (Δ.1, Δ.2 + k • per a b)).1, (Marks.tri (Δ.1, Δ.2 + k • per a b)).2.1,
          (Marks.tri (Δ.1, Δ.2 + k • per a b)).2.2] := by
        rw [tri_shift]
        rw [corners_eq] at hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
        rcases hz with rfl | rfl | rfl <;> simp
      have h1 := c6 _ hk _ hz'
      rw [hL.corner _ hk _ hz', Z.periodic_mul] at h1
      have h2 : innerV a b T L (Z.φ z).val = false := by
        rw [← Bool.not_eq_true, hL.inner_iff hab]; exact hi
      simp only [h2, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        List.contains_iff_mem, level_add_per] at h1
      refine ⟨fun h0 => h1.1.resolve_left (not_not.mpr h0), fun h0 h3 => ?_⟩
      have := h1.2.resolve_left (not_not.mpr h0)
      rw [List.contains_iff_mem.mpr h3] at this
      exact absurd this (by decide)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro v hv hv'
      exact (Finset.mem_filter.mp hv').2.2 (Finset.mem_filter.mp hv).2
    · intro v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hKi v
      tauto
    · intro Δ hΔ z hz h0 hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (near Δ hΔ z hz hi).1 h0⟩
    · intro Δ hΔ z hz h0 hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, (near Δ hΔ z hz hi).2 h0⟩
    · intro f hf hc
      have h1 := c7 _ (hunc f hf hc)
      simp only [Bool.or_eq_true, allK, Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at h1
      have hv := verts_oface Z.eps f
      rcases h1 with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      · left
        intro v hvf
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases (hv v).mp hvf with e | e | e <;> rw [e] <;> assumption
      · right
        intro v hvf
        have hin : innerV a b T L v.val = false → ¬ Z.Inner v := fun h => by
          rw [← hL.inner_iff hab, h]; decide
        have hno : K.contains v.val = false → v.val ∉ K := fun h h' => by
          rw [List.contains_iff_mem.mpr h'] at h; exact absurd h (by decide)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases (hv v).mp hvf with e | e | e
        · exact ⟨hin (e ▸ h4), hno (e ▸ h1)⟩
        · exact ⟨hin (e ▸ h5), hno (e ▸ h2)⟩
        · exact ⟨hin (e ▸ h6), hno (e ▸ h3)⟩
  have hK₀ : ∀ v, v ∈ K₀ ↔ v.val ∈ K := fun v => by
    rw [(hE.unique hEnds).1]; simp
  refine ⟨κ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj hij
    rw [← hlen] at hi hj
    have := congrArg Fin.val hij
    rw [hκ i hi, hκ j hj] at this
    exact (List.Nodup.getElem_inj_iff hnd).mp this
  · intro v; rw [hK₀, hmem, hlen]
  · intro i hi
    have hi' : i < K.length := hlen ▸ hi
    rw [← dg_flist Z.eps, hκ i hi']
    simp only [← hdeg, List.getElem_map]
  · -- low triangles
    intro Δ hΔ
    obtain ⟨k, hk⟩ := exists_rep hab ((active_iff Δ).mp (hΔ.active hT))
    have hl : lowT a b (Δ.1, Δ.2 + k • per a b) = true := by
      have := (low_iff Δ).mpr hΔ.2
      simpa only [lowT, tri_shift, level_add_per] using this
    have h1 := c1 _ hk
    rw [hl] at h1
    simp only [Bool.not_true, Bool.false_or] at h1
    split at h1
    · rename_i s hs
      obtain ⟨r, hr, hrs⟩ := List.any_eq_true.mp h1
      refine ⟨r, hr, s, (rotEq_iff _ _).mp hrs, ?_⟩
      have h2 := seesRow_sound hL hκ hs
      unfold SeesRow at h2 ⊢
      rw [corners_eq, tri_shift] at h2
      rw [corners_eq, ← hlen]
      exact ⟨h2.1.of_shift hab, h2.2.1.of_shift hab, h2.2.2.of_shift hab⟩
    · exact absurd h1 (by decide)
  · -- faces inside the piece
    intro i j k hi hj hk hf
    rw [← hlen] at hi hj hk
    obtain ⟨f, hf, hm⟩ := hf
    have ho := (match_iff Z.eps hf _ _ _).mp hm
    rw [hκ i hi, hκ j hj, hκ k hk] at ho
    have mi := List.getElem_mem hi
    have mj := List.getElem_mem hj
    have mk := List.getElem_mem hk
    have hall : allK K (oface ε f) = true := by
      rcases ho with e | e | e <;> rw [e] <;> simp [allK, mi, mj, mk]
    have hnc : ¬ Z.Covers f := by
      intro hc
      refine (hE.not_covers hc).1 fun v hv => (hK₀ v).mpr ?_
      simp only [allK, Bool.and_eq_true, List.contains_iff_mem] at hall
      rcases (verts_oface Z.eps f v).mp hv with e | e | e <;> rw [e]
      · exact hall.1.1
      · exact hall.1.2
      · exact hall.2
    have h1 := c2 _ (hunc f hf hnc)
    rw [hall] at h1
    simp only [Bool.not_true, Bool.false_or] at h1
    obtain ⟨r, hr, hrs⟩ := List.any_eq_true.mp h1
    refine ⟨r, hr, RotEq.trans ?_ ((rotEq_iff _ _).mp hrs)⟩
    rcases ho with e | e | e <;> rw [e] <;> simp [rowK, hidx, RotEq]
  · -- every row
    intro r hr
    have h1 := c3 r hr
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h1
    rcases h1 with ⟨D, hD, hl, h2⟩ | ⟨t, ht, hall, hrs⟩
    · left
      split at h2
      · rename_i s hs
        exact ⟨D, low_of_active ((active_iff D).mpr (actives_active hD)) hl, s, (rotEq_iff _ _).mp h2,
          hlen ▸ seesRow_sound hL hκ hs⟩
      · exact absurd h2 (by decide)
    · right
      have ht' : t ∈ flist N ε := (List.mem_filter.mp ht).1
      obtain ⟨p, q, w⟩ := t
      simp only [allK, Bool.and_eq_true, List.contains_iff_mem] at hall
      obtain ⟨⟨hp, hq⟩, hw⟩ := hall
      have ix : ∀ x ∈ K, K.idxOf x < K.length ∧ (κ (K.idxOf x)).val = x := fun x hx => by
        have h := List.idxOf_lt_length_iff.mpr hx
        exact ⟨h, by rw [hκ _ h, List.getElem_idxOf]⟩
      have face : IsFace N ε (κ (K.idxOf p)) (κ (K.idxOf q)) (κ (K.idxOf w)) := by
        rw [← inF_flist Z.eps, (ix p hp).2, (ix q hq).2, (ix w hw).2]
        exact .inl ht'
      have face' : IsFace N ε (κ (K.idxOf q)) (κ (K.idxOf w)) (κ (K.idxOf p)) := by
        rw [← inF_flist Z.eps] at face ⊢; exact face.rot
      have face'' : IsFace N ε (κ (K.idxOf w)) (κ (K.idxOf p)) (κ (K.idxOf q)) := by
        rw [← inF_flist Z.eps] at face' ⊢; exact face'.rot
      have lp := hlen ▸ (ix p hp).1
      have lq := hlen ▸ (ix q hq).1
      have lw := hlen ▸ (ix w hw).1
      have hrs' := (rotEq_iff _ _).mp hrs
      obtain ⟨r1, r2, r3⟩ := r
      simp only [RotEq, rowK, Prod.mk.injEq] at hrs'
      rcases hrs' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨_, _, _, rfl, lp, lq, lw, face⟩
      · exact ⟨_, _, _, rfl, lw, lp, lq, face''⟩
      · exact ⟨_, _, _, rfl, lq, lw, lp, face'⟩
  · -- end points
    intro z hz
    have h1 : reduceMod a b z ∈ levelPoints a b 0 := by
      have := mem_levelPoints hab (reduceMod_idem hab z)
      rwa [level_reduceMod, show level a b z = 0 from hz] at this
    have h2 := c4 _ h1
    split at h2
    · rename_i i hi
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
      obtain ⟨h3, h4⟩ := h2
      refine ⟨i, hlen ▸ h4, hi, Fin.val_injective ?_⟩
      rw [List.getElem?_eq_getElem h4] at h3
      rw [hκ i h4, hL.at_eq h3, shift_eq]
      obtain ⟨k, hk⟩ := reduceMod_eq (a := a) (b := b) z
      have e : reduceMod a b z + (m : ℤ) • unit a b = (z + (m : ℤ) • unit a b) + k • per a b := by
        rw [hk]; ext <;> simp <;> ring
      rw [e, Z.periodic_mul]
    · exact absurd h2 (by decide)

end Tetvol.Handoff
