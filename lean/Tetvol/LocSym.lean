import Tetvol.Sym

/-!
# Framed locality on symbolic gluings (spec notes/lean-spec-L3-M3-locality.md §4 (i)–(iii), §10)

For a cap `X` with a move, a result `(X′, ΔT, Δs)` whose patch identity is checked (`resOK`), and a length
`T > ΔT + c` with `T − ΔT > c`: the flattening of the symbolic gluing `symG X Y w` at the chosen vertex, mapped by
`ψ`, has the same cyclic triangles as `symG X′ Y (w − δ)` (`branch_sym`). The gluing splits into the bottom cap's
faces and the lattice triangles of levels up to `ΔT + c` (the patch, carried by the check), the lattice triangles
reaching above `ΔT + c` (all their vertices above `ΔT`, carried by the shift), and the top cap's faces (carried by
the shift).
-/

namespace Tetvol
open TetvolCore

section
variable {p q : ℕ}

lemma mapM_congr' {α β : Type} {f g : α → Option β} {l : List α} (h : ∀ x ∈ l, f x = g x) :
    l.mapM f = l.mapM g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.mapM_cons, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- `capF2`'s conditions on a vertex of a cap face -/
def OkCV (X : Cap p q) : CV → Prop
  | .K i => i < X.deg.length
  | .L x y => 0 ≤ level p q (x, y) ∧ level p q (x, y) ≤ (p : ℤ) + q ∧
      (level p q (x, y) = 0 → (lookup X.epts (reduceMod p q (x, y))).isSome)

/-- what `capF2` gives -/
structure F2 (X : Cap p q) : Prop where
  ok : ∀ t ∈ X.faces, OkCV X t.1 ∧ OkCV X t.2.1 ∧ OkCV X t.2.2
  epts : ∀ e ∈ X.epts, e.2 < X.deg.length
  capS : (capS X).isSome

lemma F2.of {X : Cap p q} (h : capF2 X = true) : F2 X := by
  simp only [capF2, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun t ht => ?_, fun e he => by simpa using h2 e he, ?_⟩
  · have := h1 t ht
    simp only [Bool.and_eq_true] at this
    obtain ⟨⟨a1, a2⟩, a3⟩ := this
    have hv : ∀ x : CV, (match x with
        | .K i => decide (i < X.deg.length)
        | .L x y => decide (0 ≤ level p q (x, y) ∧ level p q (x, y) ≤ (p : ℤ) + q) &&
            (level p q (x, y) != 0 || (lookup X.epts (reduceMod p q (x, y))).isSome)) = true → OkCV X x := by
      intro x hx
      cases x with
      | K i => simpa [OkCV] using hx
      | L x y =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at hx
        refine ⟨hx.1.1, hx.1.2, fun h0 => ?_⟩
        rcases hx.2 with h | h
        · exact absurd h0 h
        · exact h
    exact ⟨hv _ a1, hv _ a2, hv _ a3⟩
  · cases hs : TetvolCore.capS X with
    | none => rw [hs] at h3; simp at h3
    | some S => rfl

/-! ### The bottom cap's faces do not depend on the length -/

lemma v0S_stable {X Y : Cap p q} {w : ℤ × ℤ} {T : ℤ} (hT : (p : ℤ) + q < T) {x : CV} (hx : OkCV X x) :
    v0S X Y w T x = v0S X X (0, 0) ((p : ℤ) + q + 1) x := by
  cases x with
  | K i => rfl
  | L x y =>
    simp only [OkCV] at hx
    obtain ⟨h0, hc, -⟩ := hx
    simp only [v0S, atvS]
    by_cases hp : 0 < level p q (x, y)
    · rw [if_pos ⟨hp, by omega⟩, if_pos ⟨hp, by omega⟩]
    · have : level p q (x, y) = 0 := by omega
      simp [this]

/-- for `T > c` the bottom cap's symbolic faces are `capS X` -/
lemma bottom_eq (hF : F2 X) (Y : Cap p q) (w : ℤ × ℤ) {T : ℤ} (hT : (p : ℤ) + q < T) :
    X.faces.mapM (triS (v0S X Y w T)) = capS X := by
  simp only [capS]
  refine mapM_congr' fun t ht => ?_
  obtain ⟨h1, h2, h3⟩ := hF.ok t ht
  simp only [triS, v0S_stable hT h1, v0S_stable hT h2, v0S_stable hT h3]

/-! ### The top cap's faces move with the placement -/

/-- the lattice shift `z ↦ r(z − δ)` on symbolic vertices (`B`, `U` fixed) -/
def shiftV (p q : ℕ) (δ : ℤ × ℤ) : SV → SV
  | .L x y => lv p q (x - δ.1, y - δ.2)
  | u => u

lemma reduceMod_sub_reduceMod (hc : 0 < p + q) (a b x y : ℤ) :
    reduceMod p q (a - (reduceMod p q (a - x, b - y)).1, b - (reduceMod p q (a - x, b - y)).2) =
      reduceMod p q (x, y) := by
  rw [← reduceMod_shift hc (x, y) ((a - x + (b - y)) / ((p : ℤ) + q))]
  congr 1; simp only [reduceMod]; ext <;> simp <;> ring

lemma reduceMod_sub_of_reduceMod (hc : 0 < p + q) (u δ : ℤ × ℤ) :
    reduceMod p q ((reduceMod p q u).1 - δ.1, (reduceMod p q u).2 - δ.2) = reduceMod p q (u.1 - δ.1, u.2 - δ.2) := by
  have := reduceMod_shift hc (u.1 - δ.1, u.2 - δ.2) (-((u.1 + u.2) / ((p : ℤ) + q)))
  rw [← this]; congr 1; simp only [reduceMod]; ext <;> simp <;> ring

lemma reduceMod_sub_of_reduceMod' (hc : 0 < p + q) (a b : ℤ) (δ : ℤ × ℤ) :
    reduceMod p q ((reduceMod p q (a, b)).1 - δ.1, (reduceMod p q (a, b)).2 - δ.2) =
      reduceMod p q (a - δ.1, b - δ.2) :=
  reduceMod_sub_of_reduceMod hc (a, b) δ

lemma lv_reduceMod (hc : 0 < p + q) (z : ℤ × ℤ) (δ : ℤ × ℤ) :
    lv p q ((reduceMod p q z).1 - δ.1, (reduceMod p q z).2 - δ.2) = lv p q (z.1 - δ.1, z.2 - δ.2) := by
  have := lv_shift hc (z.1 - δ.1, z.2 - δ.2) (-((z.1 + z.2) / ((p : ℤ) + q)))
  rw [← this]; congr 1; simp only [reduceMod]; ext <;> simp <;> ring

lemma v1S_shift (hc : 0 < p + q) {X X' Y : Cap p q} {w δ : ℤ × ℤ} {T Δ : ℤ} (hcT : (p : ℤ) + q < T - Δ)
    (hΔ : 0 ≤ Δ) (hδ : level p q δ = Δ) (hw : level p q w = T) {x : CV} (hx : OkCV Y x) :
    v1S X' Y (w.1 - δ.1, w.2 - δ.2) (T - Δ) x = (v1S X Y w T x).map (shiftV p q δ) := by
  cases x with
  | K i => rfl
  | L x y =>
    simp only [OkCV] at hx
    obtain ⟨h0, hcl, -⟩ := hx
    simp only [v1S, atvS]
    have l1 : level p q (w.1 - x, w.2 - y) = T - level p q (x, y) := by
      rw [← hw]; simp only [level]; ring
    have l2 : level p q (w.1 - δ.1 - x, w.2 - δ.2 - y) = T - Δ - level p q (x, y) := by
      rw [← hw, ← hδ]; simp only [level]; ring
    rw [l1, l2]
    by_cases hp : 0 < level p q (x, y)
    · rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩]
      simp only [Option.map_some, shiftV, lv]
      rw [reduceMod_sub_of_reduceMod' hc, sub_right_comm w.1 x, sub_right_comm w.2 y]
    · have hl0 : level p q (x, y) = 0 := by omega
      rw [hl0, if_neg (by omega), if_neg (by omega), if_pos (by ring), if_neg (by omega), if_neg (by omega),
        if_pos (by ring)]
      rw [reduceMod_sub_reduceMod hc, reduceMod_sub_reduceMod hc, Option.map_map]; rfl

end

/-! ### The lattice triangles: the patch part and the part above it -/

section lat
variable {p q : ℕ}

/-- the lattice triangles of a tube of length `T` reaching above level `M` -/
def latMid (p q : ℕ) (M T : ℤ) : List STri :=
  latF p q T fun l1 l2 l3 => decide (0 < l1 ∧ l1 < T) && decide (0 < l2 ∧ l2 < T) && decide (0 < l3 ∧ l3 < T) &&
    decide (M < l1 ∨ M < l2 ∨ M < l3)

lemma hP_latS {T : ℤ} : ∀ l1 l2 l3 : ℤ, (decide (0 < l1 ∧ l1 < T) && decide (0 < l2 ∧ l2 < T) &&
    decide (0 < l3 ∧ l3 < T)) = true → 0 < l1 ∧ 0 < l2 ∧ 0 < l3 ∧ l1 ≤ T ∧ l2 ≤ T ∧ l3 ≤ T := by
  intro l1 l2 l3 h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega

lemma hP_latUpTo {M : ℤ} : ∀ l1 l2 l3 : ℤ, (decide (0 < l1 ∧ l1 ≤ M) && decide (0 < l2 ∧ l2 ≤ M) &&
    decide (0 < l3 ∧ l3 ≤ M)) = true → 0 < l1 ∧ 0 < l2 ∧ 0 < l3 ∧ l1 ≤ M ∧ l2 ≤ M ∧ l3 ≤ M := by
  intro l1 l2 l3 h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega

lemma hP_latMid {M T : ℤ} : ∀ l1 l2 l3 : ℤ, (decide (0 < l1 ∧ l1 < T) && decide (0 < l2 ∧ l2 < T) &&
    decide (0 < l3 ∧ l3 < T) && decide (M < l1 ∨ M < l2 ∨ M < l3)) = true →
    0 < l1 ∧ 0 < l2 ∧ 0 < l3 ∧ l1 ≤ T ∧ l2 ≤ T ∧ l3 ≤ T := by
  intro l1 l2 l3 h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega

/-- the lattice triangles of a tube split at a level `M < T` -/
lemma mem_latS_split (hc : 0 < p + q) {M T : ℤ} (hM : M < T) (t : STri) :
    t ∈ latS p q T ↔ t ∈ latUpTo p q M ∨ t ∈ latMid p q M T := by
  simp only [latS, latUpTo, latMid]
  rw [mem_latF hc hP_latS, mem_latF hc hP_latUpTo, mem_latF hc hP_latMid]
  constructor
  · rintro ⟨z, sh, hp, rfl⟩
    simp only [levP, Bool.and_eq_true, decide_eq_true_eq] at hp
    by_cases h : M < level p q (triSh sh z).1 ∨ M < level p q (triSh sh z).2.1 ∨ M < level p q (triSh sh z).2.2
    · exact Or.inr ⟨z, sh, by simp only [levP, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hp, h⟩, rfl⟩
    · exact Or.inl ⟨z, sh, by simp only [levP, Bool.and_eq_true, decide_eq_true_eq]; omega, rfl⟩
  · rintro (⟨z, sh, hp, rfl⟩ | ⟨z, sh, hp, rfl⟩)
    · exact ⟨z, sh, by simp only [levP, Bool.and_eq_true, decide_eq_true_eq] at hp ⊢; omega, rfl⟩
    · exact ⟨z, sh, by simp only [levP, Bool.and_eq_true, decide_eq_true_eq] at hp ⊢; exact hp.1, rfl⟩

/-- the levels of an elementary triangle lie within `c` of each other -/
lemma triSh_span (sh : Bool) (z : ℤ × ℤ) :
    let t := triSh sh z
    ∀ u ∈ [t.1, t.2.1, t.2.2], ∀ v ∈ [t.1, t.2.1, t.2.2], level p q u ≤ level p q v + ((p : ℤ) + q) := by
  intro t u hu v hv
  cases sh <;> simp only [t, triSh, tri0, tri1, Bool.false_eq_true, if_true, if_false, List.mem_cons,
    List.not_mem_nil, or_false] at hu hv <;>
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp only [level] <;> nlinarith

/-- every vertex of a triangle of `latMid M T` lies above level `M − c` -/
lemma latMid_above (hc : 0 < p + q) {M T : ℤ} {t : STri} (ht : t ∈ latMid p q M T) :
    ∃ z sh, t = lvT p q (triSh sh z) ∧ M - ((p : ℤ) + q) < level p q (triSh sh z).1 ∧
      M - ((p : ℤ) + q) < level p q (triSh sh z).2.1 ∧ M - ((p : ℤ) + q) < level p q (triSh sh z).2.2 := by
  rw [latMid, mem_latF hc hP_latMid] at ht
  obtain ⟨z, sh, hp, rfl⟩ := ht
  simp only [levP, Bool.and_eq_true, decide_eq_true_eq] at hp
  have hs := triSh_span (p := p) (q := q) sh z
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
  refine ⟨z, sh, rfl, ?_, ?_, ?_⟩ <;> omega

/-- the lattice shift carries the triangles reaching above `M` onto those reaching above `M − Δ` -/
lemma latMid_shift (hc : 0 < p + q) {M T Δ : ℤ} {δ : ℤ × ℤ} (hδ : level p q δ = Δ) (hΔ : 0 ≤ Δ)
    (hM : Δ + ((p : ℤ) + q) ≤ M) (t : STri) :
    (∃ u ∈ latMid p q M T, map3' (shiftV p q δ) u = t) ↔ t ∈ latMid p q (M - Δ) (T - Δ) := by
  simp only [latMid]
  rw [mem_latF hc hP_latMid]
  have hlev : ∀ u : ℤ × ℤ, level p q (u.1 - δ.1, u.2 - δ.2) = level p q u - Δ := by
    intro u; rw [← hδ]; simp only [level]; ring
  have hsh : ∀ sh (z : ℤ × ℤ), triSh sh (z.1 - δ.1, z.2 - δ.2) =
      (((triSh sh z).1.1 - δ.1, (triSh sh z).1.2 - δ.2), ((triSh sh z).2.1.1 - δ.1, (triSh sh z).2.1.2 - δ.2),
        ((triSh sh z).2.2.1 - δ.1, (triSh sh z).2.2.2 - δ.2)) := by
    intro sh z; cases sh <;> simp only [triSh, tri0, tri1, Bool.false_eq_true, if_true, if_false] <;> ext <;>
      simp <;> ring
  have hmap : ∀ sh (z : ℤ × ℤ), map3' (shiftV p q δ) (lvT p q (triSh sh z)) =
      lvT p q (triSh sh (z.1 - δ.1, z.2 - δ.2)) := by
    intro sh z
    rw [hsh]
    simp only [lvT, map3', lv, shiftV]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only <;> rw [reduceMod_sub_of_reduceMod hc]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_latF hc hP_latMid] at hu
    obtain ⟨z, sh, hp, rfl⟩ := hu
    refine ⟨(z.1 - δ.1, z.2 - δ.2), sh, ?_, hmap sh z⟩
    simp only [levP, Bool.and_eq_true, decide_eq_true_eq] at hp ⊢
    have hs := triSh_span (p := p) (q := q) sh z
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
    rw [hsh]; simp only [hlev]; omega
  · rintro ⟨z, sh, hp, rfl⟩
    refine ⟨lvT p q (triSh sh (z.1 + δ.1, z.2 + δ.2)), ?_, ?_⟩
    · rw [mem_latF hc hP_latMid]
      refine ⟨(z.1 + δ.1, z.2 + δ.2), sh, ?_, rfl⟩
      simp only [levP, Bool.and_eq_true, decide_eq_true_eq] at hp ⊢
      have := hsh sh (z.1 + δ.1, z.2 + δ.2)
      simp only [add_sub_cancel_right] at this
      have e : ∀ u : ℤ × ℤ, level p q u = level p q (u.1 - δ.1, u.2 - δ.2) + Δ := by intro u; rw [hlev]; ring
      rw [e (triSh sh (z.1 + δ.1, z.2 + δ.2)).1, e (triSh sh (z.1 + δ.1, z.2 + δ.2)).2.1,
        e (triSh sh (z.1 + δ.1, z.2 + δ.2)).2.2]
      rw [this] at hp; simp only at hp; omega
    · rw [hmap]; simp only [add_sub_cancel_right]

end lat

/-! ### The branch theorem on symbolic gluings -/

section branch
variable {p q : ℕ}

lemma memC_append {α : Type} {t : α × α × α} {A B : List (α × α × α)} : MemC t (A ++ B) ↔ MemC t A ∨ MemC t B := by
  simp only [MemC, List.mem_append]
  constructor
  · rintro ⟨u, hu | hu, h⟩
    · exact Or.inl ⟨u, hu, h⟩
    · exact Or.inr ⟨u, hu, h⟩
  · rintro (⟨u, hu, h⟩ | ⟨u, hu, h⟩)
    · exact ⟨u, Or.inl hu, h⟩
    · exact ⟨u, Or.inr hu, h⟩

lemma memC_map {α β : Type} {t : β × β × β} {f : α → β} {A : List (α × α × α)} :
    MemC t (A.map (map3' f)) ↔ ∃ u ∈ A, CycR (map3' f u) t := by
  simp only [MemC, List.mem_map]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, h⟩; exact ⟨u, hu, h⟩
  · rintro ⟨u, hu, h⟩; exact ⟨_, ⟨u, hu, rfl⟩, h⟩

/-- the vertices of the top cap's faces are `U`'s and lattice points above level `T − c` -/
def TopV (p q : ℕ) (T : ℤ) : SV → Prop
  | .B _ => False
  | .U _ => True
  | .L x y => T - ((p : ℤ) + q) ≤ level p q (x, y)

lemma v1S_top (hc : 0 < p + q) {X Y : Cap p q} {w : ℤ × ℤ} {T : ℤ} (hcT : (p : ℤ) + q < T) (hw : level p q w = T)
    {x : CV} (hx : OkCV Y x) {u : SV} (h : v1S X Y w T x = some u) : TopV p q T u := by
  cases x with
  | K i => simp only [v1S, Option.some.injEq] at h; subst h; trivial
  | L x y =>
    obtain ⟨h0, hcl, -⟩ := hx
    simp only [v1S, atvS] at h
    have l1 : level p q (w.1 - x, w.2 - y) = T - level p q (x, y) := by rw [← hw]; simp only [level]; ring
    rw [l1] at h
    split_ifs at h with h1 h2 h3
    · obtain rfl := (Option.some.inj h).symm
      simp only [TopV]; rw [level_reduceMod, l1]; omega
    · omega
    · obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 h; trivial

lemma triS_some {f : CV → Option SV} {t : CV × CV × CV} {u : STri} (h : triS f t = some u) :
    f t.1 = some u.1 ∧ f t.2.1 = some u.2.1 ∧ f t.2.2 = some u.2.2 := by
  simp only [triS] at h
  rcases h1 : f t.1 with _ | a <;> rcases h2 : f t.2.1 with _ | b <;> rcases h3 : f t.2.2 with _ | c <;>
    simp only [h1, h2, h3, reduceCtorEq] at h
  obtain rfl := Option.some.inj h; simp

lemma mem_mapM {α β : Type} {f : α → Option β} {l : List α} {m : List β} (h : l.mapM f = some m) {y : β}
    (hy : y ∈ m) : ∃ x ∈ l, f x = some y := by
  induction l generalizing m with
  | nil =>
    have h' : ([] : List β) = m := Option.some.inj h
    subst h'; simp at hy
  | cons x l ih =>
    simp only [List.mapM_cons] at h
    rcases hx : f x with _ | b <;> rw [hx] at h
    · simp at h
    · rcases hl : l.mapM f with _ | m' <;> rw [hl] at h
      · simp at h
      · have h' : b :: m' = m := Option.some.inj h
        subst h'
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨x, List.mem_cons_self, hx⟩
        · obtain ⟨x', hx', h'⟩ := ih hl hy; exact ⟨x', List.mem_cons_of_mem _ hx', h'⟩

lemma triS_map {f : CV → Option SV} {g : CV → Option SV} {h : SV → SV} (hfg : ∀ x, g x = (f x).map h)
    (t : CV × CV × CV) : triS g t = (triS f t).map (map3' h) := by
  simp only [triS, hfg]
  rcases f t.1 with _ | a <;> rcases f t.2.1 with _ | b <;> rcases f t.2.2 with _ | c <;> rfl

/-- `ψ` is the shift off the table's keys -/
lemma psi_of_not_key {tab : List (SV × ℕ)} {δ : ℤ × ℤ} {u : SV} (hu : ∀ k ∈ tab.map (·.1), k ≠ u) :
    psi p q tab δ u = shiftV p q δ u := by
  have : tab.find? (fun e => e.1 == u) = none := by
    rw [List.find?_eq_none]; intro e he h
    exact hu e.1 (List.mem_map_of_mem he) (beq_iff_eq.1 h)
  simp only [psi, this, Option.map_none]
  cases u <;> rfl

/-- **The branch theorem, symbolic.** -/
theorem branch_sym (hc : 0 < p + q) {X X' Y : Cap p q} (hFX : F2 X) (hFX' : F2 X') (hFY : F2 Y)
    {SX SX' : List STri} (hSX : capS X = some SX) (hSX' : capS X' = some SX')
    {v : ℕ} {link : List SV} {diag : Bool} {tab : List (SV × ℕ)} {δ : ℤ × ℤ} {Δ : ℤ}
    (hδ : level p q δ = Δ) (hΔ : 0 ≤ Δ)
    (hpatch : cycSetEq ((flatS (.B v) link diag (SX ++ latUpTo p q (Δ + ((p : ℤ) + q)))).map
      (map3' (psi p q tab δ))) (SX' ++ latUpTo p q ((p : ℤ) + q)) = true)
    (hkeys : ∀ k ∈ tab.map (·.1), (∃ i, k = .B i) ∨ (∃ x y, k = .L x y ∧ level p q (x, y) ≤ Δ))
    {w : ℤ × ℤ} {T : ℤ} (hw : level p q w = T) (hT : Δ + ((p : ℤ) + q) < T)
    {S : List STri} (hS : symG X Y w = some S) :
    ∃ S', symG X' Y (w.1 - δ.1, w.2 - δ.2) = some S' ∧
      ∀ t, MemC t ((flatS (.B v) link diag S).map (map3' (psi p q tab δ))) ↔ MemC t S' := by
  have hcT : (p : ℤ) + q < T := by omega
  have hcT' : (p : ℤ) + q < T - Δ := by omega
  have hw' : level p q (w.1 - δ.1, w.2 - δ.2) = T - Δ := by rw [← hw, ← hδ]; simp only [level]; ring
  -- the parts of the parent
  simp only [symG, hw, bottom_eq hFX Y w hcT, hSX] at hS
  rcases hY : Y.faces.mapM (triS (v1S X Y w T)) with _ | SY <;> rw [hY] at hS
  · simp at hS
  obtain rfl := (Option.some.inj hS).symm
  -- the parts of the child
  have hY' : Y.faces.mapM (triS (v1S X' Y (w.1 - δ.1, w.2 - δ.2) (T - Δ))) = some (SY.map (map3' (shiftV p q δ))) := by
    rw [mapM_congr' (g := fun t => (triS (v1S X Y w T) t).map (map3' (shiftV p q δ))), mapM_map_eq, hY]
    · rfl
    intro t ht
    obtain ⟨h1, h2, h3⟩ := hFY.ok t ht
    simp only [triS, v1S_shift (X := X) (X' := X') hc hcT' hΔ hδ hw h1, v1S_shift (X := X) (X' := X') hc hcT' hΔ hδ hw h2,
      v1S_shift (X := X) (X' := X') hc hcT' hΔ hδ hw h3]
    rcases v1S X Y w T t.1 with _ | a <;> rcases v1S X Y w T t.2.1 with _ | b <;>
      rcases v1S X Y w T t.2.2 with _ | c <;> rfl
  refine ⟨SX' ++ SY.map (map3' (shiftV p q δ)) ++ latS p q (T - Δ), ?_, ?_⟩
  · simp only [symG, hw', bottom_eq hFX' Y _ hcT', hSX', hY']
  -- the top cap's faces avoid `B v` and are shifted by `ψ`
  have hSYv : ∀ u ∈ SY, TopV p q T u.1 ∧ TopV p q T u.2.1 ∧ TopV p q T u.2.2 := by
    intro u hu
    obtain ⟨t, ht, htu⟩ := mem_mapM hY hu
    obtain ⟨h1, h2, h3⟩ := triS_some htu
    obtain ⟨o1, o2, o3⟩ := hFY.ok t ht
    exact ⟨v1S_top hc hcT hw o1 h1, v1S_top hc hcT hw o2 h2, v1S_top hc hcT hw o3 h3⟩
  have hnk : ∀ u : SV, (∀ i, u ≠ .B i) → (∀ x y, u = .L x y → Δ < level p q (x, y)) →
      ∀ k ∈ tab.map (·.1), k ≠ u := by
    intro u hB hL k hk hku
    subst hku
    rcases hkeys k hk with ⟨i, rfl⟩ | ⟨x, y, rfl, hl⟩
    · exact hB i rfl
    · have := hL x y rfl; omega
  have htop : ∀ u, TopV p q T u → psi p q tab δ u = shiftV p q δ u := by
    intro u hu
    apply psi_of_not_key
    apply hnk
    · intro i h; subst h; exact hu
    · intro x y h; subst h; simp only [TopV] at hu; omega
  have hhasY : ∀ u ∈ SY, ¬ STri.has u (.B v) = true := by
    intro u hu h
    obtain ⟨a1, a2, a3⟩ := hSYv u hu
    simp only [STri.has, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | h
    · rw [h] at a1; exact a1
    · rw [h] at a2; exact a2
    · rw [h] at a3; exact a3
  -- lattice triangles: no `B`, and above `ΔT` in the upper part
  have hlatB : ∀ u ∈ latS p q T, ¬ STri.has u (.B v) = true := by
    intro u hu h
    rw [latS, mem_latF hc hP_latS] at hu
    obtain ⟨z, sh, -, rfl⟩ := hu
    simp [STri.has, lvT, lv] at h
  have hmidψ : ∀ u ∈ latMid p q (Δ + ((p : ℤ) + q)) T, map3' (psi p q tab δ) u = map3' (shiftV p q δ) u := by
    intro u hu
    obtain ⟨z, sh, rfl, h1, h2, h3⟩ := latMid_above hc hu
    have hv : ∀ z : ℤ × ℤ, Δ < level p q z → psi p q tab δ (lv p q z) = shiftV p q δ (lv p q z) := by
      intro z hz
      apply psi_of_not_key; apply hnk
      · intro i h; simp [lv] at h
      · intro x y h
        simp only [lv, SV.L.injEq] at h
        obtain ⟨h1, h2⟩ := h
        subst h1 h2
        have : level p q ((reduceMod p q z).1, (reduceMod p q z).2) = level p q z := level_reduceMod z
        omega
    simp only [lvT, map3']
    rw [hv _ (by omega), hv _ (by omega), hv _ (by omega)]
  intro t
  -- split both sides
  have hflat : ∀ A : List STri, flatS (.B v) link diag A = A.filter (fun t => !t.has (.B v)) ++ newFaces link diag :=
    fun A => rfl
  have hL : ∀ u, u ∈ latS p q T ↔ u ∈ latUpTo p q (Δ + ((p : ℤ) + q)) ∨ u ∈ latMid p q (Δ + ((p : ℤ) + q)) T :=
    mem_latS_split hc (by omega)
  have hL' : ∀ u, u ∈ latS p q (T - Δ) ↔ u ∈ latUpTo p q ((p : ℤ) + q) ∨ u ∈ latMid p q ((p : ℤ) + q) (T - Δ) :=
    mem_latS_split hc hcT'
  have hupB : ∀ u ∈ latUpTo p q (Δ + ((p : ℤ) + q)), ¬ STri.has u (.B v) = true := by
    intro u hu h
    rw [latUpTo, mem_latF hc hP_latUpTo] at hu
    obtain ⟨z, sh, -, rfl⟩ := hu
    simp [STri.has, lvT, lv] at h
  have hmid' := latMid_shift (T := T) (M := Δ + ((p : ℤ) + q)) hc hδ hΔ le_rfl
  simp only [add_sub_cancel_left] at hmid'
  constructor
  · rintro ⟨u, hu, hut⟩
    rw [List.mem_map] at hu
    obtain ⟨u0, hu0, rfl⟩ := hu
    rw [hflat, List.mem_append, List.mem_filter, List.mem_append, List.mem_append] at hu0
    rcases hu0 with ⟨(hX | hY0) | hlat, hnb⟩ | hnew
    · -- the bottom cap: through the patch
      have : MemC t ((flatS (.B v) link diag (SX ++ latUpTo p q (Δ + ((p : ℤ) + q)))).map
          (map3' (psi p q tab δ))) :=
        ⟨_, List.mem_map.2 ⟨u0, by rw [hflat]; simp [hX, hnb], rfl⟩, hut⟩
      obtain ⟨u', hu', h'⟩ := memC_of_cycSetEq_left hpatch this
      rw [List.mem_append] at hu'
      rcases hu' with h1 | h1
      · exact ⟨u', by simp [h1], h'⟩
      · exact ⟨u', List.mem_append.2 (Or.inr ((hL' u').2 (Or.inl h1))), h'⟩
    · -- the top cap: shifted
      have e : map3' (psi p q tab δ) u0 = map3' (shiftV p q δ) u0 := by
        obtain ⟨a1, a2, a3⟩ := hSYv u0 hY0
        simp only [map3', htop _ a1, htop _ a2, htop _ a3]
      exact ⟨_, List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr (List.mem_map.2 ⟨u0, hY0, rfl⟩)))),
        e ▸ hut⟩
    · rcases (hL u0).1 hlat with hup | hmid
      · have : MemC t ((flatS (.B v) link diag (SX ++ latUpTo p q (Δ + ((p : ℤ) + q)))).map
            (map3' (psi p q tab δ))) :=
          ⟨_, List.mem_map.2 ⟨u0, by rw [hflat]; simp [hup, hnb], rfl⟩, hut⟩
        obtain ⟨u', hu', h'⟩ := memC_of_cycSetEq_left hpatch this
        rw [List.mem_append] at hu'
        rcases hu' with h1 | h1
        · exact ⟨u', by simp [h1], h'⟩
        · exact ⟨u', List.mem_append.2 (Or.inr ((hL' u').2 (Or.inl h1))), h'⟩
      · rw [hmidψ u0 hmid] at hut
        have hm := (hmid' (map3' (shiftV p q δ) u0)).1 ⟨u0, hmid, rfl⟩
        exact ⟨_, List.mem_append.2 (Or.inr ((hL' _).2 (Or.inr hm))), hut⟩
    · have : MemC t ((flatS (.B v) link diag (SX ++ latUpTo p q (Δ + ((p : ℤ) + q)))).map
          (map3' (psi p q tab δ))) :=
        ⟨_, List.mem_map.2 ⟨u0, by rw [hflat]; simp [hnew], rfl⟩, hut⟩
      obtain ⟨u', hu', h'⟩ := memC_of_cycSetEq_left hpatch this
      rw [List.mem_append] at hu'
      rcases hu' with h1 | h1
      · exact ⟨u', by simp [h1], h'⟩
      · exact ⟨u', List.mem_append.2 (Or.inr ((hL' u').2 (Or.inl h1))), h'⟩
  · rintro ⟨u, hu, hut⟩
    rw [List.mem_append, List.mem_append] at hu
    have hpatchR : ∀ u ∈ SX' ++ latUpTo p q ((p : ℤ) + q), CycR u t →
        MemC t ((flatS (.B v) link diag (SX ++ SY ++ latS p q T)).map (map3' (psi p q tab δ))) := by
      intro u hu hut
      obtain ⟨u', hu', h'⟩ := memC_of_cycSetEq_right hpatch ⟨u, hu, hut⟩
      obtain ⟨u0, hu0, rfl⟩ := List.mem_map.1 hu'
      refine ⟨_, List.mem_map.2 ⟨u0, ?_, rfl⟩, h'⟩
      rw [hflat, List.mem_append, List.mem_filter, List.mem_append] at hu0 ⊢
      rcases hu0 with ⟨h1 | h1, hnb⟩ | hnew
      · exact Or.inl ⟨Or.inl (List.mem_append.2 (Or.inl h1)), hnb⟩
      · exact Or.inl ⟨Or.inr ((hL u0).2 (Or.inl h1)), hnb⟩
      · exact Or.inr hnew
    rcases hu with (hX | hY0) | hlat
    · exact hpatchR u (List.mem_append.2 (Or.inl hX)) hut
    · obtain ⟨u0, hu0, rfl⟩ := List.mem_map.1 hY0
      refine ⟨_, List.mem_map.2 ⟨u0, ?_, rfl⟩, ?_⟩
      · rw [hflat, List.mem_append, List.mem_filter]
        exact Or.inl ⟨by simp [hu0], by simpa using hhasY u0 hu0⟩
      · obtain ⟨a1, a2, a3⟩ := hSYv u0 hu0
        simp only [map3', htop _ a1, htop _ a2, htop _ a3]; exact hut
    · rcases (hL' u).1 hlat with hup | hmid
      · exact hpatchR u (List.mem_append.2 (Or.inr hup)) hut
      · obtain ⟨u0, hu0, rfl⟩ := (hmid' u).2 hmid
        refine ⟨_, List.mem_map.2 ⟨u0, ?_, rfl⟩, ?_⟩
        · rw [hflat, List.mem_append, List.mem_filter]
          have hl0 : u0 ∈ latS p q T := (hL u0).2 (Or.inr hu0)
          exact Or.inl ⟨by simp [hl0], by simpa using hlatB u0 hl0⟩
        · rw [hmidψ u0 hu0]; exact hut

end branch

end Tetvol
