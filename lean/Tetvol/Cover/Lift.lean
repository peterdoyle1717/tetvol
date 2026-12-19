import Tetvol.Cover.Moves
import Tetvol.Cover.Struct
import Tetvol.IsoFacts

/-! # The lifting lemmas (spec notes/lean-spec-L7-coverage.md §4)

If the flattening of a 6-net `N` at a vertex of degree 3 or 4 is isomorphic to `netOf F` with `F` well formed, then
some child of `F` (a guarded `ins3` or `unflat`) is isomorphic to `N`. The isomorphism is the given one extended by
the flattened vertex ↦ the new label. -/

namespace Tetvol
open Taut Census TetvolCore.Cover

variable {V : Type*} [LinearOrder V]
set_option linter.unusedSectionVars false

/-- a map injective on the vertices is injective on the faces -/
lemma imgInj {N : Net V} {f : V → ℕ} (hf : Set.InjOn f N.verts) :
    Set.InjOn (Finset.image f) (N.σ : Set (Finset V)) := by
  intro s hs t ht e
  have := (hf.image_eq_image_iff (by exact_mod_cast face_subset_verts hs)
    (by exact_mod_cast face_subset_verts ht)).mp (by rw [← Finset.coe_image, ← Finset.coe_image, e])
  exact_mod_cast this

/-- degrees along a face map -/
lemma deg_map {N : Net V} {M : Net ℕ} {f : V → ℕ} (hf : Set.InjOn f N.verts)
    (hσ : N.σ.image (Finset.image f) = M.σ) {v : V} (hv : v ∈ N.verts) : M.deg (f v) = N.deg v := by
  have hfil : M.σ.filter (f v ∈ ·) = (N.σ.filter (v ∈ ·)).image (Finset.image f) := by
    rw [← hσ]
    ext t
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨s, hsN, rfl⟩, hvt⟩
      refine ⟨s, ⟨hsN, ?_⟩, rfl⟩
      obtain ⟨b, hb, hbv⟩ := Finset.mem_image.mp hvt
      rwa [← hf (face_subset_verts hsN hb) hv hbv]
    · rintro ⟨s, ⟨hsN, hvs⟩, rfl⟩
      exact ⟨⟨s, hsN, rfl⟩, Finset.mem_image_of_mem f hvs⟩
  rw [Net.deg, hfil, Finset.card_image_of_injOn ((imgInj hf).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
  rfl

lemma verts_of_σ {N : Net V} {M : Net ℕ} {f : V → ℕ} (hσ : N.σ.image (Finset.image f) = M.σ) :
    N.verts.image f = M.verts := by
  ext w
  simp only [Net.verts, vertsOf, Finset.mem_image, Finset.mem_biUnion, id, ← hσ]
  constructor
  · rintro ⟨v, ⟨s, hs, hv⟩, rfl⟩; exact ⟨_, ⟨s, hs, rfl⟩, Finset.mem_image_of_mem f hv⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, hw⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact ⟨v, ⟨s, hs, hv⟩, rfl⟩

/-- **Extension of an isomorphism by one vertex.** `N'` is `N` with the faces at `x` replaced by `R`; `M` is `M'`
with the images of `R` replaced by the images of the faces at `x`, `x` going to the new label `w`. -/
theorem netIso_extend {N N' : Net V} {M M' : Net ℕ} {f : V → ℕ} (hf : Set.InjOn f N'.verts)
    (hσ : N'.σ.image (Finset.image f) = M'.σ) {x : V} {w : ℕ} (hw : w ∉ M'.verts)
    {R A : Finset (Finset V)} (hN' : N'.σ = N.σ.filter (x ∉ ·) ∪ R) (hRN : ∀ s ∈ R, s ∉ N.σ)
    (hA : N.σ.filter (x ∈ ·) = A) (hNv : N.verts ⊆ insert x N'.verts)
    (hM : M.σ = (M'.σ \ R.image (Finset.image f)) ∪ A.image (Finset.image (Function.update f x w))) :
    NetIso N M := by
  set g := Function.update f x w
  have hv := verts_of_σ hσ
  have gx : ∀ v, v ≠ x → g v = f v := fun v hv => Function.update_of_ne hv _ _
  have gxx : g x = w := Function.update_self _ _ _
  have hinj : Set.InjOn g N.verts := by
    intro u hu v hv' e
    have hu' := hNv hu
    have hv'' := hNv hv'
    rw [Finset.mem_insert] at hu' hv''
    by_cases hux : u = x <;> by_cases hvx : v = x
    · rw [hux, hvx]
    · exfalso
      rcases hv'' with h | h
      · exact hvx h
      · rw [hux, gxx, gx v hvx] at e
        exact hw (e ▸ hv ▸ Finset.mem_image_of_mem f h)
    · exfalso
      rcases hu' with h | h
      · exact hux h
      · rw [hvx, gxx, gx u hux] at e
        exact hw (e.symm ▸ hv ▸ Finset.mem_image_of_mem f h)
    · rcases hu' with h | h
      · exact absurd h hux
      rcases hv'' with h' | h'
      · exact absurd h' hvx
      rw [gx u hux, gx v hvx] at e
      exact hf h h' e
  refine netIso_of_σ g hinj ?_
  have hRsub : R ⊆ N'.σ := by rw [hN']; exact Finset.subset_union_right
  have hkeep : N.σ.filter (x ∉ ·) = N'.σ \ R := by
    rw [hN', Finset.union_sdiff_right, Finset.sdiff_eq_self_of_disjoint]
    rw [Finset.disjoint_left]
    intro s hs hsR
    exact hRN s hsR (Finset.mem_filter.mp hs).1
  rw [hM, ← Finset.filter_union_filter_not_eq (x ∈ ·) N.σ, Finset.image_union, hA, Finset.union_comm,
    hkeep]
  congr 1
  rw [← hσ, ← Finset.image_sdiff_of_injOn (imgInj hf) hRsub]
  refine Finset.image_congr fun s hs => ?_
  have hs' : s ∈ N.σ.filter (x ∉ ·) := hkeep ▸ hs
  refine Finset.image_congr fun v hvs => gx v ?_
  rintro rfl; exact (Finset.mem_filter.mp hs').2 hvs

/-- a label of a well-formed list is below `n`, so `n` is new -/
lemma WF.notMem {n : ℕ} {F : List Face} (h : WF n F) : n ∉ (netOf F).verts := by
  intro hn
  obtain ⟨t, ht, hnt⟩ := mem_verts_netOf.mp hn
  obtain ⟨l1, l2, l3⟩ := h.lt t ht
  simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hnt
  omega

lemma rot3F (p q r : ℕ) : ({p, q, r} : Finset ℕ) = {r, p, q} := by
  rw [Finset.pair_comm q r, Finset.insert_comm]

/-- **Lifting at a vertex of degree 3.** -/
theorem lift3 {N : Net V} (hN : IsNet N) {x a b c : V} (hs : Star3 N x a b c)
    (habc : ({a, b, c} : Finset V) ∉ N.σ) {n : ℕ} {F : List Face} (hwf : WF n F)
    (hiso : NetIso (N.flat3 x a b c) (netOf F)) : ∃ G ∈ children n F, NetIso N (netOf G) := by
  classical
  obtain ⟨f, hf, -, hσ⟩ := hiso
  obtain ⟨hxa, hxb, hxc, hab, hac, hbc⟩ := hs.1
  have hN'σ := Net.flat3_σ N x a b c
  have habcN' : ({a, b, c} : Finset V) ∈ (N.flat3 x a b c).σ := by rw [hN'σ]; simp
  have hsub := face_subset_verts habcN'
  have ha : a ∈ (N.flat3 x a b c).verts := hsub (by simp)
  have hb : b ∈ (N.flat3 x a b c).verts := hsub (by simp)
  have hc : c ∈ (N.flat3 x a b c).verts := hsub (by simp)
  have hfab : f a ≠ f b := fun e => hab (hf ha hb e)
  have hfac : f a ≠ f c := fun e => hac (hf ha hc e)
  have hfbc : f b ≠ f c := fun e => hbc (hf hb hc e)
  have himg : ({a, b, c} : Finset V).image f ∈ (netOf F).σ := hσ ▸ Finset.mem_image_of_mem _ habcN'
  obtain ⟨t, htF, htri⟩ : ∃ t ∈ F, tri t = ({a, b, c} : Finset V).image f := by
    simpa [σ_netOf] using himg
  have htri' : tri t = {f a, f b, f c} := by rw [htri]; simp [Finset.image_insert]
  -- the degree guards
  obtain ⟨-, da, db, dc⟩ := deg_flat3 hN hs habc
  have guard : ∀ v ∈ tri t, degL F v ≤ 5 := by
    intro v hv
    rw [htri'] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rw [hwf.degL_eq]
    rcases hv with rfl | rfl | rfl
    · rw [deg_map hf hσ ha]; have := hN.maxdeg a; omega
    · rw [deg_map hf hσ hb]; have := hN.maxdeg b; omega
    · rw [deg_map hf hσ hc]; have := hN.maxdeg c; omega
  refine ⟨ins3 n F t, ins3_mem_children hwf htF (guard _ (by simp [tri])) (guard _ (by simp [tri]))
    (guard _ (by simp [tri])), ?_⟩
  refine netIso_extend (R := {{a, b, c}}) (A := {{x, a, b}, {x, b, c}, {x, c, a}}) (w := n) hf hσ hwf.notMem
    hN'σ (by simpa using habc) (Star3.faces_at hN hs) ?_ ?_
  · intro v hv
    rw [verts_flat3 hN hs, Finset.insert_erase (Finset.mem_of_subset (fun _ h => h) (?_ : x ∈ N.verts))]
    · exact hv
    · exact mem_vertsOf.mpr ⟨_, (Star3.mem_σ hN hs).1, by simp⟩
  · have hd := hwf.dist t htF
    rw [σ_ins3 hwf htF, tri_pairs hd.1 hd.2.1 hd.2.2]
    have e1 : (({a, b, c} : Finset V).image f) = tri t := htri.symm
    simp only [Finset.image_singleton, e1, Finset.sdiff_singleton_eq_erase]
    congr 1
    have tt : tri (t.1, t.2.1, t.2.2) = tri (f a, f b, f c) := htri'
    rw [tt, ← tri_pairs hfab hfac hfbc]
    simp only [Finset.image_insert, Finset.image_singleton, Function.update_self,
      Function.update_of_ne (Ne.symm hxa), Function.update_of_ne (Ne.symm hxb), Function.update_of_ne (Ne.symm hxc),
      tri]
    rw [rot3F (f a) (f b) n, rot3F (f b) (f c) n, rot3F (f c) (f a) n]

/-! ## Degree 4 -/

lemma dart_of_memF {t : Face} (hd : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) {a b : ℕ} (ha : a ∈ tri t)
    (hb : b ∈ tri t) (hab : a ≠ b) : hasDart t a b = true ∨ hasDart t b a = true := by
  obtain ⟨t1, t2, t3⟩ := t
  simp only [tri, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all [hasDart]

lemma third_ne {t : Face} (hd : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) {a b : ℕ}
    (h : hasDart t a b = true) : third t a b ≠ a ∧ third t a b ≠ b := by
  obtain ⟨t1, t2, t3⟩ := t
  obtain ⟨h12, h13, h23⟩ := hd
  rcases hasDart_cases h with e | e | e <;> simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl⟩ := e <;>
    simp [third, h12, h13, h23, Ne.symm h12, Ne.symm h13, Ne.symm h23]

lemma third_mem {t : Face} (hd : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) {a b : ℕ}
    (h : hasDart t a b = true) : third t a b ∈ tri t := by
  rw [tri_third hd h]; simp

lemma dart_mem {t : Face} (hd : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) {a b : ℕ}
    (h : hasDart t a b = true) : a ∈ tri t ∧ b ∈ tri t := by
  rw [tri_third hd h]; simp

def quadT (n y z p q : ℕ) : Finset (Finset ℕ) := {{n, y, p}, {n, p, z}, {n, z, q}, {n, q, y}}

lemma quadT_yz (n y z p q : ℕ) : quadT n z y p q = quadT n y z p q := by
  unfold quadT
  rw [Finset.pair_comm p y, Finset.pair_comm z p, Finset.pair_comm y q, Finset.pair_comm q z]
  ext s; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

lemma quadT_pq (n y z p q : ℕ) : quadT n y z q p = quadT n y z p q := by
  unfold quadT
  conv_lhs => rw [Finset.pair_comm y q, Finset.pair_comm q z, Finset.pair_comm z p, Finset.pair_comm p y]
  ext s; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

lemma quad_tri (n y z p q : ℕ) :
    ({tri (n, z, p), tri (n, p, y), tri (n, y, q), tri (n, q, z)} : Finset (Finset ℕ)) = quadT n y z p q := by
  unfold quadT tri
  rw [Finset.pair_comm z p, Finset.pair_comm p y, Finset.pair_comm y q, Finset.pair_comm q z]
  ext s; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

lemma sdiff_pair (S : Finset (Finset ℕ)) (a b : Finset ℕ) : S \ {a, b} = (S.erase a).erase b := by
  rw [Finset.sdiff_insert, Finset.sdiff_singleton_eq_erase, Finset.erase_right_comm]

/-- **Lifting at a vertex of degree 4**, flattened along a free diagonal. -/
theorem lift4 {N : Net V} (hN : IsNet N) {x y p z q : V} (hs : Star4 N x y p z q) (hyz : ¬ N.Adj y z)
    {n : ℕ} {F : List Face} (hwf : WF n F) (hiso : NetIso (N.flatAt x y p z q) (netOf F)) :
    ∃ G ∈ children n F, NetIso N (netOf G) := by
  classical
  obtain ⟨f, hf, -, hσ⟩ := hiso
  obtain ⟨hxy, hxp, hxz, hxq, hyp, hyz', hyq, hpz, hpq, hzq⟩ := hs.1
  have hN'σ := Net.flatAt_σ N x y p z q
  have m1 : ({y, p, z} : Finset V) ∈ (N.flatAt x y p z q).σ := by rw [hN'σ]; simp
  have m2 : ({y, z, q} : Finset V) ∈ (N.flatAt x y p z q).σ := by rw [hN'σ]; simp
  have vy : y ∈ (N.flatAt x y p z q).verts := face_subset_verts m1 (by simp)
  have vp : p ∈ (N.flatAt x y p z q).verts := face_subset_verts m1 (by simp)
  have vz : z ∈ (N.flatAt x y p z q).verts := face_subset_verts m1 (by simp)
  have vq : q ∈ (N.flatAt x y p z q).verts := face_subset_verts m2 (by simp)
  have fyz : f y ≠ f z := fun e => hyz' (hf vy vz e)
  have fyp : f y ≠ f p := fun e => hyp (hf vy vp e)
  have fpz : f p ≠ f z := fun e => hpz (hf vp vz e)
  have fyq : f y ≠ f q := fun e => hyq (hf vy vq e)
  have fzq : f z ≠ f q := fun e => hzq (hf vz vq e)
  have fpq : f p ≠ f q := fun e => hpq (hf vp vq e)
  have inσ : ∀ u ∈ (N.flatAt x y p z q).σ, ∃ t ∈ F, tri t = u.image f := by
    intro u hu
    have : u.image f ∈ (netOf F).σ := hσ ▸ Finset.mem_image_of_mem _ hu
    simpa [σ_netOf] using this
  obtain ⟨t1, ht1, e1⟩ := inσ _ m1
  obtain ⟨t2, ht2, e2⟩ := inσ _ m2
  have e1' : tri t1 = {f y, f p, f z} := by rw [e1]; simp [Finset.image_insert]
  have e2' : tri t2 = {f y, f z, f q} := by rw [e2]; simp [Finset.image_insert]
  -- the only stored faces at the edge `f y, f z` are `t1, t2`
  have edge : ∀ s ∈ F, f y ∈ tri s → f z ∈ tri s → s = t1 ∨ s = t2 := by
    intro s hsF hys hzs
    have : tri s ∈ (netOf F).σ := by
      rw [σ_netOf]; exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hsF)
    rw [← hσ] at this
    obtain ⟨u, hu, hus⟩ := Finset.mem_image.mp this
    have back : ∀ v ∈ (N.flatAt x y p z q).verts, f v ∈ tri s → v ∈ u := by
      intro v hv hvs
      rw [← hus] at hvs
      obtain ⟨v0, hv0, e⟩ := Finset.mem_image.mp hvs
      rwa [← hf (face_subset_verts hu hv0) hv e]
    have hyu := back y vy hys
    have hzu := back z vz hzs
    rw [hN'σ] at hu
    rcases Finset.mem_union.mp hu with hu | hu
    · exact absurd ⟨hyz', u, (Finset.mem_filter.mp hu).1, hyu, hzu⟩ hyz
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact Or.inl (hwf.triInj s hsF t1 ht1 (by rw [← hus, e1]))
      · exact Or.inr (hwf.triInj s hsF t2 ht2 (by rw [← hus, e2]))
  -- the edge in increasing order
  obtain ⟨y', z', hyz'', hcase⟩ : ∃ y' z' : ℕ, y' < z' ∧ ((y' = f y ∧ z' = f z) ∨ (y' = f z ∧ z' = f y)) := by
    rcases lt_or_gt_of_ne fyz with h | h
    · exact ⟨f y, f z, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨f z, f y, h, Or.inr ⟨rfl, rfl⟩⟩
  have toyz : ∀ s, y' ∈ tri s → z' ∈ tri s → f y ∈ tri s ∧ f z ∈ tri s := by
    intro s h1 h2
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h1, h2⟩
    · exact ⟨h2, h1⟩
  have fromyz : ∀ v, v = f y ∨ v = f z → v = y' ∨ v = z' := by
    intro v hv; rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have hy1 : y' ∈ tri t1 ∧ z' ∈ tri t1 := by
    rw [e1']; rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  -- the two stored faces carry opposite darts on the edge
  obtain ⟨g1, g2, hg1, hg2, hd1, hd2, hpair⟩ : ∃ g1 g2, g1 ∈ F ∧ g2 ∈ F ∧ hasDart g1 y' z' = true ∧
      hasDart g2 z' y' = true ∧ ((g1 = t1 ∧ g2 = t2) ∨ (g1 = t2 ∧ g2 = t1)) := by
    have opp : ∀ {a b}, hasDart t1 a b = true → ∃ g ∈ F, hasDart g b a = true := by
      intro a b h
      have c := hwf.dart t1 ht1 a b h
      by_contra hno; push Not at hno
      rw [List.countP_eq_zero.mpr (fun g hg => by simpa using hno g hg)] at c; exact absurd c (by decide)
    have isT2 : ∀ {a b}, hasDart t1 a b = true → (a = y' ∧ b = z' ∨ a = z' ∧ b = y') →
        ∀ g ∈ F, hasDart g b a = true → g = t2 := by
      intro a b h hab g hg hg'
      have hm := dart_mem (hwf.dist g hg) hg'
      have hm' : y' ∈ tri g ∧ z' ∈ tri g := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hm.2, hm.1⟩
        · exact hm
      obtain ⟨h1, h2⟩ := toyz g hm'.1 hm'.2
      rcases edge g hg h1 h2 with rfl | rfl
      · exact (not_both_darts (hwf.dist g hg) h hg').elim
      · rfl
    rcases dart_of_memF (hwf.dist t1 ht1) hy1.1 hy1.2 (ne_of_lt hyz'') with h | h
    · obtain ⟨g, hg, hg'⟩ := opp h
      exact ⟨t1, g, ht1, hg, h, hg', Or.inl ⟨rfl, isT2 h (Or.inl ⟨rfl, rfl⟩) g hg hg'⟩⟩
    · obtain ⟨g, hg, hg'⟩ := opp h
      exact ⟨g, t1, hg, ht1, hg', h, Or.inr ⟨isT2 h (Or.inr ⟨rfl, rfl⟩) g hg hg', rfl⟩⟩
  -- the opposite vertices
  have opv : ∀ {g : Face} {a b : ℕ}, g ∈ F → hasDart g a b = true → (a = y' ∧ b = z' ∨ a = z' ∧ b = y') →
      (g = t1 → third g y' z' = f p) ∧ (g = t2 → third g y' z' = f q) := by
    intro g a b hg hd hab
    have hd' : hasDart g y' z' = true ∨ hasDart g z' y' = true := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hd]
    have key : third g y' z' ∈ tri g ∧ third g y' z' ≠ y' ∧ third g y' z' ≠ z' := by
      rcases hd' with h | h
      · exact ⟨third_mem (hwf.dist g hg) h, third_ne (hwf.dist g hg) h⟩
      · rw [third_comm]; exact ⟨third_mem (hwf.dist g hg) h, (third_ne (hwf.dist g hg) h).symm⟩
    obtain ⟨km, k1, k2⟩ := key
    refine ⟨fun e => ?_, fun e => ?_⟩
    · subst e; rw [e1'] at km; simp only [Finset.mem_insert, Finset.mem_singleton] at km
      rcases km with h | h | h
      · rcases fromyz _ (Or.inl h) with h' | h' <;> contradiction
      · exact h
      · rcases fromyz _ (Or.inr h) with h' | h' <;> contradiction
    · subst e; rw [e2'] at km; simp only [Finset.mem_insert, Finset.mem_singleton] at km
      rcases km with h | h | h
      · rcases fromyz _ (Or.inl h) with h' | h' <;> contradiction
      · rcases fromyz _ (Or.inr h) with h' | h' <;> contradiction
      · exact h
  have P1 := opv hg1 hd1 (Or.inl ⟨rfl, rfl⟩)
  have P2 := opv hg2 hd2 (Or.inr ⟨rfl, rfl⟩)
  have hPQ : (third g1 y' z' = f p ∧ third g2 y' z' = f q) ∨ (third g1 y' z' = f q ∧ third g2 y' z' = f p) := by
    rcases hpair with ⟨e, e'⟩ | ⟨e, e'⟩
    · exact Or.inl ⟨P1.1 e, P2.2 e'⟩
    · exact Or.inr ⟨P1.2 e, P2.1 e'⟩
  -- the degree guards
  obtain ⟨-, dp, dq⟩ := deg_flatAt hN hs hyz
  have gp : degL F (f p) ≤ 5 := by
    rw [hwf.degL_eq, deg_map hf hσ vp]; have := hN.maxdeg p; omega
  have gq : degL F (f q) ≤ 5 := by
    rw [hwf.degL_eq, deg_map hf hσ vq]; have := hN.maxdeg q; omega
  have g1d : degL F (third g1 y' z') ≤ 5 := by rcases hPQ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have g2d : degL F (third g2 y' z') ≤ 5 := by rcases hPQ with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  refine ⟨_, unflat_mem_children hwf hg1 hg2 hyz'' hd1 hd2 g1d g2d, ?_⟩
  refine netIso_extend (R := {{y, p, z}, {y, z, q}}) (A := {{x, y, p}, {x, p, z}, {x, z, q}, {x, q, y}})
    (w := n) hf hσ hwf.notMem hN'σ ?_ (Star4.faces_at hN hs) ?_ ?_
  · intro s hsR hsN
    simp only [Finset.mem_insert, Finset.mem_singleton] at hsR
    rcases hsR with rfl | rfl
    · exact hyz ⟨hyz', _, hsN, by simp, by simp⟩
    · exact hyz ⟨hyz', _, hsN, by simp, by simp⟩
  · intro v hv
    rw [verts_flatAt hN hs, Finset.insert_erase (show x ∈ N.verts from mem_vertsOf.mpr ⟨_, (Star4.mem_σ hN hs).1, by simp⟩)]
    exact hv
  · rw [σ_unflat hwf hg1 hg2 hd1 hd2, quad_tri]
    simp only [Finset.image_insert, Finset.image_singleton, ← e1, ← e2]
    have hsd : (netOf F).σ \ {tri t1, tri t2} = (((netOf F).σ.erase (tri g1)).erase (tri g2)) := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact sdiff_pair _ _ _
      · rw [Finset.pair_comm]; exact sdiff_pair _ _ _
    rw [hsd]
    congr 1
    simp only [Function.update_self, Function.update_of_ne (Ne.symm hxy), Function.update_of_ne (Ne.symm hxp),
      Function.update_of_ne (Ne.symm hxz), Function.update_of_ne (Ne.symm hxq)]
    change quadT _ _ _ _ _ = quadT n (f y) (f z) (f p) (f q)
    rcases hPQ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [quadT_yz, quadT_pq]

end Tetvol
