import Tetvol.Bridge.Net
import Tetvol.RelabelOn
import Tetvol.RelabelCone
import Tetvol.Cover.Iso
import Chambers.SixNet.Upper.Audit180

/-! # Circumference is invariant under net isomorphism (spec notes/lean-spec-L7-coverage.md §5, "Transfer")

For Chambers 6-nets `N`, `M` with `Census.NetIso (toT N) (toT M)` along `g`, one sign `ε = ±1` relates every face of
`N`, carried by `g`, to its partner in `M` (`orient_sign`, from the global sign `relabelOn_chain_eq_pm`): a rotation
when `ε = 1`, a reversal when `ε = -1`. A balanced row `r` of `N` with winding `Q` gives the balanced row `g ∘ r` of
`M` with winding `ε · Q` carried over, of the same length; so `balLen` is equal (`balLen_eq_of_netIso`). Faces are
used as supplied; nothing tests or flips an orientation. -/

namespace Tetvol.Bridge
open Taut Classical Chambers

variable {n m : ℕ}

/-- a triple carried by a vertex map -/
def map3 (g : Fin n → Fin m) (f : Tri n) : Tri m := (g f.1, g f.2.1, g f.2.2)

lemma tri_map3 (g : Fin n → Fin m) (f : Tri n) : tri (map3 g f) = (tri f).image g := by
  obtain ⟨a, b, c⟩ := f
  simp [tri, map3, Finset.image_insert, Finset.image_singleton]

lemma ori_a (a b c : Fin m) : (ori a b c : Chain (Fin m)) = -ori a c b := by rw [ori_swap23 a b c, neg_neg]
lemma ori_b (a b c : Fin m) : (ori a b c : Chain (Fin m)) = -ori b a c := by rw [ori_swap12 a b c, neg_neg]
lemma ori_c (a b c : Fin m) : (ori a b c : Chain (Fin m)) = ori c a b := ori_cycle c a b
lemma ori_d (a b c : Fin m) : (ori a b c : Chain (Fin m)) = ori b c a := (ori_cycle a b c).symm
lemma ori_e (a b c : Fin m) : (ori a b c : Chain (Fin m)) = -ori c b a := by
  rw [ori_swap23 c a b, neg_neg]; exact ori_cycle c a b

/-- two triples of distinct vertices on one vertex set: one is the other up to `faceMatch` -/
lemma ori_eq_faceMatch_smul {x y z p q r : Fin m} (hp : p ≠ q ∧ q ≠ r ∧ r ≠ p) (hx : x ≠ y ∧ y ≠ z ∧ z ≠ x)
    (h : tri (x, y, z) = tri (p, q, r)) :
    (ori x y z : Chain (Fin m)) = faceMatch (x, y, z) (p, q, r) • ori p q r := by
  obtain ⟨hpq, hqr, hrp⟩ := hp
  obtain ⟨hxy, hyz, hzx⟩ := hx
  have mx : x ∈ tri (p, q, r) := h ▸ by simp [tri]
  have my : y ∈ tri (p, q, r) := h ▸ by simp [tri]
  have mz : z ∈ tri (p, q, r) := h ▸ by simp [tri]
  simp only [tri, Finset.mem_insert, Finset.mem_singleton] at mx my mz
  rcases mx with rfl | rfl | rfl <;> rcases my with rfl | rfl | rfl <;> rcases mz with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy | exact absurd rfl hyz | exact absurd rfl hzx
    | skip
  all_goals simp only [faceMatch, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
  all_goals simp_all only [Ne.symm, ne_eq, not_false_eq_true, and_self, and_false, false_and, or_false,
    and_true, or_true, if_true, if_false, one_smul, neg_smul]
  all_goals first
    | simp
    | exact ori_a _ _ _ | exact ori_b _ _ _ | exact ori_c _ _ _ | exact ori_d _ _ _ | exact ori_e _ _ _

variable (N : Chambers.Net n) (M : Chambers.Net m)

/-- every face of `N` has a partner in `M` on the image vertex set -/
lemma exists_partner {g : Fin n → Fin m} (hσ : (toT N).σ.image (Finset.image g) = (toT M).σ) {f : Tri n}
    (hf : f ∈ N.faces) : ∃ f' ∈ M.faces, tri f' = (tri f).image g := by
  have : (tri f).image g ∈ (toT M).σ := hσ ▸ Finset.mem_image_of_mem _ ((mem_σ_toT N).mpr ⟨f, hf, rfl⟩)
  exact (mem_σ_toT M).mp this

/-- every face of `M` is the partner of a face of `N` -/
lemma exists_preimage {g : Fin n → Fin m} (hσ : (toT N).σ.image (Finset.image g) = (toT M).σ) {f' : Tri m}
    (hf' : f' ∈ M.faces) : ∃ f ∈ N.faces, tri f' = (tri f).image g := by
  have : tri f' ∈ (toT N).σ.image (Finset.image g) := hσ ▸ (mem_σ_toT M).mpr ⟨f', hf', rfl⟩
  obtain ⟨s, hs, hse⟩ := Finset.mem_image.mp this
  obtain ⟨f, hf, rfl⟩ := (mem_σ_toT N).mp hs
  exact ⟨f, hf, hse.symm⟩

/-- **One orientation sign.** Every face of `N`, carried by `g`, is its partner (`ε = 1`) or its partner reversed
(`ε = -1`), with the same `ε` for all faces. -/
theorem orient_sign (hN : N.SixNet) (hM : M.SixNet) {g : Fin n → Fin m} (hg : Function.Injective g)
    (hσ : (toT N).σ.image (Finset.image g) = (toT M).σ) :
    ∃ ε : ℤ, ε * ε = 1 ∧ ∀ f ∈ N.faces, ∀ f' ∈ M.faces, tri f' = (tri f).image g →
      faceMatch (map3 g f) f' = ε := by
  have key : ∀ ε : ℤ, relabelOn g (toT N).chain = ε • (toT M).chain → ∀ f ∈ N.faces, ∀ f' ∈ M.faces,
      tri f' = (tri f).image g → faceMatch (map3 g f) f' = ε := by
    intro ε hrel f hf f' hf' ht
    obtain ⟨a, b, c⟩ := f
    obtain ⟨hab, hbc, hca⟩ := N.distinct _ hf
    have hd' := M.distinct f' hf'
    have hsN : tri (a, b, c) ∈ (toT N).chain.support := by
      rw [Net.support_chain (isNet_toT N hN).distinct (isNet_toT N hN).inj]
      exact (mem_σ_toT N).mpr ⟨_, hf, rfl⟩
    have h1 := relabelOn_apply_image (f := g) hg.injOn hsN
    rw [Net.chain_apply_tri (isNet_toT N hN).inj ((mem_toT N).mpr hf)] at h1
    have hso : tri (a, b, c) ∈ (ori a b c : Chain (Fin n)).support := by
      rw [Finsupp.mem_support_iff]
      intro h0
      have := natAbs_ori_apply hab (Ne.symm hca) hbc
      rw [show ({a, b, c} : Finset (Fin n)) = tri (a, b, c) from rfl, h0] at this
      simp at this
    have h2 := relabelOn_apply_image (f := g) hg.injOn hso
    rw [relabelOn_ori] at h2
    have h3 : (toT M).chain ((tri (a, b, c)).image g) = ori f'.1 f'.2.1 f'.2.2 ((tri (a, b, c)).image g) := by
      rw [← ht]; exact Net.chain_apply_tri (isNet_toT M hM).inj ((mem_toT M).mpr hf')
    rw [hrel, Finsupp.smul_apply, smul_eq_mul, h3] at h1
    have hx : g a ≠ g b ∧ g b ≠ g c ∧ g c ≠ g a := ⟨hg.ne hab, hg.ne hbc, hg.ne hca⟩
    have htx : tri (g a, g b, g c) = tri f' := by
      rw [ht]; exact tri_map3 g (a, b, c)
    obtain ⟨p, q, r⟩ := f'
    have hperm := congrArg (fun X : Chain (Fin m) => X ((tri (a, b, c)).image g))
      (ori_eq_faceMatch_smul hd' hx htx)
    simp only [Finsupp.smul_apply, smul_eq_mul] at hperm
    have hc : ori p q r ((tri (a, b, c)).image g) ≠ 0 := by
      intro h0
      have := natAbs_ori_apply hd'.1 (Ne.symm hd'.2.2) hd'.2.1
      rw [show ({p, q, r} : Finset (Fin m)) = tri (p, q, r) from rfl, ht, h0] at this
      simp at this
    have : faceMatch (g a, g b, g c) (p, q, r) * ori p q r ((tri (a, b, c)).image g) =
        ε * ori p q r ((tri (a, b, c)).image g) := by
      rw [← hperm, h2, ← h1]
    exact mul_right_cancel₀ hc this
  rcases relabelOn_chain_eq_pm (isNet_toT N hN) (isNet_toT M hM) hg.injOn hσ with h | h
  · exact ⟨1, by norm_num, key 1 (by rw [h, one_smul])⟩
  · exact ⟨-1, by norm_num, key (-1) (by rw [h, neg_one_smul])⟩

/-! ## Transport of a balanced row -/

lemma edgeVec_map {g : Fin n → Fin m} (hg : Function.Injective g) (a b u w : Fin n) :
    edgeVec (g a) (g b) (g u, g w) = edgeVec a b (u, w) := by
  simp only [edgeVec, Prod.mk.injEq, hg.eq_iff]

lemma bdry_map3 {g : Fin n → Fin m} (hg : Function.Injective g) (f : Tri n) (u w : Fin n) :
    Tri.bdry (map3 g f) (g u, g w) = Tri.bdry f (u, w) := by
  obtain ⟨a, b, c⟩ := f
  simp only [map3, SixNetLower.bdry_mk, edgeVec_map hg]

lemma walkChain_map {g : Fin n → Fin m} (hg : Function.Injective g) {c : ℕ} (r : Fin c → Fin n) (u w : Fin n) :
    Net.walkChain (g ∘ r) (g u, g w) = Net.walkChain r (u, w) := by
  simp only [Net.walkChain, Function.comp_apply, edgeVec_map hg]

lemma rowLen_map {g : Fin n → Fin m} (hg : Function.Injective g) {c : ℕ} (r : Fin c → Fin n) :
    Net.rowLen (g ∘ r) = Net.rowLen r := by
  simp only [Net.rowLen, Function.comp_apply, hg.ne_iff]

section transport

variable {N M} {g : Fin n → Fin m} (hg : Function.Injective g) (hsurj : Function.Surjective g)
  (hσ : (toT N).σ.image (Finset.image g) = (toT M).σ) {ε : ℤ} (hε : ε * ε = 1)
  (hs : ∀ f ∈ N.faces, ∀ f' ∈ M.faces, tri f' = (tri f).image g → faceMatch (map3 g f) f' = ε)
include hg hσ

omit hσ in
lemma partner_unique {f₁ f₂ : Tri n} (h₁ : f₁ ∈ N.faces) (h₂ : f₂ ∈ N.faces)
    (h : (tri f₁).image g = (tri f₂).image g) : f₁ = f₂ :=
  N.face_eq_of_verts h₁ h₂ (Finset.image_injective hg h)

omit hσ in
include hε hs in
lemma bdry_partner {f : Tri n} (hf : f ∈ N.faces) {f' : Tri m} (hf' : f' ∈ M.faces)
    (ht : tri f' = (tri f).image g) (u w : Fin n) : Tri.bdry f' (g u, g w) = ε * Tri.bdry f (u, w) := by
  have hfm := hs f hf f' hf' ht
  have hne : faceMatch (map3 g f) f' ≠ 0 := by rw [hfm]; rintro rfl; simp at hε
  have h := SixNetLower.bdry_of_faceMatch hne (g u, g w)
  rw [bdry_map3 hg, hfm] at h
  rw [h, ← mul_assoc, hε, one_mul]

/-- the carried winding -/
noncomputable def windQ (g : Fin n → Fin m) (ε : ℤ) (Q : Tri n → ℤ) (x : Tri m) : ℤ :=
  ε * ∑ f ∈ N.faces.toFinset, if (tri f).image g = tri x then Q f else 0

omit hσ in
lemma windQ_partner (Q : Tri n → ℤ) {f : Tri n} (hf : f ∈ N.faces) {f' : Tri m}
    (ht : tri f' = (tri f).image g) : windQ (N := N) g ε Q f' = ε * Q f := by
  unfold windQ
  rw [Finset.sum_eq_single_of_mem f (List.mem_toFinset.mpr hf) ?_, if_pos ht.symm]
  intro f₂ hf₂ hne
  rw [if_neg]
  intro h
  exact hne (N.face_eq_of_verts (List.mem_toFinset.mp hf₂) hf (Finset.image_injective hg (h.trans ht)))

include hsurj hε hs in
lemma isWinding_map {c : ℕ} {r : Fin c → Fin n} {Q : Tri n → ℤ} (hQ : N.IsWinding r Q) :
    M.IsWinding (g ∘ r) (windQ (N := N) g ε Q) := by
  rintro ⟨a, b⟩
  obtain ⟨u, rfl⟩ := hsurj a
  obtain ⟨w, rfl⟩ := hsurj b
  rw [walkChain_map hg, ← hQ (u, w)]
  symm
  refine Finset.sum_bij' (fun f hf => (exists_partner N M hσ (List.mem_toFinset.mp hf)).choose)
    (fun f' hf' => (exists_preimage N M hσ (List.mem_toFinset.mp hf')).choose) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    exact List.mem_toFinset.mpr (exists_partner N M hσ (List.mem_toFinset.mp hf)).choose_spec.1
  · intro f' hf'
    exact List.mem_toFinset.mpr (exists_preimage N M hσ (List.mem_toFinset.mp hf')).choose_spec.1
  · intro f hf
    have hf₀ := List.mem_toFinset.mp hf
    set f' := (exists_partner N M hσ hf₀).choose
    have h1 := (exists_partner N M hσ hf₀).choose_spec
    have h2 := (exists_preimage N M hσ h1.1).choose_spec
    exact partner_unique hg h2.1 hf₀ (h2.2.symm.trans h1.2)
  · intro f' hf'
    have hf₀ := List.mem_toFinset.mp hf'
    have h2 := (exists_preimage N M hσ hf₀).choose_spec
    have h1 := (exists_partner N M hσ h2.1).choose_spec
    exact M.face_eq_of_verts h1.1 hf₀ (h1.2.trans h2.2.symm)
  · intro f hf
    have hf₀ := List.mem_toFinset.mp hf
    have h1 := (exists_partner N M hσ hf₀).choose_spec
    rw [windQ_partner hg Q hf₀ h1.2, bdry_partner hg hε hs hf₀ h1.1 h1.2]
    rw [show ε * Q f * (ε * Tri.bdry f (u, w)) = (ε * ε) * (Q f * Tri.bdry f (u, w)) by ring, hε, one_mul]

lemma deficit_map (v : Fin n) : M.deficit (g v) = N.deficit v := by
  unfold Net.deficit
  rw [← deg_toT, ← deg_toT]
  congr 2
  unfold Net.deg
  rw [← hσ, Finset.filter_image, Finset.card_image_of_injective _ (Finset.image_injective hg)]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_image, hg.eq_iff, exists_eq_right]

lemma isRow_map {c : ℕ} {r : Fin c → Fin n} (hr : N.IsRow r) : M.IsRow (g ∘ r) := by
  intro i
  rcases hr i with h | h
  · exact Or.inl (by simp [h])
  · right
    obtain ⟨hf, hd⟩ := N.faceOf_spec h
    obtain ⟨f', hf', ht⟩ := exists_partner N M hσ hf
    obtain ⟨hu, hw⟩ := Tri.mem_verts_of_mem_dirEdges hd
    have key : ∀ f : Tri n, (f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) → ∀ u w, (u, w) ∈ Tri.dirEdges f → u ≠ w := by
      rintro ⟨a, b, c⟩ ⟨h1, h2, h3⟩ u w h
      simp only [Tri.dirEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hne : r i ≠ r (next i) := key _ (N.distinct _ hf) _ _ hd
    have hu' : g (r i) ∈ tri f' := by rw [ht]; exact Finset.mem_image_of_mem g hu
    have hw' : g (r (next i)) ∈ tri f' := by rw [ht]; exact Finset.mem_image_of_mem g hw
    rcases dart_of_mem (M.distinct f' hf') hu' hw' (hg.ne hne) with h' | h'
    · exact M.mem_dirEdges_of_mem_face hf' h'
    · exact M.dirEdges_symm _ (M.mem_dirEdges_of_mem_face hf' h')

include hsurj hε in
lemma levelSet_map {c : ℕ} (r : Fin c → Fin n) (Q : Tri n → ℤ) (ℓ : ℤ) :
    M.levelSet (g ∘ r) (windQ (N := N) g ε Q) (ε * ℓ) = (N.levelSet r Q ℓ).map ⟨g, hg⟩ := by
  ext w
  obtain ⟨v, rfl⟩ := hsurj w
  simp only [Net.levelSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
    Function.Embedding.coeFn_mk, hg.eq_iff, exists_eq_right, hg.ne_iff]
  refine and_congr_right fun _ => ⟨fun h f hf hv => ?_, fun h f' hf' hv => ?_⟩
  · obtain ⟨f', hf', ht⟩ := exists_partner N M hσ hf
    have hv' : g v ∈ Tri.verts f' := by
      rw [← tri_eq_verts, ht]; exact Finset.mem_image_of_mem g hv
    have := h f' hf' hv'
    rw [windQ_partner hg Q hf ht] at this
    have := congrArg (ε * ·) this
    simp only [← mul_assoc, hε, one_mul] at this
    exact this
  · obtain ⟨f, hf, ht⟩ := exists_preimage N M hσ hf'
    have hv' : v ∈ Tri.verts f := by
      rw [← tri_eq_verts] at hv ⊢
      rw [ht, Finset.mem_image] at hv
      obtain ⟨x, hx, hxv⟩ := hv
      rwa [← hg hxv]
    rw [windQ_partner hg Q hf ht, h f hf hv']

include hsurj hε hs in
lemma balanced_map {c : ℕ} {r : Fin c → Fin n} (hb : N.Balanced r) : M.Balanced (g ∘ r) := by
  obtain ⟨hr, Q, hQ, hlev⟩ := hb
  refine ⟨isRow_map hg hσ hr, windQ (N := N) g ε Q, isWinding_map hg hsurj hσ hε hs hQ, fun ℓ' => ?_⟩
  have hℓ : ℓ' = ε * (ε * ℓ') := by rw [← mul_assoc, hε, one_mul]
  rw [hℓ, levelSet_map hg hsurj hσ hε, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, deficit_map hg hσ]
  exact hlev _

include hsurj hε hs in
lemma balLen_le_map : M.balLen ≤ N.balLen := by
  unfold Net.balLen
  refine le_iInf₂ fun k ⟨c, r, hb, hk⟩ => ?_
  have h := R180.balLen_le_rowLen (balanced_map hg hsurj hσ hε hs hb)
  rw [rowLen_map hg, hk] at h
  unfold Net.balLen at h
  exact h

end transport

/-! ## The theorem -/

theorem balLen_le_of_netIso (hN : N.SixNet) (hM : M.SixNet) (h : Census.NetIso (toT N) (toT M)) :
    M.balLen ≤ N.balLen := by
  obtain ⟨g, hinj, himg, hσ⟩ := h
  have hg : Function.Injective g := fun a b hab =>
    hinj (by simp [verts_toT]) (by simp [verts_toT]) hab
  have hsurj : Function.Surjective g := by
    intro w
    have : w ∈ (toT N).verts.image g := by rw [himg, verts_toT]; exact Finset.mem_univ _
    obtain ⟨v, -, hv⟩ := Finset.mem_image.mp this
    exact ⟨v, hv⟩
  obtain ⟨ε, hε, hs⟩ := orient_sign N M hN hM hg hσ
  exact balLen_le_map hg hsurj hσ hε hs

/-- **Circumference is invariant under net isomorphism**, orientation-preserving or reversing. -/
theorem balLen_eq_of_netIso (hN : N.SixNet) (hM : M.SixNet) (h : Census.NetIso (toT N) (toT M)) :
    N.balLen = M.balLen := by
  haveI : Nonempty (Fin n) := N.connected.nonempty
  exact le_antisymm (balLen_le_of_netIso M N hM hN h.symm) (balLen_le_of_netIso N M hN hM h)

/-! ## The mirror image -/

/-- a face reversed -/
def rev3 (f : Tri n) : Tri n := (f.1, f.2.2, f.2.1)

lemma tri_rev3 (f : Tri n) : tri (rev3 f) = tri f := by
  obtain ⟨a, b, c⟩ := f
  ext x; simp only [tri, rev3, Finset.mem_insert, Finset.mem_singleton]; tauto

/-- a net and its mirror image (every face reversed) are isomorphic along the identity -/
lemma netIso_rev (N N' : Chambers.Net n) (h : N'.faces = N.faces.map rev3) : Census.NetIso (toT N) (toT N') := by
  have hσ : (toT N').σ = (toT N).σ := by
    rw [σ_toT, σ_toT, h]
    ext s
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨f, hf, (tri_rev3 f).symm⟩
    · rintro ⟨f, hf, rfl⟩; exact ⟨rev3 f, ⟨f, hf, rfl⟩, tri_rev3 f⟩
  refine ⟨id, Set.injOn_id _, ?_, ?_⟩
  · rw [Finset.image_id, Net.verts, Net.verts, hσ]
  · rw [show (Finset.image (id : Fin n → Fin n)) = id from funext fun s => Finset.image_id, Finset.image_id, hσ]

end Tetvol.Bridge
