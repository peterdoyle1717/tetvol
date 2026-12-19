import Tetvol.Handoff.Trans
import Tetvol.Cover.Transfer

/-! # Carrying a tube along an isomorphism of nets (spec notes/lean-spec-L8-handoff.md §3, S3(c))

`Carry N M g s`: the bijection `g` carries the faces of `N` to those of `M`, all with one sign `s`. A tube, its closed pieces and
an end map go along. `exists_carry`: two isomorphic Chambers 6-nets have one. -/

namespace Tetvol.Handoff
open Chambers Chambers.Tube TetvolCore Tetvol.Bridge

variable {n n' k : ℕ} {N : Chambers.Net n} {M : Chambers.Net n'} {a b T T' : ℕ} {ε ε' s : ℤ} {τ : ℤ × ℤ}

/-- `g` carries `N` to `M`, with the sign `s` -/
structure Carry (N : Chambers.Net n) (M : Chambers.Net n') (g : Fin n → Fin n') (s : ℤ) : Prop where
  inj : Function.Injective g
  surj : Function.Surjective g
  sign : s = 1 ∨ s = -1
  fwd : ∀ f ∈ N.faces, ∃ f' ∈ M.faces, faceMatch (map3 g f) f' = s
  bwd : ∀ f' ∈ M.faces, ∃ f ∈ N.faces, faceMatch (map3 g f) f' = s
  deg : ∀ v, (Chambers.linkOf M.faces (g v)).length = (Chambers.linkOf N.faces v).length

lemma exists_carry (hN : N.SixNet) (hM : M.SixNet) (h : Census.NetIso (toT N) (toT M)) : ∃ g s, Carry N M g s := by
  obtain ⟨g, hg, hv, hσ⟩ := h
  rw [verts_toT, Finset.coe_univ, Set.injOn_univ] at hg
  rw [verts_toT, verts_toT] at hv
  have hsurj : Function.Surjective g := fun w => by
    obtain ⟨v, -, hv⟩ := Finset.mem_image.mp (hv ▸ Finset.mem_univ w : w ∈ Finset.univ.image g)
    exact ⟨v, hv⟩
  obtain ⟨s, hs, h⟩ := orient_sign N M hN hM hg hσ
  refine ⟨g, s, hg, hsurj, ?_, ?_, ?_, ?_⟩
  · exact mul_self_eq_one_iff.mp hs
  · intro f hf
    obtain ⟨f', hf', ht⟩ := exists_partner N M hσ hf
    exact ⟨f', hf', h f hf f' hf' ht⟩
  · intro f' hf'
    obtain ⟨f, hf, ht⟩ := exists_preimage N M hσ hf'
    exact ⟨f, hf, h f hf f' hf' ht⟩
  · intro v
    rw [← deg_toT, ← deg_toT]
    unfold Net.deg
    rw [← hσ, Finset.filter_image, Finset.card_image_of_injective _ (Finset.image_injective hg)]
    congr 1
    ext t
    simp [hg.eq_iff]

lemma fm_rot (t : Tri k) (p q r : Fin k) : faceMatch t (q, r, p) = faceMatch t (p, q, r) := by
  obtain ⟨x, y, z⟩ := t
  simp only [faceMatch, List.mem_cons, List.not_mem_nil, or_false]
  exact if_congr (by tauto) rfl (if_congr (by tauto) rfl rfl)

lemma fm_swap (t : Tri k) {p q r : Fin k} (h1 : p ≠ q) (h2 : q ≠ r) (h3 : r ≠ p) :
    faceMatch t (p, r, q) = -faceMatch t (p, q, r) := by
  obtain ⟨x, y, z⟩ := t
  have c1 : (x, y, z) ∈ [(p, q, r), (q, r, p), (r, p, q)] → (x, y, z) ∉ [(p, r, q), (r, q, p), (q, p, r)] := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> simp [h1, h2, h3, h1.symm, h2.symm, h3.symm]
  simp only [faceMatch]
  by_cases k1 : (x, y, z) ∈ [(p, q, r), (q, r, p), (r, p, q)]
  · rw [if_neg (c1 k1), if_pos k1, if_pos k1]
  · by_cases k2 : (x, y, z) ∈ [(p, r, q), (r, q, p), (q, p, r)]
    · rw [if_pos k2, if_neg k1, if_pos k2]; rfl
    · rw [if_neg k2, if_neg k1, if_neg k1, if_neg k2]; rfl

lemma fm_inj {g : Fin n → Fin n'} (hg : Function.Injective g) (x y z p q r : Fin n) :
    faceMatch (g x, g y, g z) (g p, g q, g r) = faceMatch (x, y, z) (p, q, r) := by
  simp only [faceMatch, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, hg.eq_iff]

/-- the sign of a triple against the image of a face -/
lemma match_map {g : Fin n → Fin n'} (hg : Function.Injective g) (hs : s = 1 ∨ s = -1) {f : Tri n}
    (hd : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) {f' : Tri n'} (h : faceMatch (map3 g f) f' = s) (x y z : Fin n) :
    faceMatch (g x, g y, g z) f' = s * faceMatch (x, y, z) f := by
  obtain ⟨p, q, r⟩ := f
  obtain ⟨p', q', r'⟩ := f'
  obtain ⟨h1, h2, h3⟩ := hd
  simp only at h1 h2 h3
  simp only [map3, faceMatch, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases hs with rfl | rfl
  · split_ifs at h with k1 k2
    on_goal 2 => omega
    rw [one_mul, ← fm_inj hg]
    rcases k1 with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · rw [e1, e2, e3]
    · rw [e1, e2, e3, fm_rot, fm_rot]
    · rw [e1, e2, e3, fm_rot, fm_rot]
  · split_ifs at h with k1 k2
    rw [neg_one_mul, ← fm_inj hg, ← fm_swap _ (hg.ne h1) (hg.ne h2) (hg.ne h3)]
    rcases k2 with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · rw [e1, e2, e3]
    · rw [e1, e2, e3, fm_rot, fm_rot]
    · rw [e1, e2, e3, fm_rot, fm_rot]

/-- **Oriented faces go to oriented faces.** -/
lemma Carry.isFace {g : Fin n → Fin n'} (h : Carry N M g s) (x y z : Fin n) :
    IsFace N ε x y z ↔ IsFace M (s * ε) (g x) (g y) (g z) := by
  have hs : s * s = 1 := by rcases h.sign with rfl | rfl <;> rfl
  constructor
  · rintro ⟨f, hf, hm⟩
    obtain ⟨f', hf', h'⟩ := h.fwd f hf
    exact ⟨f', hf', by rw [match_map h.inj h.sign (N.distinct f hf) h', hm]⟩
  · rintro ⟨f', hf', hm⟩
    obtain ⟨f, hf, h'⟩ := h.bwd f' hf'
    rw [match_map h.inj h.sign (N.distinct f hf) h'] at hm
    refine ⟨f, hf, ?_⟩
    have := congrArg (s * ·) hm
    simpa [← mul_assoc, hs] using this

lemma extend_comp {g : Fin n → Fin n'} (hg : Function.Injective g) (φ : ℤ × ℤ → Fin n) (P : ℝ × ℝ) (v : Fin n) :
    extend (fun z => g (φ z)) P (g v) = extend φ P v := by
  have e : ∀ (x : Fin n) (r : ℝ), (Pi.single (g x) r : Fin n' → ℝ) (g v) = (Pi.single x r : Fin n → ℝ) v := fun x r => by
    by_cases hx : v = x
    · subst hx; simp
    · rw [Pi.single_eq_of_ne hx, Pi.single_eq_of_ne (hg.ne hx)]
  simp only [extend]
  split_ifs <;> simp only [Pi.add_apply, e]

/-- the tube carried along -/
def Carry.tube {g : Fin n → Fin n'} (h : Carry N M g s) (Z : NetTube N τ T ε) : NetTube M τ T (s * ε) where
  φ z := g (Z.φ z)
  tau_ne := Z.tau_ne
  T_pos := Z.T_pos
  eps := by rcases h.sign with rfl | rfl <;> rcases Z.eps with rfl | rfl <;> simp
  periodic z := by rw [Z.periodic]
  faces D hD := (h.isFace _ _ _).mp (Z.faces D hD)
  embedded P Q h1 h2 h3 h4 he := Z.embedded P Q h1 h2 h3 h4 (by
    funext v
    rw [← extend_comp h.inj, ← extend_comp h.inj, he])
  flat z h0 h1 := by rw [h.deg]; exact Z.flat z h0 h1
  end0 := by obtain ⟨z, hz, hd⟩ := Z.end0; exact ⟨z, hz, by rwa [h.deg]⟩
  end1 := by obtain ⟨z, hz, hd⟩ := Z.end1; exact ⟨z, hz, by rwa [h.deg]⟩

lemma Carry.inner {g : Fin n → Fin n'} (h : Carry N M g s) (Z : NetTube N τ T ε) (v : Fin n) :
    (h.tube Z).Inner (g v) ↔ Z.Inner v := by
  constructor
  · rintro ⟨z, h0, h1, he⟩; exact ⟨z, h0, h1, h.inj he⟩
  · rintro ⟨z, h0, h1, rfl⟩; exact ⟨z, h0, h1, rfl⟩

lemma verts_of_match {x y z : Fin n} {g : Tri n} (hg : faceMatch (x, y, z) g ≠ 0) (v : Fin n) :
    v ∈ Chambers.Tri.verts g ↔ v = x ∨ v = y ∨ v = z := by
  obtain ⟨p, q, r⟩ := g
  simp only [faceMatch, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hg
  simp only [Chambers.Tri.verts, Finset.mem_insert, Finset.mem_singleton]
  split_ifs at hg with h1 h2
  · rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> tauto
  · rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> tauto
  · exact absurd rfl hg

lemma Carry.ends {g : Fin n → Fin n'} (h : Carry N M g s) {Z : NetTube N τ T ε} {K₀ K₁ : Finset (Fin n)} (hE : Z.Ends K₀ K₁) :
    (h.tube Z).Ends (K₀.image g) (K₁.image g) where
  disjoint := (Finset.disjoint_image h.inj).mpr hE.disjoint
  cover v := by
    obtain ⟨v, rfl⟩ := h.surj v
    rw [h.inner, h.inj.mem_finset_image, h.inj.mem_finset_image]
    exact hE.cover v
  near0 D hD z hz h0 hi := Finset.mem_image_of_mem _ (hE.near0 D hD z hz h0 fun hi' => hi ((h.inner Z _).mpr hi'))
  near1 D hD z hz h0 hi := Finset.mem_image_of_mem _ (hE.near1 D hD z hz h0 fun hi' => hi ((h.inner Z _).mpr hi'))
  beyond f' hf' hc := by
    obtain ⟨f, hf, hm⟩ := h.bwd f' hf'
    have hs0 : s ≠ 0 := by rcases h.sign with rfl | rfl <;> decide
    have hnc : ¬ Z.Covers f := by
      rintro ⟨D, hD, h1⟩
      refine hc ⟨D, hD, ?_⟩
      have := match_map h.inj h.sign (N.distinct f hf) hm (Z.φ (Tube.corners D).1) (Z.φ (Tube.corners D).2.1)
        (Z.φ (Tube.corners D).2.2)
      change faceMatch (g _, g _, g _) f' ≠ 0
      rw [this]
      exact mul_ne_zero hs0 h1
    have hv : ∀ v' ∈ Chambers.Tri.verts f', ∃ v ∈ Chambers.Tri.verts f, g v = v' := by
      intro v' hv'
      have h2 := (verts_of_match (by rw [show faceMatch (g f.1, g f.2.1, g f.2.2) f' = s from hm]; exact hs0) v').mp hv'
      rcases h2 with rfl | rfl | rfl
      · exact ⟨_, by simp [Chambers.Tri.verts], rfl⟩
      · exact ⟨_, by simp [Chambers.Tri.verts], rfl⟩
      · exact ⟨_, by simp [Chambers.Tri.verts], rfl⟩
    refine (hE.beyond f hf hnc).imp (fun h1 v' hv' => ?_) fun h1 v' hv' => ?_ <;>
    · obtain ⟨v, hv, rfl⟩ := hv v' hv'
      exact Finset.mem_image_of_mem _ (h1 hv)

/-- an end map followed by an isomorphism -/
lemma EndMap.carry {m : ℕ} {M' : Chambers.Net m} {Z : NetTube N (per a b) T ε} {K₀ : Finset (Fin n)} {Z' : NetTube M (per a b) T' ε'}
    {K₀' : Finset (Fin n')} {e : Fin n → Fin n'} (hE : EndMap Z K₀ Z' K₀' e) {g : Fin n' → Fin m} (h : Carry M M' g s) :
    EndMap Z K₀ (h.tube Z') (K₀'.image g) (g ∘ e) where
  inj v hv w hw hvw := hE.inj v hv w hw (h.inj hvw)
  image v' := by
    constructor
    · intro hv'
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv'
      obtain ⟨v, hv, rfl⟩ := (hE.image w).mp hw
      exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact Finset.mem_image_of_mem _ ((hE.image _).mpr ⟨v, hv, rfl⟩)
  deg v hv := by rw [Function.comp_apply, h.deg, hE.deg v hv]
  piece z D hD hz h0 := by
    obtain ⟨h1, h2⟩ := hE.piece z D hD hz h0
    refine ⟨h1.trans (h.inj.mem_finset_image).symm, fun hm => ?_⟩
    change g (Z'.φ z) = g (e (Z.φ z))
    rw [h2 hm]
  folded z D hD hz h0 z' h1 h2 h3 := (hE.folded z D hD hz h0 z' h1 h2 h3).trans h.inj.eq_iff.symm
  faces x hx y hy z hz := (hE.faces x hx y hy z hz).trans (h.isFace _ _ _)

end Tetvol.Handoff
