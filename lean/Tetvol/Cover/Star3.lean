import Tetvol.OpenRange
import Tetvol.Flat3

/-! # The star of a vertex of degree 3 (spec notes/lean-spec-L7-coverage.md §2)

The degree-3 analogue of `IsNet.exists_star4`: the three faces at a vertex of degree 3 form a coherently oriented
triangle `a b c` around it (`Star3`). -/

namespace Tetvol
open Taut

variable {V : Type*} [LinearOrder V]
set_option linter.unusedSectionVars false

/-- the faces at a vertex of degree 3 are `{x,a,b}, {x,b,c}, {x,c,a}` -/
lemma IsNet.star3_faces {N : Net V} (hN : IsNet N) {x : V} (hx : x ∈ N.verts) (h3 : N.deg x = 3) :
    ∃ a b c, (x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧
      N.σ.filter (x ∈ ·) = {{x, a, b}, {x, b, c}, {x, c, a}} := by
  set L := linkVerts N.σ x with hLdef
  have hL : L.card = 3 := by rw [hLdef, ← hN.deg_eq_card_link hx, h3]
  have hF : (N.σ.filter (x ∈ ·)).card = 3 := h3
  have lv : ∀ {t : Finset V}, t ∈ N.σ → x ∈ t → ∀ {v : V}, v ∈ t → v ≠ x → v ∈ L := by
    intro t ht hxt v hv hvx
    exact Finset.mem_erase.mpr ⟨hvx, mem_vertsOf.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hxt⟩, hv⟩⟩
  have four : ∀ {a b c d : V}, a ∈ L → b ∈ L → c ∈ L → d ∈ L → a ≠ b → a ≠ c → a ≠ d →
      b ≠ c → b ≠ d → c ≠ d → False := by
    intro a b c d ha hb hc hd hab hac had hbc hbd hcd
    have hsub : ({a, b, c, d} : Finset V) ⊆ L := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> assumption
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd] at this
    omega
  obtain ⟨t0, ht0⟩ := Finset.card_pos.mp (by omega : 0 < (N.σ.filter (x ∈ ·)).card)
  rw [Finset.mem_filter] at ht0
  obtain ⟨a, b, hax, hbx, hab, rfl⟩ := hN.face_eq ht0.1 ht0.2
  have mA : ({x, a, b} : Finset V) ∈ N.σ := ht0.1
  -- the other face at the edge xa
  obtain ⟨c, hcx, hca, hcb, mB, -⟩ := hN.other_face hax.symm hbx hab.symm mA
  -- the other face at the edge xb
  obtain ⟨d, hdx, hdb, hda, mC, -⟩ :=
    hN.other_face hbx.symm hax hab (by rw [tri132]; exact mA)
  have aL : a ∈ L := lv mA (by simp) (by simp) hax
  have bL : b ∈ L := lv mA (by simp) (by simp) hbx
  have cL : c ∈ L := lv mB (by simp) (by simp) hcx
  have dL : d ∈ L := lv mC (by simp) (by simp) hdx
  have hdc : d = c := by
    by_contra hdc
    exact four aL bL cL dL hab (Ne.symm hca) (Ne.symm hda) (Ne.symm hcb) (Ne.symm hdb) (Ne.symm hdc)
  subst hdc
  have n3 : ∀ {p q r s : V}, p ≠ q → p ≠ r → p ≠ s → p ∉ ({q, r, s} : Finset V) := by
    intro p q r s h1 h2 h3; simp [h1, h2, h3]
  have e1 : ({x, a, b} : Finset V) ∉ ({{x, b, d}, {x, d, a}} : Finset (Finset V)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨finset_ne_of_mem (a := a) (by simp) (n3 hax hab hda.symm),
      finset_ne_of_mem (a := b) (by simp) (n3 hbx hdb.symm hab.symm)⟩
  have e2 : ({x, b, d} : Finset V) ≠ {x, d, a} :=
    finset_ne_of_mem (a := b) (by simp) (n3 hbx hdb.symm hab.symm)
  refine ⟨a, b, d, ⟨hax.symm, hbx.symm, hdx.symm, hab, hda.symm, hdb.symm⟩, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rw [Finset.mem_filter]
    rcases ht with rfl | rfl | rfl
    · exact ⟨mA, by simp⟩
    · exact ⟨mC, by simp⟩
    · exact ⟨by rw [tri132]; exact mB, by simp⟩
  · have hc3 : ({{x, a, b}, {x, b, d}, {x, d, a}} : Finset (Finset V)).card = 3 := by
      rw [Finset.card_insert_of_notMem e1, Finset.card_pair e2]
    omega

/-- **The star of a vertex of degree 3.** -/
theorem IsNet.exists_star3 {N : Net V} (hN : IsNet N) {x : V} (hx : x ∈ N.verts) (h3 : N.deg x = 3) :
    ∃ a b c, Star3 N x a b c := by
  obtain ⟨a, b, c, hd, hF⟩ := hN.star3_faces hx h3
  obtain ⟨hxa, hxb, hxc, hab, hac, hbc⟩ := hd
  have n3 : ∀ {p q r s : V}, p ≠ q → p ≠ r → p ≠ s → p ∉ ({q, r, s} : Finset V) := by
    intro p q r s h1 h2 h3; simp [h1, h2, h3]
  have e1 : ({x, a, b} : Finset V) ∉ ({{x, b, c}, {x, c, a}} : Finset (Finset V)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨finset_ne_of_mem (a := a) (by simp) (n3 hxa.symm hab hac),
      finset_ne_of_mem (a := b) (by simp) (n3 hxb.symm hbc hab.symm)⟩
  have e2 : ({x, b, c} : Finset V) ≠ {x, c, a} :=
    finset_ne_of_mem (a := b) (by simp) (n3 hxb.symm hbc hab.symm)
  have mem : ∀ s ∈ ({{x, a, b}, {x, b, c}, {x, c, a}} : Finset (Finset V)), s ∈ N.σ ∧ x ∈ s :=
    fun s hs => by rw [← hF] at hs; exact Finset.mem_filter.mp hs
  have hsupp : (nbhd x N.chain).support ⊆ {{x, a, b}, {x, b, c}, {x, c, a}} := by
    intro s hs
    rw [← hF, Finset.mem_filter]
    have h1 := Finsupp.mem_support_iff.mp hs
    rw [nbhd_apply] at h1
    split_ifs at h1 with hxs
    · exact ⟨by rw [← Net.support_chain hN.distinct hN.inj]; exact Finsupp.mem_support_iff.mpr h1, hxs⟩
    · exact absurd rfl h1
  have hexp : nbhd x N.chain = ∑ s ∈ ({{x, a, b}, {x, b, c}, {x, c, a}} : Finset (Finset V)),
      Finsupp.single s (N.chain s) := by
    conv_lhs => rw [← Finsupp.sum_single (nbhd x N.chain)]
    rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ => Finsupp.single_zero _)]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [nbhd_apply, if_pos (mem s hs).2]
  have n1 : ∀ s ∈ ({{x, a, b}, {x, b, c}, {x, c, a}} : Finset (Finset V)), (N.chain s).natAbs = 1 :=
    fun s hs => Net.natAbs_chain_of_mem hN (mem s hs).1
  obtain ⟨α, hα, eA⟩ := single_eq_smul_ori hxa hxb hab (N.chain {x, a, b})
  obtain ⟨β, hβ, eB⟩ := single_eq_smul_ori hxb hxc hbc (N.chain {x, b, c})
  obtain ⟨γ, hγ, eC⟩ := single_eq_smul_ori hxc hxa (Ne.symm hac) (N.chain {x, c, a})
  rw [n1 _ (by simp)] at hα hβ hγ
  have hN3 : nbhd x N.chain = α • ori x a b + β • ori x b c + γ • ori x c a := by
    rw [hexp, Finset.sum_insert e1, Finset.sum_pair e2, eA, eB, eC]; abel
  have hlk : bdry (lk x N.chain) = 0 := bdry_lk_eq_zero hN.closed x
  rw [← lk_nbhd_self, hN3] at hlk
  simp only [map_add, map_smul, lk_ori_self hxa hxb, lk_ori_self hxb hxc, lk_ori_self hxc hxa, bdry_edg] at hlk
  have ea := DFunLike.congr_fun hlk {a}
  have eb := DFunLike.congr_fun hlk {b}
  simp [Finset.singleton_inj, hab, hac, hbc, hab.symm] at ea eb
  rcases Int.natAbs_eq α with h | h <;> rw [hα] at h
  · refine ⟨a, b, c, ⟨hxa, hxb, hxc, hab, hac, hbc⟩, ?_⟩
    have hb : β = 1 := by omega
    have hc : γ = 1 := by omega
    rw [hN3, h, hb, hc]; simp
  · refine ⟨a, c, b, ⟨hxa, hxc, hxb, hac, hab, Ne.symm hbc⟩, ?_⟩
    have hb : β = -1 := by omega
    have hc : γ = -1 := by omega
    rw [hN3, h, hb, hc, ori_swap23 x a b, ori_swap23 x b c, ori_swap23 x c a]
    simp only [Nat.cast_one, neg_smul, one_smul]; abel

end Tetvol
