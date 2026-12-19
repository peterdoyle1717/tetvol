import Tetvol.Ops
import Taut.Zvol

/-!
# Flip or contract (Lemma FC)

Let `X` be a closed chain whose simplices through the edge `ab` are exactly the oriented triangles `(a,b,p)` and
`(b,a,q)`. Then either flipping the edge `ab` to `pq` (adding `∂[a,b,p,q]`) lowers the filling volume by at least
one, or contracting `a` onto `b` lowers it by at least two.
-/

namespace Tetvol
open Taut

variable {V : Type*} [LinearOrder V]

lemma lk_lk_ori {a b p : V} (hab : a ≠ b) (hap : a ≠ p) (hbp : b ≠ p) :
    lk b (lk a (ori a b p)) = Finsupp.single {p} 1 := by
  rw [ori, lk_cone_of_free (nbhd_cone_free hab (nbhd_single_singleton_of_ne hap)),
    lk_cone_of_free (nbhd_single_singleton_of_ne hbp)]

lemma lk_lk_ori' {a b q : V} (hab : a ≠ b) (haq : a ≠ q) (hbq : b ≠ q) :
    lk b (lk a (ori b a q)) = - Finsupp.single {q} 1 := by
  rw [ori, cone_cone, map_neg, map_neg, ← ori, lk_lk_ori hab haq hbq]

lemma lk_lk_nbhd {a b : V} (hab : a ≠ b) (X : Chain V) :
    lk b (lk a (nbhd a (nbhd b X))) = lk b (lk a X) := by
  rw [lk_nbhd_self, lk_nbhd_of_ne hab, lk_nbhd_self]

lemma bdry_lk_lk (a b : V) (M : Chain V) : bdry (lk b (lk a M)) = lk b (lk a (bdry M)) := by
  rw [lk_bdry a M, map_neg, lk_bdry b, neg_neg]

lemma nbhd_nbhd_eq_filter (a b : V) (M : Chain V) :
    nbhd a (nbhd b M) = M.filter (fun s => a ∈ s ∧ b ∈ s) := by
  ext s; simp only [nbhd_apply, Finsupp.filter_apply]; split_ifs <;> simp_all

lemma nrm_nbhd_nbhd {a b : V} (hab : a ≠ b) (M : Chain V) :
    nrm (nbhd a (nbhd b M)) = nrm (lk b (lk a M)) := by
  rw [nrm_lk, deg, ← lk_nbhd_of_ne hab, nrm_lk, deg]

lemma nrm_split {a b : V} (hab : a ≠ b) (M : Chain V) :
    nrm (M - nbhd a (nbhd b M)) + nrm (lk b (lk a M)) = nrm M := by
  rw [← nrm_nbhd_nbhd hab, nbhd_nbhd_eq_filter, add_comm]
  have hM : M - M.filter (fun s => a ∈ s ∧ b ∈ s) = M.filter (fun s => ¬ (a ∈ s ∧ b ∈ s)) := by
    ext s; simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.filter_apply]; split_ifs <;> simp_all
  rw [hM]; exact nrm_filter_add_nrm_filter_neg _ M

lemma nrm_eq_one {L : Chain V} (h : nrm L = 1) : ∃ s c, L = Finsupp.single s c := by
  have hcard : L.support.card ≤ 1 := by
    rw [← h, nrm, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun s hs => Int.natAbs_pos.mpr (Finsupp.mem_support_iff.mp hs)
  rcases Finset.card_le_one_iff_subset_singleton.mp hcard with ⟨s, hs⟩
  refine ⟨s, L s, ?_⟩
  ext u
  rw [Finsupp.single_apply]
  split
  · subst_vars; rfl
  · rename_i hsu
    exact Finsupp.notMem_support_iff.mp fun hu => hsu (Finset.mem_singleton.mp (hs hu)).symm

lemma bdry_cone_vertex (p q : V) :
    bdry (cone p (Finsupp.single {q} (1 : ℤ))) = Finsupp.single {q} 1 - Finsupp.single {p} 1 := by
  rw [bdry_cone, bdry_single, one_smul, bdryGen, Finset.sum_singleton, Finset.erase_singleton,
    map_smul, cone_single, one_smul, coneGen, if_neg (Finset.notMem_empty p)]
  simp [sgn, cnt, Finset.filter_singleton]

theorem Zvol_flip_or_contract {a b p q : V} (hab : a ≠ b) (hap : a ≠ p) (haq : a ≠ q) (hbp : b ≠ p)
    (hbq : b ≠ q) (hpq : p ≠ q) {X : Chain V} (hX : bdry X = 0)
    (hE : nbhd a (nbhd b X) = ori a b p + ori b a q) :
    min (1 + Zvol (X + bdry (tet a b p q))) (2 + Zvol (contract a b X)) ≤ Zvol X := by
  obtain ⟨M, hM, hMn⟩ := exists_optimal_fill (cone a X)
  rw [bdry_cone_of_closed hX] at hM hMn
  set L := lk b (lk a M) with hLdef
  have hL : bdry L = Finsupp.single {p} 1 - Finsupp.single {q} 1 := by
    rw [hLdef, bdry_lk_lk, hM, ← lk_lk_nbhd hab, hE, map_add, map_add, lk_lk_ori hab hap hbp,
      lk_lk_ori' hab haq hbq, sub_eq_add_neg]
  have hpq' : ({p} : Finset V) ≠ {q} := by simpa using hpq
  have hLp : bdry L {p} = 1 := by
    rw [hL, Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hpq', sub_zero]
  have hLq : bdry L {q} = -1 := by
    rw [hL, Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hpq'.symm, zero_sub]
  have hsplit := nrm_split hab M
  rw [← hLdef] at hsplit
  by_cases h2 : 2 ≤ nrm L
  · -- contract
    have h1 : Zvol (contract a b X) ≤ nrm (contract a b M) := Zvol_le (by rw [bdry_contract, hM])
    have h3 := nrm_contract a b M
    have h4 : nrm L = deg b (lk a M) := nrm_lk b (lk a M)
    omega
  · -- flip: L is a single edge, cancelled by the tetrahedron
    have hL0 : nrm L ≠ 0 := by
      intro h0
      rw [nrm_eq_zero_iff.mp h0, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hLp
      exact zero_ne_one hLp
    have hL1 : nrm L = 1 := by omega
    obtain ⟨s, c, hsc⟩ := nrm_eq_one hL1
    have hs : s = insert p {q} := by
      have hq0 : bdryGen s {q} ≠ 0 := by
        intro h0; rw [hsc, bdry_single, Finsupp.smul_apply, h0, smul_zero] at hLq; exact absurd hLq (by decide)
      have hp0 : bdryGen s {p} ≠ 0 := by
        intro h0; rw [hsc, bdry_single, Finsupp.smul_apply, h0, smul_zero] at hLp; exact absurd hLp (by decide)
      obtain ⟨z, hz, -, hsz⟩ := exists_of_bdryGen_apply_ne_zero hq0
      obtain ⟨z', -, -, hsz'⟩ := exists_of_bdryGen_apply_ne_zero hp0
      have hps : p ∈ s := by rw [hsz']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self p)
      rw [hsz, Finset.mem_insert, Finset.mem_singleton] at hps
      rcases hps with rfl | h
      · exact hsz
      · exact absurd h hpq
    set K := cone p (Finsupp.single {q} (1 : ℤ)) with hKdef
    have hK : K = Finsupp.single (insert p {q}) (sgn p {q}) := by
      rw [hKdef, cone_single, one_smul, coneGen, if_neg (by simpa using hpq), Finsupp.smul_single, smul_eq_mul,
        mul_one]
    have hKq : bdry K {q} = 1 := by
      rw [hKdef, bdry_cone_vertex, Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hpq'.symm,
        sub_zero]
    have hLK : L + K = 0 := by
      have hLq' := hLq
      rw [hsc, hs, bdry_single, Finsupp.smul_apply, smul_eq_mul] at hLq'
      have hKq' := hKq
      rw [hK, bdry_single, Finsupp.smul_apply, smul_eq_mul] at hKq'
      rw [hsc, hK, hs, ← Finsupp.single_add, Finsupp.single_eq_zero]
      have : (c + sgn p {q}) * bdryGen (insert p {q}) {q} = 0 := by rw [add_mul, hLq', hKq']; norm_num
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · rw [h, mul_zero] at hKq'; exact absurd hKq' (by decide)
    have hKa : nbhd a K = 0 := nbhd_cone_free hap (nbhd_single_singleton_of_ne haq)
    have hKb : nbhd b K = 0 := nbhd_cone_free hbp (nbhd_single_singleton_of_ne hbq)
    have htet : tet a b p q = cone a (cone b K) := rfl
    have hlt : lk b (lk a (tet a b p q)) = K := by
      rw [htet, lk_cone_of_free (nbhd_cone_free hab hKa), lk_cone_of_free hKb]
    have hnt : nbhd a (nbhd b (tet a b p q)) = tet a b p q := by
      rw [htet, nbhd_cone_of_ne hab, nbhd_cone, nbhd_cone]
    set N := M + tet a b p q with hN
    have hsplitN := nrm_split hab N
    have hNL : lk b (lk a N) = 0 := by rw [hN, map_add, map_add, hlt, ← hLdef, hLK]
    have hNR : N - nbhd a (nbhd b N) = M - nbhd a (nbhd b M) := by
      rw [hN, nbhd_add, nbhd_add, hnt]; abel
    rw [hNL, nrm_zero, add_zero, hNR] at hsplitN
    have h1 : Zvol (X + bdry (tet a b p q)) ≤ nrm N := Zvol_le (by rw [hN, map_add, hM])
    omega

end Tetvol
