import Tetvol.ChainLemmas

/-!
# Contraction of a vertex onto another, at chain level

`contract a b M = M - nbhd a M + cone b (lk a M)`: simplices without `a` are kept, a simplex `s ∋ a` with `b ∉ s`
becomes `s - a + b` (with the sign of putting `b` in `a`'s place), a simplex containing both is killed.
It is a chain map and does not increase the norm.
-/

namespace Tetvol
open Taut

variable {V : Type*} [LinearOrder V]

noncomputable def contract (a b : V) (M : Chain V) : Chain V := M - nbhd a M + cone b (lk a M)

/-- `∂(x ∗ L) = L - x ∗ ∂L`. -/
lemma bdry_cone (x : V) (L : Chain V) : bdry (cone x L) = L - cone x (bdry L) := by
  rw [eq_sub_iff_add_eq]; exact bdry_cone_add_cone_bdry x L

theorem bdry_contract (a b : V) (M : Chain V) :
    bdry (contract a b M) = contract a b (bdry M) := by
  have h1 : bdry (nbhd a M) = lk a M + nbhd a (bdry M) := by
    rw [← cone_lk a M, bdry_cone, ← cone_lk a (bdry M), lk_bdry, map_neg, sub_eq_add_neg]
  rw [contract, contract, map_add, map_sub, h1, bdry_cone, lk_bdry, map_neg]
  abel

lemma nrm_lk (a : V) (M : Chain V) : nrm (lk a M) = deg a M := by
  have h := nrm_cone_add_deg a (lk a M)
  rw [cone_lk, deg, nbhd_lk, nrm_zero, add_zero] at h
  rw [← h, deg]

lemma nrm_sub_nbhd (a : V) (M : Chain V) : nrm (M - nbhd a M) + deg a M = nrm M := by
  have hsplit := nrm_filter_add_nrm_filter_neg (fun s => a ∈ s) M
  have hM : M - nbhd a M = M.filter (fun s => ¬ a ∈ s) := by
    ext s
    simp only [Finsupp.coe_sub, Pi.sub_apply, nbhd_apply, Finsupp.filter_apply]
    split <;> simp
  rw [hM, deg, nbhd, add_comm]; exact hsplit

theorem nrm_contract (a b : V) (M : Chain V) :
    nrm (contract a b M) + deg b (lk a M) ≤ nrm M := by
  have hc := nrm_cone_add_deg b (lk a M)
  have hs := nrm_sub_nbhd a M
  have hl := nrm_lk a M
  have := nrm_add_le (M - nbhd a M) (cone b (lk a M))
  rw [contract]; omega

end Tetvol
