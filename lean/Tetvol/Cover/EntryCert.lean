import Tetvol.Cover.NetCheck
import Tetvol.Cover.CircComplete

/-! # Per-entry certificate (spec notes/lean-spec-L7-coverage.md §5, §6)

A face list that passes the compiled net check and on which the exec circumference search fails is a Chambers
6-net, with exactly these oriented faces, isomorphic to `netOf F`, of circumference more than 6. This is the
exclusion each entry of a list needs; it says nothing about which 6-nets the list contains (coverage). -/

namespace Tetvol.Bridge
open Chambers TetvolCore

/-- **An entry excluded by `circExec` has circumference more than 6.** -/
theorem entry_balLen_gt6 {n : ℕ} {F : List (ℕ × ℕ × ℕ)} (hnc : NC.netCheckE n F = true)
    (hc : TetvolCore.Circ.circExec n F = false) :
    ∃ M : Chambers.Net n, M.faces.map triVal = F ∧ M.SixNet ∧ Census.NetIso (toT M) (netOf F) ∧ 6 < M.balLen := by
  obtain ⟨M, hF, h6, hiso⟩ := netCheckE_sound hnc
  refine ⟨M, hF, h6, hiso, ?_⟩
  by_contra hle
  have := circExec_complete M hF h6 (not_lt.mp hle)
  rw [hc] at this
  exact Bool.false_ne_true this

/-- **One balanced closed walk bounds the circumference** (the first half of `circLe6B_iff`, for a given walk): a
list of vertices whose consecutive pairs, cyclically, are darts, balanced with a checked table's winding. -/
theorem balLen_le_of_walk {n : ℕ} (N : Chambers.Net n) {root : Tri n} {P : List (Tri n × List (Fin n × Fin n))}
    (hP : pathsOK N root P = true) (l : List (Fin n)) (hd : (cpairs l).all (· ∈ dirEdges N.faces) = true)
    (hb : balL N P l = true) : N.balLen ≤ l.length := by
  have hd' : ∀ p ∈ cpairs l, p ∈ dirEdges N.faces := by simpa only [List.all_eq_true, decide_eq_true_eq] using hd
  have h1 := R180.balLen_le_rowLen ((balanced_iff_balL N hP l (isRow_of_darts N hd')).mpr hb)
  rw [rowLen_eq, ofFn_rowOf] at h1
  exact h1.trans (by exact_mod_cast rowLenL_le_length l)

end Tetvol.Bridge
