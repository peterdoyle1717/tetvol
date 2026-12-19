import Tetvol.Cover.CircSim
import TetvolExec.NetCheck
import Tetvol.DirectBridge
import Tetvol.Bridge.Net

/-! # The compiled net check is Chambers' (spec notes/lean-spec-L7-coverage.md §6)

Each copy in `TetvolCore.NC` equals its Chambers original; `netCheckE_sound` turns a passing entry into a Chambers
6-net on `Fin n` whose faces, read through `Fin.val`, are the entry's, isomorphic to `netOf F`. -/

namespace Tetvol.Bridge
open Chambers TetvolCore

variable {n : ℕ}

lemma nc_dirEdges (faces : List (Tri n)) : NC.dirEdges faces = Chambers.dirEdges faces := by
  unfold NC.dirEdges Chambers.dirEdges
  congr 1

lemma nc_linkOf (faces : List (Tri n)) (v : Fin n) : NC.linkOf faces v = Chambers.linkOf faces v := by
  unfold NC.linkOf Chambers.linkOf
  congr 1

lemma nc_linkSupport (faces : List (Tri n)) (v : Fin n) : NC.linkSupport faces v = Chambers.linkSupport faces v := by
  unfold NC.linkSupport Chambers.linkSupport; rw [nc_linkOf]

lemma nc_reachWithin {α : Type} [DecidableEq α] (ps : List (α × α)) (x : α) (k : ℕ) :
    NC.reachWithin ps x k = Chambers.reachWithin ps x k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [NC.reachWithin, Chambers.reachWithin, ih, NC.reachPass, Chambers.reachPass]

lemma nc_linkCheck (faces : List (Tri n)) : NC.linkCheck faces = Chambers.linkCheck faces := by
  simp only [NC.linkCheck, Chambers.linkCheck, nc_linkOf, nc_linkSupport, nc_reachWithin]

lemma nc_connectedCheck (faces : List (Tri n)) (r : Fin n) :
    NC.connectedCheck faces r = Chambers.connectedCheck faces r := by
  simp only [NC.connectedCheck, Chambers.connectedCheck, nc_dirEdges, nc_reachWithin]

lemma nc_netCheck (faces : List (Tri n)) (r : Fin n) : NC.netCheck faces r = Chambers.netCheck faces r := by
  simp only [NC.netCheck, Chambers.netCheck, nc_dirEdges, nc_linkCheck, nc_connectedCheck]
  congr

lemma triVal_eq_val3 (t : Tri n) : triVal t = val3 t := rfl

/-- **A passing entry is a Chambers 6-net.** -/
theorem netCheckE_sound {F : List (ℕ × ℕ × ℕ)} (h : NC.netCheckE n F = true) :
    ∃ M : Chambers.Net n, M.faces.map triVal = F ∧ M.SixNet ∧ Census.NetIso (toT M) (netOf F) := by
  unfold NC.netCheckE at h
  split_ifs at h with h0
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hlt, hnc⟩, hsix⟩ := h
  rw [nc_netCheck] at hnc
  refine ⟨Net.ofCheck (finL n F) ⟨0, h0⟩ hnc, ?_, ?_, ?_⟩
  · show (finL n F).map triVal = F
    exact map_finL hlt
  · intro v
    simp only [NC.sixCheck, List.all_eq_true, decide_eq_true_eq] at hsix
    have := hsix v (List.mem_finRange v)
    rwa [nc_linkOf] at this
  · exact netIso_finL hlt

end Tetvol.Bridge
