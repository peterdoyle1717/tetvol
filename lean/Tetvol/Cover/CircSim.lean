import Tetvol.Bridge.Circ
import TetvolExec.Circ

/-! # The exec circumference test on a Chambers net: simulation lemmas (spec notes/lean-spec-L7-coverage.md §5)

For a Chambers net `M` whose faces, read through `Fin.val`, are the face list `F`, the exec objects of
`TetvolCore.Circ` are the images of Chambers' (chain, darts, out-neighbours, degrees). -/

namespace Tetvol.Bridge
open Chambers TetvolCore.Circ TetvolCore.Cover

variable {n : ℕ}

def triVal (t : Tri n) : Face := (t.1.val, t.2.1.val, t.2.2.val)
def pairVal (p : Fin n × Fin n) : ℕ × ℕ := (p.1.val, p.2.val)

lemma pairVal_injective : Function.Injective (pairVal (n := n)) := by
  intro p q h
  simp only [pairVal, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

lemma darts_triVal (t : Tri n) : darts (triVal t) = (Tri.dirEdges t).map pairVal := by
  obtain ⟨a, b, c⟩ := t; rfl

lemma mem_darts_triVal {t : Tri n} {a b : Fin n} : (a.val, b.val) ∈ darts (triVal t) ↔ (a, b) ∈ Tri.dirEdges t := by
  rw [darts_triVal, List.mem_map]
  constructor
  · rintro ⟨p, hp, e⟩; rwa [show p = (a, b) from pairVal_injective (e.trans rfl)] at hp
  · intro h; exact ⟨(a, b), h, rfl⟩

lemma ev_val (u v a b : Fin n) : ev u.val v.val a.val b.val = edgeVec u v (a, b) := by
  simp only [ev, edgeVec, Prod.mk.injEq, Fin.val_inj]

lemma cpairsN_map (l : List (Fin n)) : cpairsN (l.map Fin.val) = (cpairs l).map pairVal := by
  rw [cpairsN, cpairs, ← List.map_drop, ← List.map_take, ← List.map_append]
  rcases l with _ | ⟨x, t⟩
  · rfl
  · rw [List.rotate_eq_drop_append_take (by simp), List.zip_map]
    rfl

lemma zN_map (l : List (Fin n)) (a b : Fin n) : zN (l.map Fin.val) a.val b.val = wcL l (a, b) := by
  rw [zN, wcL, cpairsN_map, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply, pairVal]
  exact ev_val _ _ _ _

lemma mem_outL {F : List Face} {faces : List (Tri n)} (hF : faces.map triVal = F) {a b : Fin n}
    (h : (a, b) ∈ dirEdges faces) : b.val ∈ outL F a.val := by
  rw [outL, List.mem_filterMap]
  refine ⟨(a.val, b.val), ?_, by simp⟩
  rw [← hF, List.flatMap_map, List.mem_flatMap]
  obtain ⟨f, hf, hd⟩ := List.mem_flatMap.mp h
  exact ⟨f, hf, mem_darts_triVal.mpr hd⟩

lemma linkAt_isSome (v : Fin n) (t : Tri n) :
    (Tri.linkAt v t).isSome = decide ((triVal t).1 = v.val ∨ (triVal t).2.1 = v.val ∨ (triVal t).2.2 = v.val) := by
  obtain ⟨a, b, c⟩ := t
  simp only [Tri.linkAt, triVal, Fin.val_inj]
  by_cases ha : a = v <;> by_cases hb : b = v <;> by_cases hc : c = v <;> simp [ha, hb, hc]

lemma degF_val {F : List Face} {faces : List (Tri n)} (hF : faces.map triVal = F) (v : Fin n) :
    degF F v.val = (linkOf faces v).length := by
  rw [linkOf, List.length_filterMap_eq_countP, degF, ← hF, List.countP_map]
  congr 1
  funext t
  rw [linkAt_isSome]
  rfl

end Tetvol.Bridge
