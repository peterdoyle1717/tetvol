import Tetvol.Cover.Wit
import Tetvol.Cover.Notglued5
import TetvolSeeds

/-! # Tests of the witness keys (spec notes/lean-spec-L7-coverage.md §6a) -/

namespace Tetvol.Bridge.WitTests
open TetvolCore TetvolCore.Cover TetvolCore.Wit Tetvol.Census

/-- the icosahedron, the one seed with 12 vertices -/
def ico : List Face := (seeds 12).headD []

/-- stated for a variable list, so that no proof unfolds the seed data -/
theorem cappedGluing_of_glue {S : Std.HashSet (List Face)} {t i j s n : ℕ} {F : List Face}
    (h : checkEntry S (.glue t i j s) n F = true) : CappedGluing (netOf F) := by
  unfold checkEntry at h
  rw [Bool.and_eq_true] at h
  have h := h.2
  dsimp only at h
  split at h
  · rename_i K K' hK hK'
    rw [← eq_of_beq h] at hK'
    exact cappedGluing_of_hintKey hK' hK
  · simp at h

/-- the first hint of `(5,0)` under which the icosahedron passes: caps `i`, `j`, position `s` -/
def icoHint : Option (ℕ × ℕ × ℕ) :=
  ((List.range 21).flatMap fun i => (List.range 21).flatMap fun j => (List.range 5).map fun s => (i, j, s)).find?
    fun h => checkEntry {} (.glue 9 h.1 h.2.1 h.2.2) 12 ico

/-- a genuine gluing: the icosahedron passes with a gluing of two caps of type (5,0), and fails with `list` against no
keys, with `wide`, and with a hint that names no gluing -/
theorem ico_check : icoHint.isSome && !checkEntry {} .list 12 ico && !checkEntry {} .wide 12 ico &&
    !checkEntry {} (.glue 9 99 0 0) 12 ico && !checkEntry {} (.glue 12 0 0 0) 12 ico = true := by native_decide

/-- a hint naming a genuine gluing with 12 vertices and another key fails -/
theorem ico_wrong_gluing : (((List.range 21).flatMap fun i => (List.range 21).map fun j => (i, j)).any fun h =>
    (match hintKey 12 9 h.1 h.2 0, key 12 ico with | some K, some K' => K != K' | _, _ => false) &&
      !checkEntry {} (.glue 9 h.1 h.2 0) 12 ico) = true := by native_decide

/-- the icosahedron is a capped gluing, through the gluing branch alone -/
theorem ico_cappedGluing : CappedGluing (netOf ico) := by
  have h := ico_check
  simp only [Bool.and_eq_true] at h
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h.1.1.1.1
  unfold icoHint at hx
  have hp := List.find?_some hx
  exact cappedGluing_of_glue hp

/-- the five exceptions at 33–34 vertices pass with `list`, and fail with `wide` or with no list -/
theorem five_listed : Notglued5.five.all (fun p =>
    checkEntry (listSet p.1.V) .list p.1.V (p.1.faces.map val3) && !checkEntry {} .list p.1.V (p.1.faces.map val3) &&
    !checkEntry {} .wide p.1.V (p.1.faces.map val3)) = true := by native_decide

end Tetvol.Bridge.WitTests
