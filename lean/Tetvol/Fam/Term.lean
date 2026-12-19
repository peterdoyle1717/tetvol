import Tetvol.Fam.Bounds
import Tetvol.T60Main

/-!
# From the explicit tubes to nets (spec notes/lean-spec-families.md)
-/

namespace Tetvol.Fam.Ty
open Taut TetvolCore Tetvol

variable {D : Ty} {p q : ℕ} {X : Cap p q}

/-- the tetvol of a raw gluing that is a net is the volume of the explicit tube -/
theorem OK.tetvol_eq (H : D.OK X) {t s : ℕ} (ht : D.s0 ≤ t) {R : Faces} (hR : rawTS X X (D.d * t) s = some R)
    (hN : IsNet (netOf R)) : bdry (cF (D.ML X t)) = 0 ∧ tetvol (netOf R) = Zvol (cF (D.ML X t)) := by
  obtain ⟨g, hg, hrel⟩ := H.exists_relabel ht hR
  constructor
  · rw [← hrel, bdry_relabelOn g (injOn_of_vert hg), hN.closed, map_zero]
  · rw [← hrel, Zvol_relabelOn hN.closed (T60.pure_netOf R) hg]; rfl

/-- a list that the tube's faces are, each once -/
lemma cF_dedup {t : ℕ} {L : Faces} (h : ((D.ML X t).map TetvolCore.rot).dedup = L) : cF (D.ML X t) = lc L := by
  rw [cF_eq_lc_dedup, h]

end Tetvol.Fam.Ty
