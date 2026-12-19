import Tetvol.Bridge.Net
import Tetvol.Eval
import Chambers.Examples.Nets

/-! Tests of the converter `toT` (spec L6 §5): it keeps the oriented faces exactly (also on Chambers' mirrored
tetrahedron, so a reversal is not passed as equal), it applies to the tetrahedron and octahedron, and tetvol of the
result is the known value (1 and 4). -/

namespace Tetvol.Bridge.Tests
open Tetvol Chambers Chambers.Examples

theorem tetra_faces : (toT tetra).faces = tetraFaces.toFinset := rfl

theorem tetraMirror_faces : (toT (Net.ofCheck (mirrorFaces tetraFaces) 0 (by decide +kernel))).faces =
    (mirrorFaces tetraFaces).toFinset := rfl

theorem tetraMirror_ne : (toT (Net.ofCheck (mirrorFaces tetraFaces) 0 (by decide +kernel))).faces ≠
    (toT tetra).faces := by decide

theorem tetra_sixNet : tetra.SixNet := by unfold Net.SixNet; decide +kernel
theorem octa_sixNet : octa.SixNet := by unfold Net.SixNet; decide +kernel

theorem tetra_isNet : IsNet (toT tetra) := isNet_toT tetra tetra_sixNet
theorem octa_isNet : IsNet (toT octa) := isNet_toT octa octa_sixNet

theorem tetra_card : (toT tetra).verts.card = 4 := card_verts_toT tetra
theorem octa_deg (v : Fin 6) : (toT octa).deg v = 4 := by rw [deg_toT]; revert v; decide +kernel

theorem tetra_tetvol : tetvol (toT tetra) = 1 :=
  tetvol_of_tv (faces_nodup tetra) tetra_isNet (k := 4) (by decide +kernel)

theorem octa_tetvol : tetvol (toT octa) = 4 :=
  tetvol_of_tv (faces_nodup octa) octa_isNet (k := 6) (by decide +kernel)

end Tetvol.Bridge.Tests
