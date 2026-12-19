import Tetvol.Bridge.CircTests
import Tetvol.Cover.Transfer

/-! Test of the circumference transfer (spec L7 §5): the mirror image of the icosahedron (every face reversed) has
circumference at most 6 by `balLen_eq_of_netIso` along the identity, an orientation-reversing isomorphism, with no
search on the mirror net; the identity carries a face to its partner reversed (`faceMatch = -1`). -/

namespace Tetvol.Bridge.TransferTests
open Chambers Tetvol Tetvol.Bridge.CircTests

def icoRevFaces : List (Chambers.Tri 12) := icoFaces.map rev3
def icoRev : Chambers.Net 12 := Net.ofCheck icoRevFaces 0 (by native_decide)

theorem ico_six : ico.SixNet := by unfold Net.SixNet; decide
theorem icoRev_six : icoRev.SixNet := by unfold Net.SixNet; decide

theorem icoRev_balLen : icoRev.balLen ≤ 6 :=
  balLen_eq_of_netIso ico icoRev ico_six icoRev_six (netIso_rev ico icoRev rfl) ▸ ico_balLen

theorem ico_sign : faceMatch (map3 id ((0, 1, 5) : Chambers.Tri 12)) (rev3 (0, 1, 5)) = -1 := by decide

end Tetvol.Bridge.TransferTests
