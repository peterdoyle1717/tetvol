import Tetvol.Sporadic.C01
import Tetvol.EvalPotTests

/-!
# Tests of the relabelling search and a mutation test (spec notes/lean-spec-L3-M5-leaves.md, G1 findings 2 and 5)

`ref0` (Sporadic/Refs.lean) is the icosahedron, gauge vertex 0. The relabelled and mirrored icosahedra of
EvalPotTests.lean are found and certified through the search; a net that is no reference gets no candidate.
Mutation: `ref0`'s entry at (1, 2, 3) raised by 2M breaks the bound on the 4-set {0, 1, 2, 3}
(`r 1 2 3 − r 0 2 3 + r 0 1 3 − r 0 1 2`, the last three through the gauge vertex and so 0), and the sporadic net
v15-123, whose one leaf is an icosahedron, is then not certified.
-/

namespace Tetvol.LeafSearchTests
open Tetvol Tetvol.Sporadic Tetvol.EvalPotTests

theorem rev_found : (cands refsD revL).length = 1 := by native_decide
theorem mir_found : (cands refsD mirL).length = 1 := by native_decide
theorem stel_not_ref : (cands refsD stelL).length = 0 := by native_decide
theorem rev_search : tvC 1 (cands refsD) revL = some 15 := by native_decide
theorem mir_search : tvC 1 (cands refsD) mirL = some 15 := by native_decide
theorem stel_search : tvC 2 (cands refsD) stelL = some 16 := by native_decide

def ref0Mut : LeafRef :=
  ⟨ref0.k, ref0.faces, ref0.M, match ref0.r with
    | (t, v) :: rest => (t, v + 2 * (ref0.M : ℤ)) :: rest
    | [] => []⟩
def refsMutD : List RefData := (ref0Mut :: leafRefs.tail).map LeafRef.prep

theorem mut_entry : ref0.r.head? = some ((1, 2, 3), 1099511627029) := by native_decide
theorem mut_delta :
    let f := potOfList ref0Mut.r
    (ref0Mut.M : ℤ) < |f 1 2 3 - f 0 2 3 + f 0 1 3 - f 0 1 2| := by native_decide
theorem mut_net : tvC 15 (cands refsMutD) Tetvol.Sporadic.C01.sv15_123.1.faces = none := by native_decide
theorem orig_net : tvC 15 (cands refsD) Tetvol.Sporadic.C01.sv15_123.1.faces = some 20 := by native_decide

end Tetvol.LeafSearchTests
