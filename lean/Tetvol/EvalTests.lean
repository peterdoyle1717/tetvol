import Tetvol.Eval

/-!
# Tests of the evaluator (spec notes/lean-spec-L2a.md §4 and G1 item 10)

Each `example` is checked by `decide` (kernel evaluation), so the values below are what the defined functions compute.
-/

namespace Tetvol.EvalTests
open Tetvol

def tetL : List (Tri 4) := [(0,1,2), (0,2,3), (0,3,1), (3,2,1)]
def octL : List (Tri 6) := [(0,1,2), (0,2,3), (0,3,4), (0,4,1), (5,2,1), (5,3,2), (5,4,3), (5,1,4)]
/-- the triangular bipyramid: apexes 2 and 4 over the triangle 1 3 5 (labels 0 unused) -/
def bipL : List (Tri 6) := [(5,2,1), (5,3,2), (5,4,3), (5,1,4), (1,2,3), (1,3,4)]
def icoL : List (Tri 12) :=
  [(0,1,2), (0,2,3), (0,3,4), (0,4,5), (0,5,1),
   (1,6,2), (2,7,3), (3,8,4), (4,9,5), (5,10,1),
   (2,6,7), (3,7,8), (4,8,9), (5,9,10), (1,10,6),
   (11,7,6), (11,8,7), (11,9,8), (11,10,9), (11,6,10)]

/-! Values against the hand proofs of TestValues.lean -/
example : tv 4 tetL = some 1 := by decide
example : tv 6 octL = some 4 := by decide
example : tv 6 bipL = some 2 := by decide

/-! The evaluator does not invent values: no vertex of degree 3 or 4 on the icosahedron; the cone bound is 20 - 5. -/
example : tv 12 icoL = none := by decide
example : ub 12 [] icoL = 15 := by decide

/-! Invariance under presentation: permuted list, rotated faces, global reversal, unused labels -/
example : tv 6 octL.reverse = some 4 := by decide
example : tv 6 (octL.map fun f => (f.2.1, f.2.2, f.1)) = some 4 := by decide
example : tv 6 (octL.map fun f => (f.1, f.2.2, f.2.1)) = some 4 := by decide
example : tv 9 (octL.map fun f => (Fin.natAdd 3 f.1, Fin.natAdd 3 f.2.1, Fin.natAdd 3 f.2.2) : List (Tri 9)) =
    some 4 := by decide

/-! F3 on the tetrahedron cancels everything: the flattened face is the reverse of the opposite face -/
example : step3 0 tetL = some [] := by decide

/-! `addCancel`: removes exactly one listed reverse (any rotation), else appends -/
example : addCancel [((0 : Fin 3), (2 : Fin 3), (1 : Fin 3)), (0, 2, 1)] (0, 1, 2) = [(0, 2, 1)] := by decide
example : addCancel [((2 : Fin 3), (1 : Fin 3), (0 : Fin 3))] (0, 1, 2) = [] := by decide
example : addCancel [((1 : Fin 3), (0 : Fin 3), (2 : Fin 3))] (0, 1, 2) = [] := by decide
example : addCancel [((1 : Fin 3), (2 : Fin 3), (0 : Fin 3))] (0, 1, 2) = [(1, 2, 0), (0, 1, 2)] := by decide

/-! No step on bad stars: cancelling faces at the vertex (star with five edges), a repeated-vertex triangle,
    a star that is not one cycle -/
example : step4 0 (octL ++ [(0,1,3), (0,3,1)]) = none := by decide
example : step3 (0 : Fin 4) [(0,0,1), (0,1,2), (0,2,0)] = none := by decide
example : step3 (0 : Fin 7) [(0,1,2), (0,2,1), (0,3,4)] = none := by decide
example : step4 (0 : Fin 7) [(0,1,2), (0,2,1), (0,3,4), (0,4,3)] = none := by decide

/-! Fuel: the empty list is 0 at any fuel; a nonempty list at fuel 0 is none; an F4 step needs both children,
    so at fuel 1 the octahedron (whose children need more steps) gives none -/
example : tv 0 ([] : List (Tri 3)) = some 0 := by decide
example : tv 0 tetL = none := by decide
example : tv 1 octL = none := by decide

/-! `ub` follows the choice list at F4 steps; at fuel 0 it is the cone bound -/
example : ub 6 [false] octL = 4 := by decide
example : ub 6 [true] octL = 4 := by decide
example : ub 0 [] octL = 4 := by decide

end Tetvol.EvalTests
