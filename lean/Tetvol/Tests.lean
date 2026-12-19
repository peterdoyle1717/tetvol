import Tetvol.Check

/-!
# Regression tests for the definitions

`IsNet` accepts the tetrahedron, the octahedron and the icosahedron, and rejects: the empty net; a triangle with a
repeated vertex; a face listed twice (cyclically rotated, or reversed); an incoherently oriented tetrahedron; two
disjoint tetrahedra; the 7-vertex torus (every condition holds except Euler's); the bipyramid over a heptagon (every
condition holds except the degree bound); two tetrahedra sharing a vertex (the link of that vertex is disconnected).
-/

namespace Tetvol
open Taut

abbrev F (n : ℕ) := Finset (Fin n × Fin n × Fin n)

def tetF : F 4 := {(0,1,2), (0,2,3), (0,3,1), (3,2,1)}
def octF : F 6 := {(0,1,2), (0,2,3), (0,3,4), (0,4,1), (5,2,1), (5,3,2), (5,4,3), (5,1,4)}
/-- the icosahedron: apex 0, upper ring 1..5, lower ring 6..10, apex 11 -/
def icoF : F 12 :=
  {(0,1,2), (0,2,3), (0,3,4), (0,4,5), (0,5,1),
   (1,6,2), (2,7,3), (3,8,4), (4,9,5), (5,10,1),
   (2,6,7), (3,7,8), (4,8,9), (5,9,10), (1,10,6),
   (11,7,6), (11,8,7), (11,9,8), (11,10,9), (11,6,10)}

theorem tet_isNet : IsNet (⟨tetF⟩ : Net (Fin 4)) := by decide
set_option maxRecDepth 100000 in
theorem oct_isNet : IsNet (⟨octF⟩ : Net (Fin 6)) := by decide
theorem ico_isNet : IsNet (⟨icoF⟩ : Net (Fin 12)) := by native_decide

theorem empty_not_isNet : ¬ IsNet (⟨∅⟩ : Net (Fin 4)) := by native_decide
theorem degenerate_not_isNet : ¬ IsNet (⟨{(0,1,2), (0,2,3), (0,3,1), (3,2,1), (1,1,2)}⟩ : Net (Fin 4)) := by native_decide
theorem rotated_twice_not_isNet : ¬ IsNet (⟨{(0,1,2), (0,2,3), (0,3,1), (3,2,1), (1,2,0)}⟩ : Net (Fin 4)) := by
  native_decide
theorem reversed_twice_not_isNet : ¬ IsNet (⟨{(0,1,2), (0,2,3), (0,3,1), (3,2,1), (0,2,1)}⟩ : Net (Fin 4)) := by
  native_decide
/-- one face of the tetrahedron reversed: a sphere, but not coherently oriented -/
theorem incoherent_not_isNet : ¬ IsNet (⟨{(0,1,2), (0,2,3), (0,3,1), (1,2,3)}⟩ : Net (Fin 4)) := by native_decide
theorem incoherent_isSphere2 : IsSphere2 (Net.σ (⟨{(0,1,2), (0,2,3), (0,3,1), (1,2,3)}⟩ : Net (Fin 4))) := by
  native_decide
theorem two_tets_not_isNet :
    ¬ IsNet (⟨{(0,1,2), (0,2,3), (0,3,1), (3,2,1), (4,5,6), (4,6,7), (4,7,5), (7,6,5)}⟩ : Net (Fin 8)) := by
  native_decide

/-- the 7-vertex torus: triangles (i, i+1, i+3) and (i, i+3, i+2) mod 7 -/
def torusF : F 7 := Finset.univ.biUnion fun i : Fin 7 => {(i, i + 1, i + 3), (i, i + 3, i + 2)}
theorem torus_not_isNet : ¬ IsNet (⟨torusF⟩ : Net (Fin 7)) := by native_decide
instance {n : ℕ} (σ : Finset (Finset (Fin n))) : Decidable (IsClosedSurface σ) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _) ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

/-- on the torus every condition holds except Euler's formula (V + F = 7 + 14 ≠ E + 2 = 23) -/
theorem torus_fields :
    (∀ f ∈ torusF, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.1 ≠ f.2.2) ∧
    (∀ f ∈ torusF, ∀ g ∈ torusF, tri f = tri g → f = g) ∧
    IsClosedSurface (Net.σ (⟨torusF⟩ : Net (Fin 7))) ∧
    (∀ u v : Fin 7, u < v → dcount torusF u v = dcount torusF v u) ∧
    (∀ v, (⟨torusF⟩ : Net (Fin 7)).deg v ≤ 6) ∧
    ¬ ((vertsOf (Net.σ (⟨torusF⟩ : Net (Fin 7)))).card + (Net.σ (⟨torusF⟩ : Net (Fin 7))).card =
      (edgesOf (Net.σ (⟨torusF⟩ : Net (Fin 7)))).card + 2) := by
  native_decide

/-- the bipyramid over a heptagon: apexes 0 and 8, ring 1..7 -/
def bipy7F : F 9 := Finset.univ.biUnion fun i : Fin 7 =>
  {((0 : Fin 9), i.castSucc.succ, (i + 1).castSucc.succ), ((8 : Fin 9), (i + 1).castSucc.succ, i.castSucc.succ)}
theorem bipy7_not_isNet : ¬ IsNet (⟨bipy7F⟩ : Net (Fin 9)) := by native_decide
/-- the heptagonal bipyramid is a coherently oriented sphere; only the degree bound fails -/
theorem bipy7_fields :
    (∀ f ∈ bipy7F, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.1 ≠ f.2.2) ∧
    (∀ f ∈ bipy7F, ∀ g ∈ bipy7F, tri f = tri g → f = g) ∧
    IsSphere2 (Net.σ (⟨bipy7F⟩ : Net (Fin 9))) ∧
    (∀ u v : Fin 9, u < v → dcount bipy7F u v = dcount bipy7F v u) ∧
    (⟨bipy7F⟩ : Net (Fin 9)).deg 0 = 7 := by
  native_decide

/-- two tetrahedra sharing the vertex 0: the link of 0 is two disjoint triangles -/
def pinchF : F 7 := {(0,1,2), (0,2,3), (0,3,1), (3,2,1), (0,4,5), (0,5,6), (0,6,4), (6,5,4)}
theorem pinch_link_disconnected :
    ¬ ConnOn (linkGraph (Net.σ (⟨pinchF⟩ : Net (Fin 7))) 0) (linkVerts (Net.σ (⟨pinchF⟩ : Net (Fin 7))) 0) := by
  native_decide
theorem pinch_not_isNet : ¬ IsNet (⟨pinchF⟩ : Net (Fin 7)) := by native_decide

end Tetvol
