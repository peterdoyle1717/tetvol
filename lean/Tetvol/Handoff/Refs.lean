import Tetvol.Handoff.Explicit

/-! # Four reference nets with a small tight end, one for each type with `a + b = 6` (spec notes/lean-spec-L8-handoff.md §10)

Each has 14 vertices and a tube of length `a + b + gcd a b` with end pieces of 4 vertices. Generated data (a listed cap glued to
itself), checked by the kernel. -/

namespace Tetvol.Handoff
open Chambers Chambers.Tube

/-- the vertex map read from a table of the points with first coordinate in `[0, a)` -/
def look (a b : ℕ) (tab : List ((ℤ × ℤ) × Fin 14)) (z : ℤ × ℤ) : Fin 14 :=
  ((tab.find? fun t => t.1 = wrap a b z).map Prod.snd).getD 0

lemma look_per {a : ℕ} (b : ℕ) (ha : 0 < a) (tab : List ((ℤ × ℤ) × Fin 14)) (z : ℤ × ℤ) :
    look a b tab (z + ((a : ℤ), (b : ℤ))) = look a b tab z := by
  have := wrap_add b ha z 1
  rw [one_smul] at this
  simp only [look, this]

/-- 14 vertices, type (3, 3): cap 0 of the list glued to itself at length 9 -/
def faces33 : List (Tri 14) :=
  [(0, 2, 10), (0, 8, 2), (0, 10, 11), (0, 11, 8), (1, 2, 8), (1, 8, 12), (1, 9, 2), (1, 12, 9), (2, 3, 10), (2, 9, 3), (3, 9, 13), (3,
   13, 10), (4, 6, 13), (4, 9, 12), (4, 12, 6), (4, 13, 9), (5, 6, 12), (5, 8, 11), (5, 11, 6), (5, 12, 8), (6, 7, 13), (6, 11, 7), (7,
   10, 13), (7, 11, 10)]

def tab33 : List ((ℤ × ℤ) × Fin 14) :=
  [((0, 1), 6), ((1, 2), 6), ((2, 3), 6), ((0, 0), 4), ((1, 1), 5), ((2, 2), 7), ((0, -1), 13), ((1, 0), 12), ((2, 1), 11), ((0, -2),
   10), ((1, -1), 9), ((2, 0), 8), ((0, -3), 0), ((1, -2), 3), ((2, -1), 1), ((0, -4), 2), ((1, -3), 2), ((2, -2), 2)]

/-- 14 vertices, type (4, 2): cap 1 of the list glued to itself at length 8 -/
def faces42 : List (Tri 14) :=
  [(0, 2, 11), (0, 8, 2), (0, 11, 12), (0, 12, 8), (1, 2, 8), (1, 3, 9), (1, 8, 10), (1, 9, 2), (1, 10, 3), (2, 9, 11), (3, 10, 13), (3,
   13, 9), (4, 6, 11), (4, 9, 13), (4, 11, 9), (4, 13, 6), (5, 6, 13), (5, 7, 12), (5, 10, 7), (5, 12, 6), (5, 13, 10), (6, 12, 11), (7,
   8, 12), (7, 10, 8)]

def tab42 : List ((ℤ × ℤ) × Fin 14) :=
  [((0, 1), 6), ((2, 2), 5), ((1, 1), 5), ((3, 2), 6), ((0, 0), 4), ((2, 1), 7), ((1, 0), 13), ((3, 1), 12), ((0, -1), 11), ((2, 0),
   10), ((1, -1), 9), ((3, 0), 8), ((0, -2), 0), ((2, -1), 3), ((1, -2), 2), ((3, -1), 1), ((0, -3), 2), ((2, -2), 1)]

/-- 14 vertices, type (5, 1): cap 0 of the list glued to itself at length 7 -/
def faces51 : List (Tri 14) :=
  [(0, 2, 12), (0, 8, 2), (0, 12, 13), (0, 13, 8), (1, 2, 8), (1, 3, 10), (1, 8, 9), (1, 9, 3), (1, 10, 11), (1, 11, 2), (2, 11, 12),
   (3, 9, 10), (4, 6, 9), (4, 8, 13), (4, 9, 8), (4, 13, 6), (5, 6, 13), (5, 7, 11), (5, 10, 6), (5, 11, 10), (5, 12, 7), (5, 13, 12),
   (6, 10, 9), (7, 12, 11)]

def tab51 : List ((ℤ × ℤ) × Fin 14) :=
  [((0, 1), 6), ((1, 1), 5), ((2, 1), 7), ((3, 1), 5), ((4, 1), 6), ((0, 0), 4), ((1, 0), 13), ((2, 0), 12), ((3, 0), 11), ((4, 0), 10),
   ((0, -1), 9), ((1, -1), 8), ((2, -1), 0), ((3, -1), 2), ((4, -1), 1), ((0, -2), 3), ((1, -2), 1), ((2, -2), 2)]

/-- 14 vertices, type (6, 0): cap 0 of the list glued to itself at length 12 -/
def faces60 : List (Tri 14) :=
  [(0, 1, 8), (0, 8, 9), (0, 9, 1), (1, 2, 13), (1, 9, 10), (1, 10, 2), (1, 13, 8), (2, 3, 12), (2, 10, 11), (2, 11, 3), (2, 12, 13),
   (3, 11, 12), (4, 5, 10), (4, 9, 5), (4, 10, 9), (5, 6, 11), (5, 8, 6), (5, 9, 8), (5, 11, 10), (6, 7, 12), (6, 8, 13), (6, 12, 11),
   (6, 13, 7), (7, 13, 12)]

def tab60 : List ((ℤ × ℤ) × Fin 14) :=
  [((0, 0), 6), ((1, 0), 7), ((2, 0), 6), ((3, 0), 5), ((4, 0), 4), ((5, 0), 5), ((0, -1), 8), ((1, -1), 13), ((2, -1), 12), ((3, -1),
   11), ((4, -1), 10), ((5, -1), 9), ((0, -2), 0), ((1, -2), 1), ((2, -2), 2), ((3, -2), 3), ((4, -2), 2), ((5, -2), 1)]

def net33 : Chambers.Net 14 := Net.ofCheck faces33 0 (by decide +kernel)

theorem check33 : TubeCheck net33 3 3 9 (look 3 3 tab33) {4, 5, 6, 7} {0, 1, 2, 3} where
  faces := by decide +kernel
  apart := by decide +kernel
  flat := by decide +kernel
  end0 := by decide +kernel
  end1 := by decide +kernel
  disjoint := by decide +kernel
  cover := by decide +kernel
  near0 := by decide +kernel
  near1 := by decide +kernel
  beyond := by decide +kernel
  fold := by decide +kernel
  deficit := by decide +kernel

def net42 : Chambers.Net 14 := Net.ofCheck faces42 0 (by decide +kernel)

theorem check42 : TubeCheck net42 4 2 8 (look 4 2 tab42) {4, 5, 6, 7} {0, 1, 2, 3} where
  faces := by decide +kernel
  apart := by decide +kernel
  flat := by decide +kernel
  end0 := by decide +kernel
  end1 := by decide +kernel
  disjoint := by decide +kernel
  cover := by decide +kernel
  near0 := by decide +kernel
  near1 := by decide +kernel
  beyond := by decide +kernel
  fold := by decide +kernel
  deficit := by decide +kernel

def net51 : Chambers.Net 14 := Net.ofCheck faces51 0 (by decide +kernel)

theorem check51 : TubeCheck net51 5 1 7 (look 5 1 tab51) {4, 5, 6, 7} {0, 1, 2, 3} where
  faces := by decide +kernel
  apart := by decide +kernel
  flat := by decide +kernel
  end0 := by decide +kernel
  end1 := by decide +kernel
  disjoint := by decide +kernel
  cover := by decide +kernel
  near0 := by decide +kernel
  near1 := by decide +kernel
  beyond := by decide +kernel
  fold := by decide +kernel
  deficit := by decide +kernel

def net60 : Chambers.Net 14 := Net.ofCheck faces60 0 (by decide +kernel)

theorem check60 : TubeCheck net60 6 0 12 (look 6 0 tab60) {4, 5, 6, 7} {0, 1, 2, 3} where
  faces := by decide +kernel
  apart := by decide +kernel
  flat := by decide +kernel
  end0 := by decide +kernel
  end1 := by decide +kernel
  disjoint := by decide +kernel
  cover := by decide +kernel
  near0 := by decide +kernel
  near1 := by decide +kernel
  beyond := by decide +kernel
  fold := by decide +kernel
  deficit := by decide +kernel

/-- a 6-net with a tube of period `(a, b)`, length at least `a + b`, and a tight lower end with a piece of 4 vertices -/
def HasRef (a b : ℕ) : Prop :=
  ∃ (n : ℕ) (N : Chambers.Net n) (T : ℕ) (Z : NetTube N ((a : ℤ), (b : ℤ)) T 1) (K₀ K₁ : Finset (Fin n)),
    N.SixNet ∧ a + b ≤ T ∧ Z.Ends K₀ K₁ ∧ Z.LowEnd K₀ ∧ K₀.card = 4

lemma hasRef_of {a b T : ℕ} {tab : List ((ℤ × ℤ) × Fin 14)} {N : Chambers.Net 14} (h6 : ∀ v, (linkOf N.faces v).length ≤ 6)
    (C : TubeCheck N a b T (look a b tab) {4, 5, 6, 7} {0, 1, 2, 3}) (ha : 0 < a) (ha6 : a ≤ 6) (hb : b ≤ 3) (hT : T ≤ 12) (hab : a + b ≤ T) :
    HasRef a b := by
  obtain ⟨Z, hE, hL⟩ := C.exists_tube ha ha6 hb (by omega) hT (look_per b ha tab)
  exact ⟨14, N, T, Z, _, _, h6, hab, hE, hL, rfl⟩

/-- **The reference nets.** -/
theorem hasRef : ∀ ab ∈ [(3, 3), (4, 2), (5, 1), (6, 0)], HasRef ab.1 ab.2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨hasRef_of (by decide +kernel) check33 (by omega) (by omega) (by omega) (by omega) (by omega),
    hasRef_of (by decide +kernel) check42 (by omega) (by omega) (by omega) (by omega) (by omega),
    hasRef_of (by decide +kernel) check51 (by omega) (by omega) (by omega) (by omega) (by omega),
    hasRef_of (by decide +kernel) check60 (by omega) (by omega) (by omega) (by omega) (by omega)⟩

end Tetvol.Handoff
