import Tetvol.LocLab

/-!
# Targets for the (6,0) terminal family (spec notes/lean-spec-T60.md §9.4), for hand-off

Statements with informal proofs, offered to Goedel-Prover through the mechanics manager (2026-12-09); proved here
while Goedel-Prover cannot run.
-/

namespace Tetvol
open Taut TetvolCore

section
variable {p q : ℕ}

/-- a vertex of the bottom cap's piece, at most `M` up: `B`, or a lattice point of level at most `M` -/
def LowM (p q : ℕ) (M : ℤ) : SV → Prop
  | .B _ => True
  | .U _ => False
  | .L x y => level p q (x, y) ≤ M

lemma not_has_of_notLow {M : ℤ} {u : STri} (hu : ¬ LowM p q M u.1 ∧ ¬ LowM p q M u.2.1 ∧ ¬ LowM p q M u.2.2)
    {s : SV} (hs : LowM p q M s) : STri.has u s = false := by
  rcases h : STri.has u s with _ | _
  · rfl
  · rw [has_iff] at h
    rcases h with rfl | rfl | rfl
    exacts [absurd hs hu.1, absurd hs hu.2.1, absurd hs hu.2.2]

lemma notLow_of_top {M T : ℤ} (hT : M + ((p : ℤ) + q) < T) {u : SV} (h : TopV p q T u) : ¬ LowM p q M u := by
  cases u with
  | B i => simp [TopV] at h
  | U k => simp [LowM]
  | L x y => simp only [TopV, LowM] at h ⊢; omega

/-- **The patch of a long gluing** (generalises `mem_Q_of_low`, which is the case `M = c`). For a gluing longer
than `M + c`, a face with a vertex at most `M` up lies in the bottom cap's faces or in the lattice up to `M + c`.

Informal proof. `symG_parts`: the faces are the bottom cap's `SX`, the top cap's `SY` and the band `latS T`.
A face of `SY` has every vertex `U` or a lattice point of level at least `T − c > M` (`TopV`), so no vertex at most
`M` up. A face of the band lies in `latUpTo (M + c)` or in `latMid (M + c) T` (`mem_latS_split`, as `M + c < T`); a
face of `latMid (M + c) T` has every vertex above level `M` (`latMid_above`), so it has no such vertex. -/
theorem mem_patch_of_low (hc : 0 < p + q) {X Y : Cap p q} (hFX : F2 X) (hFY : F2 Y) {w : ℤ × ℤ} {M : ℤ} (hM : 0 ≤ M)
    (hT : M + ((p : ℤ) + q) < level p q w) {S : List STri} (hS : symG X Y w = some S) {SX : List STri}
    (hSX : capS X = some SX) {u : STri} (hu : u ∈ S) {s : SV} (hs : LowM p q M s) (hus : STri.has u s = true) :
    u ∈ SX ++ latUpTo p q (M + ((p : ℤ) + q)) := by
  obtain ⟨SY, rfl, hSY⟩ := symG_parts hc hFX hFY (by omega) hS hSX
  rw [List.mem_append, List.mem_append] at hu
  rw [List.mem_append]
  rcases hu with (hu | hu) | hu
  · exact Or.inl hu
  · obtain ⟨a1, a2, a3⟩ := hSY u hu
    rw [not_has_of_notLow ⟨notLow_of_top hT a1, notLow_of_top hT a2, notLow_of_top hT a3⟩ hs] at hus
    cases hus
  · rcases (mem_latS_split hc hT u).1 hu with h | h
    · exact Or.inr h
    · obtain ⟨z, sh, rfl, h1, h2, h3⟩ := latMid_above hc h
      have hh : ∀ z' : ℤ × ℤ, M < level p q z' → ¬ LowM p q M (lv p q z') := by
        intro z' hz'
        show ¬ level p q ((reduceMod p q z').1, (reduceMod p q z').2) ≤ M
        have e : level p q ((reduceMod p q z').1, (reduceMod p q z').2) = level p q z' := level_reduceMod z'
        rw [e]; omega
      rw [not_has_of_notLow ⟨hh _ (by omega), hh _ (by omega), hh _ (by omega)⟩ hs] at hus
      cases hus

end

end Tetvol
