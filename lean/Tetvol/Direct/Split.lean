import Mathlib.Tactic

/-! A property of every entry of a list, from its pieces of `b` entries. -/

namespace Tetvol.Direct

theorem forall_of_pieces {α : Type*} {l : List α} {p : α → Prop} (b m : ℕ) (hl : l.length ≤ b * m)
    (h : ∀ r < m, ∀ e ∈ (l.drop (b * r)).take b, p e) : ∀ e ∈ l, p e := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  have hb : 0 < b := Nat.pos_of_ne_zero fun h0 => by subst h0; omega
  have hr : i / b < m := Nat.div_lt_of_lt_mul (by omega)
  refine h (i / b) hr _ (List.mem_iff_getElem.mpr ⟨i % b, ?_, ?_⟩)
  · have := Nat.div_add_mod i b
    have := Nat.mod_lt i hb
    simp only [List.length_take, List.length_drop]; omega
  · simp only [List.getElem_take, List.getElem_drop, Nat.div_add_mod]

end Tetvol.Direct
