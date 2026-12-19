import Tetvol.Cover.Assembly
import Tetvol.Cover.Notglued5

/-! The five nets of notglued-33-41.jsonl satisfy the entry certificate of the assembly (`EntryCert`): the compiled
net check passes (`five_exec`) and each is isomorphic to its sporadic entry (`Witnessed`). A first instance of the
per-entry certificate; it says nothing about coverage. -/

namespace Tetvol.Bridge.Notglued5
open Chambers Tetvol Tetvol.Census TetvolCore Sporadic

lemma mem_allEntries {p : Entry × ℤ} (hp : p ∈ C16.entries) : p ∈ Sporadic.allEntries := by
  unfold Sporadic.allEntries
  simp only [List.mem_append]
  exact Or.inr hp

theorem five_entryCert : ∀ p ∈ five, EntryCert p.1.V (p.1.faces.map triVal) := by
  have hx : ∀ p ∈ five, NC.netCheckE p.1.V (p.1.faces.map triVal) = true := by
    intro p hp
    have := List.all_eq_true.mp five_exec p hp
    simp only [Bool.and_eq_true] at this
    exact this.1
  have hm : ∀ p ∈ five, p ∈ C16.entries := by
    intro p hp
    simp only [five, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    exacts [mem0, mem1, mem2, mem3, mem4]
  intro p hp
  refine ⟨hx p hp, fun _ => Or.inr (Or.inl ⟨p, mem_allEntries (hm p hp), ?_⟩)⟩
  have h := netIso_finL (allLt_map_val3 p.1.faces)
  rw [finL_map_val3] at h
  have hV : 0 < p.1.V := by
    simp only [five, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  haveI : Nonempty (Fin p.1.V) := ⟨⟨0, hV⟩⟩
  exact h.symm

end Tetvol.Bridge.Notglued5
