import Tetvol.Cover.Notglued5.Cert

/-! Entry o34-3 of notglued-33-41.jsonl (line 4): the certificate, with the walk [14, 15, 16, 17, 18, 19]. -/

namespace Tetvol.Bridge.Notglued5
open Chambers Tetvol Tetvol.Census TetvolCore Sporadic

theorem mem3 : C16.so34_3 ∈ C16.entries :=
  have h : C16.entries[84]'(by rw [C16.entries_length]; decide) = C16.so34_3 := rfl
  h ▸ List.getElem_mem _
theorem nc3 : Chambers.netCheck C16.so34_3.1.faces ⟨0, by decide⟩ = true := by native_decide
theorem six3 : NC.sixCheck C16.so34_3.1.faces = true := by native_decide
def root3 : Tri 34 := (0, 1, 2)
def walk3 : List (Fin 34) := [14, 15, 16, 17, 18, 19]
theorem paths3 : pathsOK (Net.ofCheck _ _ nc3) root3 (mkPaths (Net.ofCheck _ _ nc3) root3) = true := by
  native_decide
theorem darts3 : (cpairs walk3).all (· ∈ dirEdges C16.so34_3.1.faces) = true := by native_decide
theorem bal3 : balL (Net.ofCheck _ _ nc3) (mkPaths (Net.ofCheck _ _ nc3) root3) walk3 = true := by
  native_decide

theorem cert3 : Cert C16.so34_3 := cert_of mem3 nc3 six3 paths3 walk3 rfl darts3 bal3

end Tetvol.Bridge.Notglued5
