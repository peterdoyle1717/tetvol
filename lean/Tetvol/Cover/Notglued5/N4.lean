import Tetvol.Cover.Notglued5.Cert

/-! Entry o34-4 of notglued-33-41.jsonl (line 5): the certificate, with the walk [9, 10, 11, 12, 13, 14]. -/

namespace Tetvol.Bridge.Notglued5
open Chambers Tetvol Tetvol.Census TetvolCore Sporadic

theorem mem4 : C16.so34_4 ∈ C16.entries :=
  have h : C16.entries[85]'(by rw [C16.entries_length]; decide) = C16.so34_4 := rfl
  h ▸ List.getElem_mem _
theorem nc4 : Chambers.netCheck C16.so34_4.1.faces ⟨0, by decide⟩ = true := by native_decide
theorem six4 : NC.sixCheck C16.so34_4.1.faces = true := by native_decide
def root4 : Tri 34 := (0, 1, 2)
def walk4 : List (Fin 34) := [9, 10, 11, 12, 13, 14]
theorem paths4 : pathsOK (Net.ofCheck _ _ nc4) root4 (mkPaths (Net.ofCheck _ _ nc4) root4) = true := by
  native_decide
theorem darts4 : (cpairs walk4).all (· ∈ dirEdges C16.so34_4.1.faces) = true := by native_decide
theorem bal4 : balL (Net.ofCheck _ _ nc4) (mkPaths (Net.ofCheck _ _ nc4) root4) walk4 = true := by
  native_decide

theorem cert4 : Cert C16.so34_4 := cert_of mem4 nc4 six4 paths4 walk4 rfl darts4 bal4

end Tetvol.Bridge.Notglued5
