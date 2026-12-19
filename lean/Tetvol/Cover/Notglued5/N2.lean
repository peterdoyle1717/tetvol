import Tetvol.Cover.Notglued5.Cert

/-! Entry o33-2 of notglued-33-41.jsonl (line 3): the certificate, with the walk [9, 10, 11, 12, 13, 14]. -/

namespace Tetvol.Bridge.Notglued5
open Chambers Tetvol Tetvol.Census TetvolCore Sporadic

theorem mem2 : C16.so33_2 ∈ C16.entries :=
  have h : C16.entries[83]'(by rw [C16.entries_length]; decide) = C16.so33_2 := rfl
  h ▸ List.getElem_mem _
theorem nc2 : Chambers.netCheck C16.so33_2.1.faces ⟨0, by decide⟩ = true := by native_decide
theorem six2 : NC.sixCheck C16.so33_2.1.faces = true := by native_decide
def root2 : Tri 33 := (0, 1, 2)
def walk2 : List (Fin 33) := [9, 10, 11, 12, 13, 14]
theorem paths2 : pathsOK (Net.ofCheck _ _ nc2) root2 (mkPaths (Net.ofCheck _ _ nc2) root2) = true := by
  native_decide
theorem darts2 : (cpairs walk2).all (· ∈ dirEdges C16.so33_2.1.faces) = true := by native_decide
theorem bal2 : balL (Net.ofCheck _ _ nc2) (mkPaths (Net.ofCheck _ _ nc2) root2) walk2 = true := by
  native_decide

theorem cert2 : Cert C16.so33_2 := cert_of mem2 nc2 six2 paths2 walk2 rfl darts2 bal2

end Tetvol.Bridge.Notglued5
