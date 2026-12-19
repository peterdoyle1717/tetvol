import Tetvol.Cover.Notglued5.Cert

/-! Entry o33-1 of notglued-33-41.jsonl (line 2): the certificate, with the walk [9, 10, 11, 12, 13, 14]. -/

namespace Tetvol.Bridge.Notglued5
open Chambers Tetvol Tetvol.Census TetvolCore Sporadic

theorem mem1 : C16.so33_1 ∈ C16.entries :=
  have h : C16.entries[82]'(by rw [C16.entries_length]; decide) = C16.so33_1 := rfl
  h ▸ List.getElem_mem _
theorem nc1 : Chambers.netCheck C16.so33_1.1.faces ⟨0, by decide⟩ = true := by native_decide
theorem six1 : NC.sixCheck C16.so33_1.1.faces = true := by native_decide
def root1 : Tri 33 := (0, 1, 2)
def walk1 : List (Fin 33) := [9, 10, 11, 12, 13, 14]
theorem paths1 : pathsOK (Net.ofCheck _ _ nc1) root1 (mkPaths (Net.ofCheck _ _ nc1) root1) = true := by
  native_decide
theorem darts1 : (cpairs walk1).all (· ∈ dirEdges C16.so33_1.1.faces) = true := by native_decide
theorem bal1 : balL (Net.ofCheck _ _ nc1) (mkPaths (Net.ofCheck _ _ nc1) root1) walk1 = true := by
  native_decide

theorem cert1 : Cert C16.so33_1 := cert_of mem1 nc1 six1 paths1 walk1 rfl darts1 bal1

end Tetvol.Bridge.Notglued5
