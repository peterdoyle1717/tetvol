import Tetvol.Cover.Notglued5.Cert

/-! Entry o33-0 of notglued-33-41.jsonl (line 1): the certificate, with the walk [14, 15, 16, 17, 18, 19]. -/

namespace Tetvol.Bridge.Notglued5
open Chambers Tetvol Tetvol.Census TetvolCore Sporadic

theorem mem0 : C16.so33_0 ∈ C16.entries :=
  have h : C16.entries[81]'(by rw [C16.entries_length]; decide) = C16.so33_0 := rfl
  h ▸ List.getElem_mem _
theorem nc0 : Chambers.netCheck C16.so33_0.1.faces ⟨0, by decide⟩ = true := by native_decide
theorem six0 : NC.sixCheck C16.so33_0.1.faces = true := by native_decide
def root0 : Tri 33 := (0, 1, 2)
def walk0 : List (Fin 33) := [14, 15, 16, 17, 18, 19]
theorem paths0 : pathsOK (Net.ofCheck _ _ nc0) root0 (mkPaths (Net.ofCheck _ _ nc0) root0) = true := by
  native_decide
theorem darts0 : (cpairs walk0).all (· ∈ dirEdges C16.so33_0.1.faces) = true := by native_decide
theorem bal0 : balL (Net.ofCheck _ _ nc0) (mkPaths (Net.ofCheck _ _ nc0) root0) walk0 = true := by
  native_decide

theorem cert0 : Cert C16.so33_0 := cert_of mem0 nc0 six0 paths0 walk0 rfl darts0 bal0

end Tetvol.Bridge.Notglued5
