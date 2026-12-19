import Tetvol.Cover.Notglued5.N0
import Tetvol.Cover.Notglued5.N1
import Tetvol.Cover.Notglued5.N2
import Tetvol.Cover.Notglued5.N3
import Tetvol.Cover.Notglued5.N4

/-! # The five 6-nets of circumference ≤ 6 at 33–41 vertices that are not capped tubes, checked end to end

The nets of data/openrange-33-41/notglued-33-41.jsonl are the sporadic entries `o33-0 … o34-4` of `Sporadic.C16`, whose
exact shortfall (7, 8, 7, 8, 8, from exact/exact5.out) `C16.sound` certifies. `five_cert`: each is a Chambers 6-net
of circumference at most 6 with that shortfall. `five_exec`: the compiled layer of spec L7 (`NC.netCheckE`,
`circExec`) accepts each face list read through `Fin.val`. Nothing here concerns which nets the list misses. -/

namespace Tetvol.Bridge.Notglued5
open Chambers Tetvol Tetvol.Census TetvolCore Sporadic

/-- the five, in the order of notglued-33-41.jsonl -/
def five : List (Entry × ℤ) := [C16.so33_0, C16.so33_1, C16.so33_2, C16.so34_3, C16.so34_4]

theorem five_V : five.map (·.1.V) = [33, 33, 33, 34, 34] := rfl
theorem five_g : five.map Prod.snd = [7, 8, 7, 8, 8] := rfl

/-- **Each of the five is a Chambers 6-net of circumference ≤ 6 with the recorded shortfall.** -/
theorem five_cert : ∀ p ∈ five, Cert p := by
  intro p hp
  simp only [five, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  exacts [cert0, cert1, cert2, cert3, cert4]

/-- the compiled layer of spec L7 accepts the five -/
theorem five_exec : five.all (fun p => NC.netCheckE p.1.V (p.1.faces.map triVal) &&
    TetvolCore.Circ.circExec p.1.V (p.1.faces.map triVal)) = true := by native_decide

end Tetvol.Bridge.Notglued5
