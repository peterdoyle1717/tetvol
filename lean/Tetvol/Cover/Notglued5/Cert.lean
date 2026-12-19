import Tetvol.Cover.EntryCert
import Tetvol.Sporadic.C16

/-! # The five 6-nets of circumference ≤ 6 at 33–41 vertices that are not capped tubes: the certificate

`Cert p`: the entry's faces are a Chambers net (Chambers' `netCheck`, root 0), a 6-net, with circumference at most 6
and the recorded shortfall. `cert_of` assembles it from Chambers' net check, the six-link bound, one balanced closed
walk of 6 steps checked against a checked table of dual paths (`balLen_le_of_walk`), and `C16.sound` (the exact
shortfall). The walks were found by an unverified search over `TetvolCore.Circ.testW`; Lean checks each. -/

namespace Tetvol.Bridge.Notglued5
open Chambers Tetvol Tetvol.Census TetvolCore Sporadic

/-- the facts certified for one entry -/
def Cert (p : Entry × ℤ) : Prop :=
  ∃ M : Chambers.Net p.1.V, M.faces = p.1.faces ∧ M.SixNet ∧ M.balLen ≤ 6 ∧ shortfall (toT M) = p.2

lemma cert_of {p : Entry × ℤ} (hp : p ∈ C16.entries) {r : Fin p.1.V} (hc : Chambers.netCheck p.1.faces r = true)
    (hs : NC.sixCheck p.1.faces = true) {root : Tri p.1.V} {P : List (Tri p.1.V × List (Fin p.1.V × Fin p.1.V))}
    (hP : pathsOK (Net.ofCheck p.1.faces r hc) root P = true) (l : List (Fin p.1.V)) (hl : l.length = 6)
    (hd : (cpairs l).all (· ∈ dirEdges p.1.faces) = true) (hb : balL (Net.ofCheck p.1.faces r hc) P l = true) :
    Cert p := by
  refine ⟨Net.ofCheck p.1.faces r hc, rfl, ?_, ?_, (C16.sound p hp).2.2.2⟩
  · intro v
    simp only [NC.sixCheck, List.all_eq_true, decide_eq_true_eq] at hs
    have := hs v (List.mem_finRange v)
    rwa [nc_linkOf] at this
  · have := balLen_le_of_walk (Net.ofCheck p.1.faces r hc) hP l hd hb
    rwa [hl] at this

end Tetvol.Bridge.Notglued5
