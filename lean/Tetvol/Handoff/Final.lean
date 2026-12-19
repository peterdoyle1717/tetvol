import Tetvol.Handoff.Assemble

/-! # The exact value on every 6-net of circumference at most 6, from five named inputs

`exact_sixNet`: the generated lists are complete at 12 to 34 vertices (`Seeds5Complete`), the finite certificate holds to 34
(`FiniteCert`), the check over marked tubes holds (`MarkCert`), the capped tubes have their listed values (`CappedExact`), and the
end of a long tube reappears in a small net (`Splice`, Chambers' side). Then the shortfall of every 6-net of discrete
circumference at most 6 is the one of its own witness. -/

namespace Tetvol.Handoff
open TetvolCore.Cover Tetvol.Bridge

theorem exact_sixNet {seeds : ℕ → List (List (ℕ × ℕ × ℕ))} (hs : ∀ n, 12 ≤ n → n ≤ 34 → Seeds5Complete seeds n)
    (hfin : FiniteCert seeds 34) (hmark : MarkCert seeds) (hcap : CappedExact) (hsp : Splice) {n : ℕ} (N : Chambers.Net n)
    (h6 : N.SixNet) (hc : Chambers.cDisc N ≤ 6) : ExactWitness (toT N) :=
  exact_all hs hfin hcap (largeGluing_of_splice
    (fun n h4 h33 => covers_gen seeds 34 hs (fun m h1 h2 F hF => (hfin m h1 (by omega) F hF).1) n h4 (by omega))
    (fun n h4 h33 F hF => (hfin n h4 (by omega) F hF).2.1) hmark hsp) N h6 hc

end Tetvol.Handoff
