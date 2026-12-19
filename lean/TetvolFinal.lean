import Tetvol.Capped
import Tetvol.Handoff.Spliced
import TetvolChunks
import TetvolMarkCert

/-!
# The exact value of tetvol on every 6-net of circumference at most 6

The certificates joined to `Handoff.exact_sixNet_of_certs`. What is left as a hypothesis is the completeness of the enumerated lists of
6-nets of minimum degree 5 at 12 to 34 vertices. Built on doob only: TetvolChunks and TetvolMarkCert are generated there
(scripts/gen-chunks-lean.py, scripts/gen-marks-lean.py), and Tetvol.Capped takes hours.
-/

namespace Tetvol
open Bridge

/-- the twelve capped-tube theorems, together -/
theorem cappedExact : CappedExact := by
  intro D hD
  simp only [twelve, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [Capped.capped21, Capped.capped22, Capped.capped30, Capped.capped31, Capped.capped32, Capped.capped40, Capped.capped41,
    Capped.capped33, Capped.capped42, Capped.capped50, Capped.capped51, Capped.capped60]

/-- **Main theorem.** Every 6-net of discrete circumference at most 6 has the exact shortfall of its own witness, if the enumerated lists
are complete. -/
theorem exact_sixNet (hs : ∀ n, 12 ≤ n → n ≤ 34 → Seeds5Complete seeds n) {n : ℕ} (N : Chambers.Net n) (h6 : N.SixNet)
    (hc : Chambers.cDisc N ≤ 6) : ExactWitness (toT N) :=
  Handoff.exact_sixNet_of_certs hs Chunks.finiteCert MarkChecks.markCert cappedExact N h6 hc

end Tetvol
