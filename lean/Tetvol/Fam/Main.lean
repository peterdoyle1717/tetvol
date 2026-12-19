import Tetvol.Fam.F51
import Tetvol.Fam.F42
import Tetvol.Fam.F33
import Tetvol.Fam.F50

/-!
# The capped tubes of types (5,1), (4,2), (3,3), (5,0), with the terminal families proved

Given the computer check of the direct states of the type, every capped tube of the type at an admissible state, when
it is a 6-net, has shortfall `Gcert` (the table, extended periodically).
-/

namespace Tetvol.Fam
open TetvolCore Tetvol

theorem families51' (hdir : Direct.Checked51) :
    ∀ V i j T s (X Y : Cap 5 1) F, Tube.D51.Adm i j T s → Tube.D51.c ≤ T → Tube.D51.caps[i]? = some X →
      Tube.D51.caps[j]? = some Y → glueTSN X Y T s = some (V, F) → IsNet (netOf F) →
      Tube.D51.Gcert i j T s = some (shortfall (netOf F)) :=
  Tube.families51 hdir terminal51

theorem families42' (hdir : Direct.Checked42) :
    ∀ V i j T s (X Y : Cap 4 2) F, Tube.D42.Adm i j T s → Tube.D42.c ≤ T → Tube.D42.caps[i]? = some X →
      Tube.D42.caps[j]? = some Y → glueTSN X Y T s = some (V, F) → IsNet (netOf F) →
      Tube.D42.Gcert i j T s = some (shortfall (netOf F)) :=
  Tube.families42 hdir terminal42

theorem families33' (hdir : Direct.Checked33) :
    ∀ V i j T s (X Y : Cap 3 3) F, Tube.D33.Adm i j T s → Tube.D33.c ≤ T → Tube.D33.caps[i]? = some X →
      Tube.D33.caps[j]? = some Y → glueTSN X Y T s = some (V, F) → IsNet (netOf F) →
      Tube.D33.Gcert i j T s = some (shortfall (netOf F)) :=
  Tube.families33 hdir terminal33

theorem families50' (hdir : Direct.Checked50) :
    ∀ V i j T s (X Y : Cap 5 0) F, Tube.D50.Adm i j T s → Tube.D50.c ≤ T → Tube.D50.caps[i]? = some X →
      Tube.D50.caps[j]? = some Y → glueTSN X Y T s = some (V, F) → IsNet (netOf F) →
      Tube.D50.Gcert i j T s = some (shortfall (netOf F)) :=
  Tube.families50 hdir terminal50

end Tetvol.Fam
