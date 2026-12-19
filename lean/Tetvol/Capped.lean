import Tetvol.DirectChecked
import Tetvol.T60.BaseChecked
import Tetvol.Fam.Main
import Tetvol.Tube.T21
import Tetvol.Tube.T22
import Tetvol.Tube.T30
import Tetvol.Tube.T31
import Tetvol.Tube.T32
import Tetvol.Tube.T40
import Tetvol.Tube.T41
import Tetvol.T60Main

/-!
# Every capped tube of circumference type at most 6, with every computer check discharged

For each of the twelve tube types: every gluing of two listed caps at an admissible state that is a 6-net has
shortfall `Gcert` (the dp table, extended periodically). No hypothesis: the direct-state checks
(`Tetvol/DirectChecked.lean`) and the base check of Theorem T (`Tetvol/T60/BaseChecked.lean`) are proved by
`native_decide`, chunk by chunk. Built on doob only (the chunks take hours); not in the root import.
-/

namespace Tetvol.Capped
open TetvolCore Tetvol

theorem capped21 :
    ∀ V i j T s (X Y : Cap 2 1) F, Tube.D21.Adm i j T s → Tube.D21.c ≤ T → Tube.D21.caps[i]? = some X →
      Tube.D21.caps[j]? = some Y → glueTSN X Y T s = some (V, F) → IsNet (netOf F) →
      Tube.D21.Gcert i j T s = some (shortfall (netOf F)) :=
  Tube.families21_all Direct.checked21

theorem capped22 :
    ∀ V i j T s (X Y : Cap 2 2) F, Tube.D22.Adm i j T s → Tube.D22.c ≤ T → Tube.D22.caps[i]? = some X →
      Tube.D22.caps[j]? = some Y → glueTSN X Y T s = some (V, F) → IsNet (netOf F) →
      Tube.D22.Gcert i j T s = some (shortfall (netOf F)) :=
  Tube.families22_all Direct.checked22

theorem capped30 :
    ∀ V i j T s (X Y : Cap 3 0) F, Tube.D30.Adm i j T s → Tube.D30.c ≤ T → Tube.D30.caps[i]? = some X →
      Tube.D30.caps[j]? = some Y → glueTSN X Y T s = some (V, F) → IsNet (netOf F) →
      Tube.D30.Gcert i j T s = some (shortfall (netOf F)) :=
  Tube.families30_all Direct.checked30

theorem capped31 :
    ∀ V i j T s (X Y : Cap 3 1) F, Tube.D31.Adm i j T s → Tube.D31.c ≤ T → Tube.D31.caps[i]? = some X →
      Tube.D31.caps[j]? = some Y → glueTSN X Y T s = some (V, F) → IsNet (netOf F) →
      Tube.D31.Gcert i j T s = some (shortfall (netOf F)) :=
  Tube.families31_all Direct.checked31

theorem capped32 :
    ∀ V i j T s (X Y : Cap 3 2) F, Tube.D32.Adm i j T s → Tube.D32.c ≤ T → Tube.D32.caps[i]? = some X →
      Tube.D32.caps[j]? = some Y → glueTSN X Y T s = some (V, F) → IsNet (netOf F) →
      Tube.D32.Gcert i j T s = some (shortfall (netOf F)) :=
  Tube.families32_all Direct.checked32

theorem capped40 :
    ∀ V i j T s (X Y : Cap 4 0) F, Tube.D40.Adm i j T s → Tube.D40.c ≤ T → Tube.D40.caps[i]? = some X →
      Tube.D40.caps[j]? = some Y → glueTSN X Y T s = some (V, F) → IsNet (netOf F) →
      Tube.D40.Gcert i j T s = some (shortfall (netOf F)) :=
  Tube.families40_all Direct.checked40

theorem capped41 :
    ∀ V i j T s (X Y : Cap 4 1) F, Tube.D41.Adm i j T s → Tube.D41.c ≤ T → Tube.D41.caps[i]? = some X →
      Tube.D41.caps[j]? = some Y → glueTSN X Y T s = some (V, F) → IsNet (netOf F) →
      Tube.D41.Gcert i j T s = some (shortfall (netOf F)) :=
  Tube.families41_all Direct.checked41

theorem capped33 :
    ∀ V i j T s (X Y : Cap 3 3) F, Tube.D33.Adm i j T s → Tube.D33.c ≤ T → Tube.D33.caps[i]? = some X →
      Tube.D33.caps[j]? = some Y → glueTSN X Y T s = some (V, F) → IsNet (netOf F) →
      Tube.D33.Gcert i j T s = some (shortfall (netOf F)) :=
  Fam.families33' Direct.checked33

theorem capped42 :
    ∀ V i j T s (X Y : Cap 4 2) F, Tube.D42.Adm i j T s → Tube.D42.c ≤ T → Tube.D42.caps[i]? = some X →
      Tube.D42.caps[j]? = some Y → glueTSN X Y T s = some (V, F) → IsNet (netOf F) →
      Tube.D42.Gcert i j T s = some (shortfall (netOf F)) :=
  Fam.families42' Direct.checked42

theorem capped50 :
    ∀ V i j T s (X Y : Cap 5 0) F, Tube.D50.Adm i j T s → Tube.D50.c ≤ T → Tube.D50.caps[i]? = some X →
      Tube.D50.caps[j]? = some Y → glueTSN X Y T s = some (V, F) → IsNet (netOf F) →
      Tube.D50.Gcert i j T s = some (shortfall (netOf F)) :=
  Fam.families50' Direct.checked50

theorem capped51 :
    ∀ V i j T s (X Y : Cap 5 1) F, Tube.D51.Adm i j T s → Tube.D51.c ≤ T → Tube.D51.caps[i]? = some X →
      Tube.D51.caps[j]? = some Y → glueTSN X Y T s = some (V, F) → IsNet (netOf F) →
      Tube.D51.Gcert i j T s = some (shortfall (netOf F)) :=
  Fam.families51' Direct.checked51

theorem capped60 :
    ∀ V i j T s (X Y : Cap 6 0) F, Tube.D60.Adm i j T s → Tube.D60.c ≤ T → Tube.D60.caps[i]? = some X →
      Tube.D60.caps[j]? = some Y → glueTSN X Y T s = some (V, F) → IsNet (netOf F) →
      Tube.D60.Gcert i j T s = some (shortfall (netOf F)) :=
  T60.families60' Direct.checked60 T60.Base.checked

end Tetvol.Capped
