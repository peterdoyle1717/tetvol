-- Generated alongside scripts/gen-sporadic-lean.py; the union of the chunks.
import Tetvol.Sporadic.C00
import Tetvol.Sporadic.C01
import Tetvol.Sporadic.C02
import Tetvol.Sporadic.C03
import Tetvol.Sporadic.C04
import Tetvol.Sporadic.C05
import Tetvol.Sporadic.C06
import Tetvol.Sporadic.C07
import Tetvol.Sporadic.C08
import Tetvol.Sporadic.C09
import Tetvol.Sporadic.C10
import Tetvol.Sporadic.C11
import Tetvol.Sporadic.C12
import Tetvol.Sporadic.C13
import Tetvol.Sporadic.C14
import Tetvol.Sporadic.C15
import Tetvol.Sporadic.C16

/-!
# The exact shortfall of the 2,486 sporadic nets

The sporadic nets are the 6-nets of circumference at most 6 that are not cap gluings, with 12 to 32 vertices
(data/nongluing-12-28.jsonl, nongluing-29-32.jsonl) and the five with 33 and 34 vertices
(data/openrange-33-41/notglued-33-41.jsonl). Each entry is the file's face list with the recorded g; `sporadic_sound`
proves it is a 6-net on V vertices with tetvol 2V − 10 − g and shortfall g. That the lists are complete is not
claimed here (the enumeration stays a named proposition, Peter's ruling of 2026-12-07).
-/

namespace Tetvol.Sporadic
open Taut Tetvol Tetvol.Census

def allEntries : List (Entry × ℤ) := C00.entries ++ C01.entries ++ C02.entries ++ C03.entries ++ C04.entries ++ C05.entries ++ C06.entries ++ C07.entries ++ C08.entries ++ C09.entries ++ C10.entries ++ C11.entries ++ C12.entries ++ C13.entries ++ C14.entries ++ C15.entries ++ C16.entries

theorem allEntries_length : allEntries.length = 2486 := by
  simp only [allEntries, List.length_append, C00.entries_length, C01.entries_length, C02.entries_length, C03.entries_length, C04.entries_length, C05.entries_length, C06.entries_length, C07.entries_length, C08.entries_length, C09.entries_length, C10.entries_length, C11.entries_length, C12.entries_length, C13.entries_length, C14.entries_length, C15.entries_length, C16.entries_length]

/-- **Every sporadic net is a 6-net with the recorded shortfall g.** -/
theorem sporadic_sound : ∀ p ∈ allEntries, IsNet p.1.net ∧ p.1.net.verts.card = p.1.V ∧
    tetvol p.1.net = p.1.t ∧ shortfall p.1.net = p.2 := by
  intro p hp
  simp only [allEntries, List.mem_append, or_assoc] at hp
  rcases hp with hC00 | hC01 | hC02 | hC03 | hC04 | hC05 | hC06 | hC07 | hC08 | hC09 | hC10 | hC11 | hC12 | hC13 | hC14 | hC15 | hC16
  · exact C00.sound p hC00
  · exact C01.sound p hC01
  · exact C02.sound p hC02
  · exact C03.sound p hC03
  · exact C04.sound p hC04
  · exact C05.sound p hC05
  · exact C06.sound p hC06
  · exact C07.sound p hC07
  · exact C08.sound p hC08
  · exact C09.sound p hC09
  · exact C10.sound p hC10
  · exact C11.sound p hC11
  · exact C12.sound p hC12
  · exact C13.sound p hC13
  · exact C14.sound p hC14
  · exact C15.sound p hC15
  · exact C16.sound p hC16

end Tetvol.Sporadic
