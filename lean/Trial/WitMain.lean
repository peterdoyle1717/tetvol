import TetvolSeeds
open TetvolCore TetvolCore.Cover TetvolCore.Wit Tetvol

/-- mkhints N OUT: one hint per generated entry at N vertices, in the order of `gen` (data/hints, untrusted). An entry
with no gluing gets `-` if `circExec` rejects it, else `L`. Work is split into tasks. -/
def main (args : List String) : IO Unit := do
  let [a, out] := args | throw (IO.userError "usage: mkhints N OUT")
  let n := a.toNat!
  let t0 ← IO.monoMsNow
  let L := (gen seeds n).toArray
  IO.println s!"n {n} entries {L.size}"
  let t1 ← IO.monoMsNow
  let mut ts : Array (Task (List (List Face × String))) := #[]
  for t in List.range 12 do
    let (m, d) := typeSize t
    for i in List.range m do
      ts := ts.push (Task.spawn fun _ => (List.range m).flatMap fun j => (List.range d).filterMap fun s =>
        (hintKey n t i j s).map fun K => (K, s!"{t} {i} {j} {s}"))
  let mut M : Std.HashMap (List Face) String := {}
  let mut g := 0
  for t in ts do
    for (K, h) in t.get do
      g := g + 1
      M := M.insertIfNew K h
  IO.println s!"gluings {g} distinct {M.size}"
  let t2 ← IO.monoMsNow
  let B := 50
  let es := (Array.range (L.size / B + 1)).map fun k => Task.spawn fun _ =>
    (L.extract (k * B) (k * B + B)).map fun F =>
      match (key n F).bind (M[·]?) with
      | some h => h
      | none => if Circ.circExec n F then "L" else "-"
  let hs := es.flatMap Task.get
  let t3 ← IO.monoMsNow
  IO.println s!"glue {(hs.filter fun h => h != "L" && h != "-").size} list {(hs.filter (· == "L")).size} wide {(hs.filter (· == "-")).size}"
  IO.println s!"ms gen {t1 - t0} gluings {t2 - t1} entries {t3 - t2}"
  IO.FS.writeFile out (String.intercalate "\n" hs.toList ++ "\n")
