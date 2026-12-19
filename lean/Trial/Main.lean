import Trial.Grow
open Trial

def readNets (path : String) : IO (Array RNet) := do
  let s ← IO.FS.readFile path
  let mut out := #[]
  for l in s.splitOn "\n" do
    if l.trim.isEmpty then continue
    match parseLine l with
    | some N => out := out.push N
    | none => throw (IO.userError s!"bad net in {path}")
  return out

/-- growtrial PREV SEEDS OUT: S_{V} from S_{V-1} (PREV) and the minimum-degree-5 nets (SEEDS) -/
def main (args : List String) : IO Unit := do
  let [prev, seeds, outp] := args | throw (IO.userError "usage: growtrial PREV SEEDS OUT")
  let t0 ← IO.monoMsNow
  let P ← readNets prev
  let Sd ← readNets seeds
  let t1 ← IO.monoMsNow
  let kids := P.foldl (fun acc N => acc ++ N.children) #[]
  let t2 ← IO.monoMsNow
  let all := dedup (kids ++ Sd.filter (·.reduced))
  let t3 ← IO.monoMsNow
  IO.FS.writeFile outp (String.intercalate "\n" (all.toList.map (·.toLine)) ++ "\n")
  IO.println s!"prev {P.size} seeds {Sd.size} children {kids.size} classes {all.size}"
  IO.println s!"ms: read {t1 - t0} children {t2 - t1} canon+dedup {t3 - t2}"
