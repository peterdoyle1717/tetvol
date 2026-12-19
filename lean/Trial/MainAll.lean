import Trial.GrowAll
open Trial

def readNets (path : String) : IO (Array RNet) := do
  if !(← System.FilePath.pathExists path) then return #[]
  let s ← IO.FS.readFile path
  let mut out := #[]
  for l in s.splitOn "\n" do
    if l.trim.isEmpty then continue
    match parseLine l with
    | some N => out := out.push N
    | none => throw (IO.userError s!"bad net in {path}")
  return out

/-- growall SEEDDIR VMAX [OUTDIR]: all 6-nets from the tetrahedron to VMAX vertices, seeds SEEDDIR/md5-V.lines -/
def main (args : List String) : IO Unit := do
  let (sd, vmax, outd) ← match args with
    | [s, v] => pure (s, v.toNat!, none)
    | [s, v, o] => pure (s, v.toNat!, some o)
    | _ => throw (IO.userError "usage: growall SEEDDIR VMAX [OUTDIR]")
  let some tet := fromFaces 4 #[(0, 1, 2), (0, 2, 3), (0, 3, 1), (1, 3, 2)] | throw (IO.userError "tet")
  let mut cur : Array RNet := #[tet]
  IO.println s!"V 4 classes 1"
  for V in [5:vmax + 1] do
    let t0 ← IO.monoMsNow
    let Sd ← readNets s!"{sd}/md5-{V}.lines"
    let kids := cur.foldl (fun acc N => acc ++ N.childrenAll) #[]
    let t1 ← IO.monoMsNow
    cur := dedup (kids ++ Sd)
    let t2 ← IO.monoMsNow
    IO.println s!"V {V} seeds {Sd.size} children {kids.size} classes {cur.size} ms children {t1 - t0} canon+dedup {t2 - t1}"
    if let some o := outd then
      IO.FS.writeFile s!"{o}/A{V}.lines" (String.intercalate "\n" (cur.toList.map (·.toLine)) ++ "\n")
