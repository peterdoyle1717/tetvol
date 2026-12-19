import TetvolExec.Cover
open TetvolCore.Cover

/-- covergen SEEDDIR VMAX: class counts of `gen` (TetvolCore.Cover) with the seeds SEEDDIR/md5-V.lines -/
def main (args : List String) : IO Unit := do
  let [sd, v] := args | throw (IO.userError "usage: covergen SEEDDIR VMAX")
  let vmax := v.toNat!
  let mut tbl : Array (List (List Face)) := Array.replicate (vmax + 1) []
  for n in [12:vmax + 1] do
    let p := s!"{sd}/md5-{n}.lines"
    if ← System.FilePath.pathExists p then
      let s ← IO.FS.readFile p
      let nets := ((s.splitOn "\n").filter (fun l => !l.trimAscii.isEmpty)).map fun l =>
        parseNet ((l.splitOn " ").drop 1 |> String.intercalate " ")
      tbl := tbl.set! n nets
  let seeds := fun n => tbl[n]?.getD []
  let mut cur : List (List Face) := []
  for n in [1:vmax + 1] do
    let t0 ← IO.monoMsNow
    cur := if n = 4 then [tet] else if n < 4 then [] else dedup n ((cur.flatMap (children (n - 1))) ++ seeds n)
    let bad := cur.countP fun F => !wfE n F
    let nokey := cur.countP fun F => (key n F).isNone
    let t1 ← IO.monoMsNow
    IO.println s!"V {n} classes {cur.length} notWF {bad} noKey {nokey} ms {t1 - t0}"
