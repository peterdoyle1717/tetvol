import TetvolExec.NetCheck
open TetvolCore.NC

/-- nccheck NETS LIMIT: `netCheckE` (compiled) on the first LIMIT nets -/
def main (args : List String) : IO Unit := do
  let [path, lm] := args | throw (IO.userError "usage: nccheck NETS LIMIT")
  let s ← IO.FS.readFile path
  let lines := ((s.splitOn "\n").filter (fun l => !l.trimAscii.isEmpty)).take lm.toNat!
  let mut ok := 0
  for l in lines do
    let toks := ((l.splitOn " ").filter (· ≠ "")).map String.toNat! |>.toArray
    let V := toks[0]!
    let F := (List.range ((toks.size - 1) / 3)).map fun i => (toks[3*i+1]!, toks[3*i+2]!, toks[3*i+3]!)
    if netCheckE V F then ok := ok + 1
  IO.println s!"nets {lines.length} netCheckE {ok}"
