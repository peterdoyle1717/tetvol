import TetvolExec.Circ
import Trial.CircCh
open TetvolCore.Circ

/-- circex NETS SKIP LIMIT: `circExec` on nets SKIP … SKIP+LIMIT−1, compared with the trial `circLe` -/
def main (args : List String) : IO Unit := do
  let [path, sk, lm, mode] := args | throw (IO.userError "usage: circex NETS SKIP LIMIT MODE(e|t|b)")
  let skip := sk.toNat!; let lim := lm.toNat!
  let s ← IO.FS.readFile path
  let lines := ((s.splitOn "\n").filter (fun l => !l.trimAscii.isEmpty)).drop skip |>.take lim
  let mut pos := 0; let mut dis := 0; let mut tE := 0; let mut tT := 0
  for l in lines do
    let toks := ((l.splitOn " ").filter (· ≠ "")).map String.toNat! |>.toArray
    let V := toks[0]!
    let F := (List.range ((toks.size - 1) / 3)).map fun i => (toks[3*i+1]!, toks[3*i+2]!, toks[3*i+3]!)
    let t0 ← IO.monoNanosNow
    let e := if mode == "t" then false else circExec V F
    let t1 ← IO.monoNanosNow
    let c := if mode == "e" then e else (Trial.CNet.ofFaces V F.toArray).circLe 6
    let t2 ← IO.monoNanosNow
    tE := tE + (t1 - t0); tT := tT + (t2 - t1)
    if e then pos := pos + 1
    if e != c then dis := dis + 1
  IO.println s!"nets {lines.length} circExec {pos} disagree {dis} msExec {tE / 1000000} msTrial {tT / 1000000}"
