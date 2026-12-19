import Trial.CircCh
open Trial

/-- circch NETS [LIMIT]: nets with Chambers balLen ≤ 6, and the time -/
def main (args : List String) : IO Unit := do
  let (path, lim) ← match args with
    | [p] => pure (p, 1000000000)
    | [p, l] => pure (p, l.toNat!)
    | _ => throw (IO.userError "usage: circch NETS [LIMIT]")
  let s ← IO.FS.readFile path
  let mut n := 0
  let mut pos := 0
  let t0 ← IO.monoMsNow
  for l in s.splitOn "\n" do
    if l.trimAscii.isEmpty then continue
    if n ≥ lim then break
    let toks := ((l.splitOn " ").filter (· ≠ "")).map String.toNat! |>.toArray
    let V := toks[0]!
    let F := (List.range ((toks.size - 1) / 3)).toArray.map fun i => (toks[3*i+1]!, toks[3*i+2]!, toks[3*i+3]!)
    n := n + 1
    if (CNet.ofFaces V F).circLe 6 then pos := pos + 1 else if lim < 1000 then IO.println s!"no {n - 1}"
  let t1 ← IO.monoMsNow
  IO.println s!"nets {n} balLen<=6 {pos} ms {t1 - t0}"
