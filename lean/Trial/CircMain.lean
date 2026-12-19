import Trial.Circ
open Trial

/-- circtrial NETS: the number of nets with circumference ≤ 6, and the time -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: circtrial NETS")
  let s ← IO.FS.readFile path
  let mut n := 0
  let mut pos := 0
  let mut lam : Array Nat := Array.replicate 8 0
  let t0 ← IO.monoMsNow
  for l in s.splitOn "\n" do
    if l.trimAscii.isEmpty then continue
    let some N := parseLine l | throw (IO.userError "bad net")
    n := n + 1
    match N.dualOf.lambdaGen 6 with
    | some L => pos := pos + 1; lam := lam.modify L (· + 1)
    | none => pure ()
  let t1 ← IO.monoMsNow
  IO.println s!"nets {n} circ<=6 {pos} by length {lam} ms {t1 - t0}"
