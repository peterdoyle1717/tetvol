import TetvolMarks
import TetvolSeeds
open TetvolCore TetvolCore.Cover TetvolCore.Marks Tetvol

/-- marktest LO HI: for each type at T = c + d, the marks of the generated nets at LO..HI vertices -/
def runType {a b : Nat} (caps : List (Cap a b)) (bound lo hi : Nat) (G : Nat → List (List Face)) : IO Unit := do
  let T := a + b + Nat.gcd a b
  let A := actives a b T
  let S := steps a b T
  IO.println s!"type ({a},{b}) T {T} active classes {A.length} steps {S.length} caps {caps.length}"
  let mut seen : List Nat := []
  let mut tot := 0
  let mut bad := 0
  for n in List.range (min hi bound + 1) do
    if n < lo then continue
    let ts := (G n).map fun F => Task.spawn fun _ => (F, marks1 caps T n A S F ++ marks1 caps T n A S (rev F))
    for t in ts do
      let (F, ms) := t.get
      for r in ms do
        tot := tot + 1
        match r with
        | some (i, _) => if !seen.contains i then seen := i :: seen
        | none =>
          bad := bad + 1
          if bad ≤ 3 then IO.println s!"  NO MATCH n {n} {F}"
  IO.println s!"  marks {tot} unmatched {bad} caps met {seen.length}"

/-- for each listed cap glued to itself at `T = c + d`: develop from the bottom end (at each end point of degree other than 6)
and list the caps that match; a cap passes if it is matched and no other listed cap is -/
def selfType {a b : Nat} (caps : List (Cap a b)) : IO Unit := do
  let T := a + b + Nat.gcd a b
  let A := actives a b T
  let S := steps a b T
  let w := wposN a b T 0
  let mut ok := 0
  let mut marksN := 0
  for i in List.range caps.length do
    let some X := caps[i]? | continue
    let some (n, F) := glueTSN X X T 0 | do IO.println s!"  ({a},{b}) cap {i}: no gluing"; continue
    let N := mkTab n F
    let t := tri base
    let mut good := true
    let mut any := false
    for m in List.range (Nat.gcd a b) do
      let q := fun z => atv X X w T (shift a b m z)
      match q t.1, q t.2.1, q t.2.2 with
      | some u, some v, some x =>
        match develop a b T N S u v x with
        | some L =>
          marksN := marksN + 1
          let js := (List.range caps.length).filter fun j => match caps[j]? with
            | some Y => (List.range (Nat.gcd a b)).any fun m' => capMatch T N A L Y m'
            | none => false
          if js = [i] then any := true else
            good := false
            IO.println s!"  ({a},{b}) cap {i} shift {m}: matches {js}"
        | none => if N.dg x ≠ 6 then
            good := false
            IO.println s!"  ({a},{b}) cap {i} shift {m}: did not develop"
      | _, _, _ => IO.println s!"  ({a},{b}) cap {i} shift {m}: base triangle not in the tube"
    if good && any then ok := ok + 1
  IO.println s!"self ({a},{b}) caps {caps.length} pass {ok} marks {marksN}"

/-- the first (4,2) cap with `L (4,1)` replaced by `L (0,1)` in the rows of the slit (audit l8-g1a): must be refused -/
def slitTest : IO Unit := do
  let some X := caps42[0]? | return
  let sw (s : CV) : CV := if s = .L 4 1 then .L 0 1 else s
  let n := X.faces.length
  let T := 8
  let some (V, F) := glueTSN X X T 0 | IO.println "slit: no gluing"; return
  let N := mkTab V F
  let t := tri base
  let q := fun z => atv X X (wposN 4 2 T 0) T z
  match q t.1, q t.2.1, q t.2.2 with
  | some u, some v, some x => match develop 4 2 T N (steps 4 2 T) u v x with
    | some L =>
      IO.println s!"slit: cap itself {capMatch T N (actives 4 2 T) L X 0}"
      for k in List.range n do
        let Y : Cap 4 2 := { X with faces := X.faces.mapIdx fun j r => if j = k then (sw r.1, sw r.2.1, sw r.2.2) else r }
        if Y.faces ≠ X.faces then IO.println s!"slit: row {k} changed, match {capMatch T N (actives 4 2 T) L Y 0}"
      for k in List.range n do
        let Y : Cap 4 2 := { X with faces := X.faces.eraseIdx k }
        if capMatch T N (actives 4 2 T) L Y 0 then IO.println s!"slit: ACCEPTED without row {k}"
    | none => IO.println "slit: did not develop"
  | _, _, _ => IO.println "slit: base triangle"

def main (args : List String) : IO Unit := do
  if args = ["self"] then
    selfType caps21; selfType caps30; selfType caps22; selfType caps31; selfType caps40; selfType caps32
    selfType caps41; selfType caps50; selfType caps33; selfType caps42; selfType caps51; selfType caps60
    slitTest
    return
  let [l, h] := args | throw (IO.userError "usage: marktest LO HI")
  let lo := l.toNat!; let hi := h.toNat!
  let L := (List.range (hi + 1)).toArray.map fun n => if lo ≤ n then gen seeds n else []
  let G := fun n => L.getD n []
  runType caps21 9 lo hi G; runType caps30 13 lo hi G; runType caps22 16 lo hi G; runType caps31 16 lo hi G
  runType caps40 22 lo hi G; runType caps32 25 lo hi G; runType caps41 25 lo hi G; runType caps50 33 lo hi G
  runType caps33 25 lo hi G; runType caps42 23 lo hi G; runType caps51 25 lo hi G; runType caps60 30 lo hi G
