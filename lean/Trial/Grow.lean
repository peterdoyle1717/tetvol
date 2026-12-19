import Std.Data.HashMap

/-!
# The grower of the reduced class (spec L5 §3), executable part, for the measured trial

Rotation systems on `0..V-1` (`nb[a]` lists the neighbours of `a` in rotation order; face `(a,b,c)`: at `a`, `c`
follows `b`), inverse flattening with grow.c's guards, the reduced-class test, grow.c's canonical code, and
deduplication through a hash map. No proofs here: this module measures the computation the verified version runs.
-/

namespace Trial

structure RNet where
  V : Nat
  nb : Array (Array Nat)
deriving Inhabited

def posIn (row : Array Nat) (b : Nat) : Nat := (row.findIdx? (· == b)).getD 0

def RNet.deg (N : RNet) (a : Nat) : Nat := N.nb[a]!.size

/-- the rotation system of an oriented face list, or `none` if it is not a closed oriented surface's -/
def fromFaces (V : Nat) (F : Array (Nat × Nat × Nat)) : Option RNet := Id.run do
  let mut nxt : Array (Array Nat) := Array.replicate V (Array.replicate V V)
  for (a, b, c) in F do
    for (x, y, z) in [(a, b, c), (b, c, a), (c, a, b)] do
      if x ≥ V || y ≥ V || z ≥ V then return none
      if nxt[x]![y]! != V then return none
      nxt := nxt.modify x (·.set! y z)
  let mut nb : Array (Array Nat) := #[]
  for a in [0:V] do
    let row := nxt[a]!
    let cnt := row.foldl (fun k o => if o != V then k + 1 else k) 0
    let some start := (List.range V).find? (fun b => row[b]! != V) | return none
    let mut cyc := #[start]
    let mut b := row[start]!
    let mut steps := 0
    while b != start do
      if steps > V || b == V then return none
      cyc := cyc.push b
      b := row[b]!
      steps := steps + 1
    if cyc.size != cnt then return none
    nb := nb.push cyc
  return some ⟨V, nb⟩

/-- each face once, least vertex first -/
def RNet.faces (N : RNet) : Array (Nat × Nat × Nat) := Id.run do
  let mut out := #[]
  for a in [0:N.V] do
    let row := N.nb[a]!
    let d := row.size
    for i in [0:d] do
      let b := row[i]!; let c := row[(i + 1) % d]!
      if a < b && a < c then out := out.push (a, b, c)
  return out

def RNet.toLine (N : RNet) : String :=
  N.faces.foldl (fun s (a, b, c) => s ++ s!" {a} {b} {c}") (toString N.V)

def parseLine (s : String) : Option RNet :=
  match (s.splitOn " ").filter (· ≠ "") |>.map String.toNat! with
  | [] => none
  | v :: rest => Id.run do
    let arr := rest.toArray
    let mut F := #[]
    for i in [0:arr.size / 3] do
      F := F.push (arr[3 * i]!, arr[3 * i + 1]!, arr[3 * i + 2]!)
    return fromFaces v F

/-- minimum degree ≥ 4, maximum ≤ 6, no two adjacent vertices of degree 4 -/
def RNet.reduced (N : RNet) : Bool :=
  (List.range N.V).all fun a =>
    let d := N.deg a
    4 ≤ d && d ≤ 6 && (d != 4 || N.nb[a]!.all fun t => N.deg t != 4)

def insertAfter (row : Array Nat) (u x : Nat) : Array Nat := row.insertIdx! (posIn row u + 1) x
def replaceIn (row : Array Nat) (u x : Nat) : Array Nat := row.map fun t => if t == u then x else t

/-- inverse flattening of the edge `yz` (faces `(y,z,p)`, `(z,y,q)`): new vertex `x = V` with faces
`(x,z,p), (x,p,y), (x,y,q), (x,q,z)` (grow.c:297) -/
def RNet.unflat (N : RNet) (y z p q : Nat) : RNet :=
  let x := N.V
  ⟨N.V + 1, ((((N.nb.modify y (replaceIn · z x)).modify z (replaceIn · y x)).modify p (insertAfter · y x)).modify q
    (insertAfter · z x)).push #[z, p, y, q]⟩

/-- the guarded inverse flattenings in the reduced class -/
def RNet.children (N : RNet) : Array RNet := Id.run do
  let mut out := #[]
  for y in [0:N.V] do
    let row := N.nb[y]!
    let d := row.size
    for i in [0:d] do
      let z := row[i]!
      if z < y then continue
      let p := row[(i + 1) % d]!
      let rz := N.nb[z]!
      let q := rz[(posIn rz y + 1) % rz.size]!
      if N.deg p > 5 || N.deg q > 5 || N.deg y < 5 || N.deg z < 5 then continue
      let c := N.unflat y z p q
      if c.reduced then out := out.push c
  return out

/-- grow.c's code for root dart `(u,v)` and a direction -/
def RNet.codeFrom (N : RNet) (u v : Nat) (dir : Bool) : Array Nat := Id.run do
  let V := N.V
  let mut lab := (Array.replicate V V).set! u 0
  let mut first := (Array.replicate V 0).set! u v
  let mut queue := #[u]
  let mut nl := 1
  let mut code : Array Nat := Array.mkEmpty (7 * V)
  let mut qh := 0
  while qh < queue.size do
    let w := queue[qh]!
    qh := qh + 1
    let row := N.nb[w]!
    let d := row.size
    let i0 := posIn row first[w]!
    for k in [0:d] do
      let t := row[if dir then (i0 + k) % d else (i0 + d - k) % d]!
      if lab[t]! == V then
        lab := lab.set! t nl
        nl := nl + 1
        first := first.set! t w
        queue := queue.push t
      code := code.push (lab[t]! + 1)
    code := code.push 0
  return code

def ltArr (a b : Array Nat) : Bool := Id.run do
  for i in [0:min a.size b.size] do
    if a[i]! < b[i]! then return true
    if a[i]! > b[i]! then return false
  return a.size < b.size

/-- the canonical code: least over roots of least degree, all their darts, both directions -/
def RNet.canon (N : RNet) : Array Nat := Id.run do
  let md := (List.range N.V).foldl (fun m a => min m (N.deg a)) 100
  let mut best : Option (Array Nat) := none
  for u in [0:N.V] do
    if N.deg u != md then continue
    for v in N.nb[u]! do
      for dir in [true, false] do
        let c := N.codeFrom u v dir
        match best with
        | none => best := some c
        | some b => if ltArr c b then best := some c
  return best.getD #[]

/-- one entry per code, first come first kept -/
def dedup (L : Array RNet) : Array RNet := Id.run do
  let mut seen : Std.HashMap (Array Nat) Unit := {}
  let mut out := #[]
  for N in L do
    let c := N.canon
    if !seen.contains c then
      seen := seen.insert c ()
      out := out.push N
  return out

end Trial
