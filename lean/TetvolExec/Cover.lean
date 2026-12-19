import Std.Data.HashMap

/-!
# The 6-nets with at most 41 vertices (spec notes/lean-spec-L7-coverage.md §3): executable part

Core Lean only, precompiled; the proofs are in `Tetvol/Cover/`. An entry is a face list `F` on the labels `0 … V-1`
(oriented triples), its number of vertices `V` kept alongside.

* `ins3 V F t`: a vertex `V` of degree 3 inside the face `t = (a,b,c)`: `t` removed, `(a,b,V), (b,c,V), (c,a,V)` added.
* `unflat V F y z`: the faces `(y,z,p)` and `(z,y,q)` (found by their darts) removed, the new vertex `V` with faces
  `(V,z,p), (V,p,y), (V,y,q), (V,q,z)` added (grow.c:297).
* `children V F`: every `ins3` at a face whose three vertices have degree ≤ 5 and every `unflat` at an edge `y < z`
  whose opposite vertices `p, q` have degree ≤ 5 (degrees counted in `F`).
* `key V F`: the face list relabelled by a canonical labelling (grow.c's least BFS code over roots of least degree,
  both directions; mirror images identified) with every triple sorted and the list sorted. The labelling is found by
  an unverified search and **checked** to be a permutation of `0 … V-1`; `none` otherwise. Only that check matters
  for soundness: the key is then the image of `F` under a bijection.
* `A n`: from the tetrahedron, `A (n+1)` = the children of `A n` and the seeds with `n+1` vertices, one entry per key.
-/

namespace TetvolCore.Cover

abbrev Face := Nat × Nat × Nat

/-! ## Faces -/

def hasV (t : Face) (v : Nat) : Bool := t.1 == v || t.2.1 == v || t.2.2 == v

/-- the number of faces at `v` -/
def degL (F : List Face) (v : Nat) : Nat := F.countP (hasV · v)

/-- `t` has the dart `a → b` (in some cyclic rotation) -/
def hasDart (t : Face) (a b : Nat) : Bool :=
  (t.1 == a && t.2.1 == b) || (t.2.1 == a && t.2.2 == b) || (t.2.2 == a && t.1 == b)

/-- the vertex of `t` other than `a` and `b` -/
def third (t : Face) (a b : Nat) : Nat :=
  if t.1 != a && t.1 != b then t.1 else if t.2.1 != a && t.2.1 != b then t.2.1 else t.2.2

/-- the darts `u → v` with `u < v` of the faces: each edge once when every edge has opposite darts -/
def edges (F : List Face) : List (Nat × Nat) :=
  F.flatMap fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)].filter fun d => d.1 < d.2

/-! ## The two moves -/

def ins3 (V : Nat) (F : List Face) (t : Face) : List Face :=
  F.erase t ++ [(t.1, t.2.1, V), (t.2.1, t.2.2, V), (t.2.2, t.1, V)]

def unflat (V : Nat) (F : List Face) (y z : Nat) : Option (List Face) :=
  match F.find? (hasDart · y z), F.find? (hasDart · z y) with
  | some f1, some f2 =>
    let p := third f1 y z
    let q := third f2 y z
    some ((F.erase f1).erase f2 ++ [(V, z, p), (V, p, y), (V, y, q), (V, q, z)])
  | _, _ => none

/-- the guarded children, with the degrees of `F` computed once -/
def children (V : Nat) (F : List Face) : List (List Face) :=
  let deg : Array Nat := ((List.range V).map (degL F)).toArray
  let ok (v : Nat) : Bool := deg[v]?.getD 7 ≤ 5
  (F.filterMap fun t => if ok t.1 && ok t.2.1 && ok t.2.2 then some (ins3 V F t) else none) ++
  (edges F).filterMap fun (y, z) =>
    match F.find? (hasDart · y z), F.find? (hasDart · z y) with
    | some f1, some f2 => if ok (third f1 y z) && ok (third f2 y z) then unflat V F y z else none
    | _, _ => none

/-! ## Well-formed entries -/

def sort3 (t : Face) : Face :=
  let (a, b, c) := t
  let (a, b) := if a ≤ b then (a, b) else (b, a)
  let (b, c) := if b ≤ c then (b, c) else (c, b)
  let (a, b) := if a ≤ b then (a, b) else (b, a)
  (a, b, c)

/-- every label below `V` and used; three distinct labels per triple; distinct vertex sets; every dart of a face has
its opposite in exactly one face, and no dart occurs twice -/
def wfE (V : Nat) (F : List Face) : Bool :=
  F.all (fun t => t.1 < V && t.2.1 < V && t.2.2 < V && t.1 != t.2.1 && t.1 != t.2.2 && t.2.1 != t.2.2) &&
  (List.range V).all (fun v => F.any (hasV · v)) &&
  (F.map sort3).Nodup &&
  F.all (fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)].all fun (a, b) =>
    F.countP (hasDart · a b) == 1 && F.countP (hasDart · b a) == 1)

/-! ## The canonical labelling (unverified search) and the checked key -/

/-- the rotation system: `nb[a]` lists the neighbours of `a` in rotation order (face `(a,b,c)`: `c` follows `b`) -/
def rotation (V : Nat) (F : List Face) : Array (Array Nat) := Id.run do
  let mut nxt : Array (Array Nat) := Array.replicate V (Array.replicate V V)
  for (a, b, c) in F do
    for (x, y, z) in [(a, b, c), (b, c, a), (c, a, b)] do
      if x < V && y < V then nxt := nxt.modify x (·.set! y z)
  let mut nb : Array (Array Nat) := #[]
  for a in [0:V] do
    let row := nxt[a]!
    match (List.range V).find? (fun b => row[b]! != V) with
    | none => nb := nb.push #[]
    | some start =>
      let mut cyc := #[start]
      let mut b := row[start]!
      let mut steps := 0
      while b != start && b < V && steps ≤ V do
        cyc := cyc.push b
        b := row[b]!
        steps := steps + 1
      nb := nb.push cyc
  return nb

def posIn (row : Array Nat) (b : Nat) : Nat := (row.findIdx? (· == b)).getD 0

/-- grow.c's code from the root dart `(u,v)` in a direction, with the labelling it induces -/
def codeFrom (V : Nat) (nb : Array (Array Nat)) (u v : Nat) (dir : Bool) : Array Nat × Array Nat := Id.run do
  let mut lab := (Array.replicate V V).set! u 0
  let mut first := (Array.replicate V 0).set! u v
  let mut queue := #[u]
  let mut nl := 1
  let mut code : Array Nat := Array.mkEmpty (7 * V)
  let mut qh := 0
  while qh < queue.size do
    let w := queue[qh]!
    qh := qh + 1
    let row := nb[w]!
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
  return (code, lab)

def ltArr (a b : Array Nat) : Bool := Id.run do
  for i in [0:min a.size b.size] do
    if a[i]! < b[i]! then return true
    if a[i]! > b[i]! then return false
  return a.size < b.size

/-- the labelling of the least code over roots of least degree, all their darts, both directions -/
def canonLab (V : Nat) (F : List Face) : Array Nat := Id.run do
  let nb := rotation V F
  let md := (List.range V).foldl (fun m a => min m (nb[a]!).size) 1000
  let mut best : Option (Array Nat × Array Nat) := none
  for u in [0:V] do
    if (nb[u]!).size != md then continue
    for v in nb[u]! do
      for dir in [true, false] do
        let (c, l) := codeFrom V nb u v dir
        match best with
        | none => best := some (c, l)
        | some (b, _) => if ltArr c b then best := some (c, l)
  return (best.map (·.2)).getD #[]

/-- `lab` is a permutation of `0 … V-1` -/
def isPermE (V : Nat) (lab : Array Nat) : Bool :=
  lab.size == V && (List.range V).all (fun i => lab[i]! < V) &&
    ((List.range V).map fun i => lab[i]!).Nodup

def relabel (lab : Array Nat) (t : Face) : Face := sort3 (lab[t.1]!, lab[t.2.1]!, lab[t.2.2]!)

def faceLt (s t : Face) : Bool := s.1 < t.1 || (s.1 == t.1 && (s.2.1 < t.2.1 || (s.2.1 == t.2.1 && s.2.2 < t.2.2)))

/-- the checked key -/
def key (V : Nat) (F : List Face) : Option (List Face) :=
  let lab := canonLab V F
  if isPermE V lab && F.all (fun t => t.1 < V && t.2.1 < V && t.2.2 < V) then
    some ((F.map (relabel lab)).mergeSort faceLt)
  else none

/-! ## The generated lists -/

/-- one entry per successful key, the first; every entry without a key kept -/
def dedup (V : Nat) (L : List (List Face)) : List (List Face) :=
  (L.foldl (fun (acc : Std.HashMap (List Face) Unit × List (List Face)) F =>
    match key V F with
    | none => (acc.1, F :: acc.2)
    | some k => if acc.1.contains k then acc else (acc.1.insert k (), F :: acc.2)) ({}, [])).2.reverse

def tet : List Face := [(0, 1, 2), (0, 2, 3), (0, 3, 1), (1, 3, 2)]

/-- all 6-nets with `n` vertices (`n ≥ 4`), up to isomorphism, given the seeds of minimum degree 5 -/
def gen (seeds : Nat → List (List Face)) : Nat → List (List Face)
  | 0 => []
  | n + 1 => if n + 1 = 4 then [tet] else
      dedup (n + 1) ((gen seeds n).flatMap (children n) ++ seeds (n + 1))

/-! ## Parsing seed data: nets separated by `;`, each a space-separated list of labels, three per face -/

def parseNet (s : String) : List Face :=
  let ns := ((s.splitOn " ").filter (· ≠ "")).map String.toNat!
  let rec go : List Nat → List Face
    | a :: b :: c :: r => (a, b, c) :: go r
    | _ => []
  go ns

def parseNets (s : String) : List (List Face) :=
  ((s.splitOn ";").filter (fun t => !t.trimAscii.isEmpty)).map parseNet

end TetvolCore.Cover
