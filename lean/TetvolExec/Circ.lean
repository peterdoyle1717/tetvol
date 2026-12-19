import TetvolExec.Cover

/-!
# Circumference ≤ 6 on a face list (spec notes/lean-spec-L7-coverage.md §5): executable part

Core Lean only, precompiled; the completeness proof (`circExec = false → 6 < balLen`) is in `Tetvol/Cover/`.
Chambers' balance test with bound 6: closed walks `s :: t` of 2 to 6 steps along darts of `F`, every vertex `≥ s`;
the chain `zN w` of the walk (Chambers' `wcL`); the winding by propagation along checked records of a spanning tree of
the dual graph from face 0; the level test at every vertex off the walk, over every face listed at it. Every table is
either computed by a plain function or checked; a failed check makes the answer `true` (conservative).
-/

namespace TetvolCore.Circ
open TetvolCore.Cover

def darts (t : Face) : List (Nat × Nat) := [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]

/-- Chambers' `edgeVec u v (a, b)` -/
def ev (u v a b : Nat) : Int := (if a = u ∧ b = v then 1 else 0) - (if a = v ∧ b = u then 1 else 0)

/-- the cyclic pairs of a list -/
def cpairsN (w : List Nat) : List (Nat × Nat) := w.zip (w.drop 1 ++ w.take 1)

/-- the chain of the cyclic row `w` on the pair `(a, b)` (Chambers' `wcL`) -/
def zN (w : List Nat) (a b : Nat) : Int := ((cpairsN w).map fun p => ev p.1 p.2 a b).sum

/-- out-neighbours: `b` for every dart `(a, b)` of `F` -/
def outL (F : List Face) (a : Nat) : List Nat := (F.flatMap darts).filterMap fun d => if d.1 = a then some d.2 else none

/-- the number of faces at `v` -/
def degF (F : List Face) (v : Nat) : Nat := F.countP fun t => t.1 = v ∨ t.2.1 = v ∨ t.2.2 = v

/-- the tables of a net: faces, out-neighbours, faces listed at each vertex, deficits, tree records -/
structure Tabs where
  V : Nat
  FA : Array Face
  out : Array (List Nat)
  vfs : Array (List Nat)
  dfc : Array Int
  recs : List (Nat × Nat × Nat × Nat)

/-! ## Unverified constructions (checked below) -/

/-- faces at each vertex -/
def mkVfs (V : Nat) (FA : Array Face) : Array (List Nat) := Id.run do
  let mut vfs : Array (List Nat) := Array.replicate V []
  for i in [0:FA.size] do
    let (a, b, c) := FA[i]!
    vfs := ((vfs.modify a (i :: ·)).modify b (i :: ·)).modify c (i :: ·)
  return vfs

/-- tree records `(child, parent, x, y)` by breadth-first search from face 0: `(x, y)` a dart of the parent, `(y, x)` of
the child -/
def mkRecs (V : Nat) (FA : Array Face) : List (Nat × Nat × Nat × Nat) := Id.run do
  let nF := FA.size
  let mut fod : Array Nat := Array.replicate (V * V) nF
  for i in [0:nF] do
    for (x, y) in darts FA[i]! do
      if x < V && y < V then fod := fod.set! (x * V + y) i
  let mut seen : Array Bool := (Array.replicate nF false).set! 0 true
  let mut queue : Array Nat := #[0]
  let mut qh := 0
  let mut recs : Array (Nat × Nat × Nat × Nat) := #[]
  let mut fuel := nF + 1
  while qh < queue.size && fuel > 0 do
    fuel := fuel - 1
    let p := queue[qh]!
    qh := qh + 1
    for (x, y) in darts FA[p]! do
      if x < V && y < V then
        let c := fod[y * V + x]!
        if c < nF && !seen[c]! then
          seen := seen.set! c true
          queue := queue.push c
          recs := recs.push (c, p, x, y)
  return recs.toList

def mkTabs (V : Nat) (F : List Face) : Tabs :=
  let FA := F.toArray
  { V, FA
    out := ((List.range V).map (outL F)).toArray
    vfs := mkVfs V FA
    dfc := ((List.range V).map fun v => (6 : Int) - (degF F v : Int)).toArray
    recs := mkRecs V FA }

/-! ## Checks -/

/-- one record: parent seen, `(x, y)` a dart of the parent and `(y, x)` of the child; then the child is seen -/
def recStep (FA : Array Face) (seen : Option (Array Bool)) (r : Nat × Nat × Nat × Nat) : Option (Array Bool) :=
  match seen with
  | none => none
  | some s =>
    let (c, p, x, y) := r
    if h : c < FA.size ∧ p < FA.size ∧ c < s.size then
      if s[p]?.getD false && (darts FA[p]!).contains (x, y) && (darts FA[c]!).contains (y, x) then
        some (s.set c true (by omega))
      else none
    else none

/-- the records reach every face from face 0 -/
def recsOK (T : Tabs) : Bool :=
  0 < T.FA.size &&
  match T.recs.foldl (recStep T.FA) (some ((Array.replicate T.FA.size false).set! 0 true)) with
  | some s => (List.range T.FA.size).all fun i => s[i]?.getD false
  | none => false

/-- every face is listed at each of its vertices -/
def vfsOK (T : Tabs) : Bool :=
  (List.range T.FA.size).all fun i =>
    let (a, b, c) := T.FA[i]!
    [a, b, c].all fun x => (T.vfs[x]?.getD []).contains i

/-! ## The test of one walk -/

/-- the winding along the records, face 0 at level 0 -/
def qOf (T : Tabs) (w : List Nat) : Array Int :=
  T.recs.foldl (fun Q r => Q.setIfInBounds r.1 (Q[r.2.1]?.getD 0 - zN w r.2.2.1 r.2.2.2))
    (Array.replicate T.FA.size 0)

/-- the vertices off `w` whose listed faces all have one level, with that level and their deficit -/
def pts (T : Tabs) (w : List Nat) (Q : Array Int) : List (Int × Int) :=
  (List.range T.V).filterMap fun v =>
    if w.contains v then none else
      match T.vfs[v]?.getD [] with
      | [] => none
      | f0 :: fs =>
        let q := Q[f0]?.getD 0
        if fs.all (fun f => Q[f]?.getD 0 == q) then some (q, T.dfc[v]?.getD 0) else none

/-- every level has total deficit at most 6 -/
def levOK (P : List (Int × Int)) : Bool :=
  P.all fun qd => decide (((P.filter (·.1 == qd.1)).map (·.2)).sum ≤ 6)

def testW (T : Tabs) (w : List Nat) : Bool := levOK (pts T w (qOf T w))

/-! ## The search -/

/-- closed walks `s :: t`, the walk so far reversed in `rev` (of length `len`) ending at `last`; up to `fuel` more
steps; each step to a vertex `≥ s` -/
def go (T : Tabs) (s : Nat) : Nat → List Nat → Nat → Nat → Bool
  | fuel, rev, len, last =>
    (2 ≤ len && (T.out[last]?.getD []).contains s && testW T rev.reverse) ||
    match fuel with
    | 0 => false
    | f + 1 => (T.out[last]?.getD []).any fun t => s ≤ t && go T s f (t :: rev) (len + 1) t

/-- **Some closed walk of 2 to 6 steps is balanced** (`true` also when a check fails) -/
def circExec (V : Nat) (F : List Face) : Bool :=
  let T := mkTabs V F
  !(recsOK T && vfsOK T) || (List.range V).any fun s => go T s 5 [s] 1 s

end TetvolCore.Circ
