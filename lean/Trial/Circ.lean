import Trial.Grow
import Std.Data.HashSet

/-!
# Circumference ≤ 6 (spec L5 §5), executable part, for the measured trial

A port of balance_lines.cpp's `lambda_gen` search with bound 6: closed walks (repeated vertices and edges allowed,
the constant walk of length 1 included) starting at their least vertex, the C direction reduction, deduplication
by (visited set, edge chain); a walk is balanced if its distinct visited vertices have total deficit ≥ 6, or its
edge chain is nonzero and, with face levels propagated across edges (`q g = q f − z(edge as directed in f)`), every
level's unvisited vertices have total deficit ≤ 6.
-/

namespace Trial

structure Dual where
  V : Nat
  F : Nat
  E : Nat
  adj : Array (Array Nat)
  ei : Array (Array Nat)              -- edge index, E if none
  dual : Array (Array (Nat × Nat × Int)) -- per face: (other face, edge, incidence of min→max edge)
  vf : Array Nat                      -- a face at each vertex
  dfc : Array Int                     -- deficits 6 - deg

def RNet.dualOf (N : RNet) : Dual := Id.run do
  let V := N.V
  let faces := N.faces
  let F := faces.size
  let mut ei : Array (Array Nat) := Array.replicate V (Array.replicate V 0)
  let mut eface : Array (Array (Nat × Int)) := #[]   -- per edge: (face, incidence)
  let mut E := 0
  let mut vf := Array.replicate V 0
  -- number edges u<v in order of first appearance
  let mut has : Array (Array Bool) := Array.replicate V (Array.replicate V false)
  for fi in [0:F] do
    let (a, b, c) := faces[fi]!
    for (u, v) in [(a, b), (b, c), (c, a)] do
      vf := vf.set! u fi
      let lo := min u v; let hi := max u v
      if !has[lo]![hi]! then
        has := has.modify lo (·.set! hi true)
        ei := (ei.modify lo (·.set! hi E)).modify hi (·.set! lo E)
        eface := eface.push #[]
        E := E + 1
      let e := ei[lo]![hi]!
      eface := eface.modify e (·.push (fi, if u < v then 1 else -1))
  let mut dual : Array (Array (Nat × Nat × Int)) := Array.replicate F #[]
  for e in [0:E] do
    let l := eface[e]!
    let (f0, s0) := l[0]!; let (f1, s1) := l[1]!
    dual := (dual.modify f0 (·.push (f1, e, s0))).modify f1 (·.push (f0, e, s1))
  -- mark non-edges
  let mut ei' := ei
  for u in [0:V] do
    for v in [0:V] do
      if u == v || !has[min u v]![max u v]! then ei' := ei'.modify u (·.set! v E)
  return { V, F, E, adj := N.nb, ei := ei', dual, vf, dfc := (Array.range V).map fun v => 6 - (N.deg v : Int) }

structure St where
  z : Array Int
  vis : Array Nat
  row : Array Nat
  seen : Std.HashSet (Array Int)

def Dual.change (D : Dual) (st : St) (u v : Nat) (s : Int) : St :=
  if u == v then st else
  let e := D.ei[u]![v]!
  { st with z := st.z.modify e (· + s * (if u < v then 1 else -1)) }

/-- C's `balanced()`, with its dedup -/
def Dual.balanced (D : Dual) (st : St) : Bool × St := Id.run do
  let key : Array Int := (st.vis.map fun k => if k != 0 then (1 : Int) else 0) ++ st.z
  if st.seen.contains key then return (false, st)
  let st := { st with seen := st.seen.insert key }
  let mut on : Int := 0
  for v in [0:D.V] do
    if st.vis[v]! != 0 then on := on + D.dfc[v]!
  if on ≥ 6 then return (true, st)
  if st.z.all (· == 0) then return (false, st)
  let none' : Int := 1000000
  let mut q := (Array.replicate D.F none').set! 0 0
  let mut todo := #[0]
  let mut i := 0
  while i < todo.size do
    let f := todo[i]!
    i := i + 1
    for (g, e, s) in D.dual[f]! do
      let val := q[f]! - s * st.z[e]!
      if q[g]! == none' then
        q := q.set! g val
        todo := todo.push g
      else if q[g]! != val then return (false, st)  -- impossible for a closed walk
  let mut weight : Std.HashMap Int Int := {}
  for v in [0:D.V] do
    if st.vis[v]! == 0 then
      let k := q[D.vf[v]!]!
      let w := weight.getD k 0 + D.dfc[v]!
      if w > 6 then return (false, st)
      weight := weight.insert k w
  return (true, st)

partial def Dual.dfs (D : Dual) (L s : Nat) (st : St) : Bool × St :=
  if st.row.size == L then
    let u := st.row.back!
    if D.ei[u]![s]! == D.E && !(L == 1 && u == s) then (false, st)
    else if L ≥ 3 && st.row[1]! > st.row.back! then (false, st)
    else
      let st := D.change st u s 1
      let (ok, st) := D.balanced st
      (ok, D.change st u s (-1))
  else Id.run do
    let u := st.row.back!
    let mut st := st
    for v in D.adj[u]! do
      if v < s then continue
      st := D.change st u v 1
      st := { st with vis := st.vis.modify v (· + 1), row := st.row.push v }
      let (ok, st') := D.dfs L s st
      if ok then return (true, st')
      st := { st' with vis := st'.vis.modify v (· - 1), row := st'.row.pop }
      st := D.change st u v (-1)
    return (false, st)

/-- the least balanced walk length up to `maxL`, or none -/
def Dual.lambdaGen (D : Dual) (maxL : Nat) : Option Nat := Id.run do
  let mut st : St := { z := Array.replicate D.E 0, vis := Array.replicate D.V 0, row := #[], seen := {} }
  for L in [1:maxL + 1] do
    st := { st with seen := {} }
    for s in [0:D.V] do
      st := { st with row := #[s], vis := st.vis.modify s (· + 1) }
      let (ok, st') := D.dfs L s st
      if ok then return some L
      st := { st' with vis := st'.vis.modify s (· - 1) }
  return none

def RNet.circ6 (N : RNet) : Bool := (N.dualOf.lambdaGen 6).isSome

end Trial
