import Trial.Grow

/-!
# Trial: Chambers' `balLen ≤ 6` on a face list, compiled (spec L7 §5 draft), for measurement only

Closed walks of 2 to 6 steps along directed edges with every vertex ≥ the first (rotation reduction); the chain
`z(a,b)` (number of steps a→b minus b→a); the winding `Q` by propagation over the dual graph from face 0,
`Q (faceOf b a) = Q (faceOf a b) − z(a,b)`, then verified on every dart (a failure counts as balanced); balanced iff
for every level ℓ the unvisited vertices all of whose faces have level ℓ have total deficit ≤ 6.
-/

namespace Trial

structure CNet where
  V : Nat
  F : Array (Nat × Nat × Nat)
  fod : Array Nat            -- face of dart a→b at a*V+b, F.size if none
  out : Array (Array Nat)    -- neighbours
  vfs : Array (Array Nat)    -- faces at each vertex
  dfc : Array Int

def CNet.ofFaces (V : Nat) (F : Array (Nat × Nat × Nat)) : CNet := Id.run do
  let mut fod := Array.replicate (V * V) F.size
  let mut out : Array (Array Nat) := Array.replicate V #[]
  let mut vfs : Array (Array Nat) := Array.replicate V #[]
  for i in [0:F.size] do
    let (a, b, c) := F[i]!
    for (x, y) in [(a, b), (b, c), (c, a)] do
      fod := fod.set! (x * V + y) i
      out := out.modify x (·.push y)
    for x in [a, b, c] do
      vfs := vfs.modify x (·.push i)
  let dfc := (List.range V).toArray.map fun v => (6 : Int) - (out[v]!.size : Int)
  return ⟨V, F, fod, out, vfs, dfc⟩

/-- the balance test of one closed walk `w` (its consecutive pairs, cyclically) -/
def CNet.balanced (N : CNet) (w : Array Nat) : Bool := Id.run do
  let V := N.V
  let k := w.size
  -- chain on darts, as a small list
  let mut z : Array (Nat × Nat × Int) := #[]
  for i in [0:k] do
    let a := w[i]!; let b := w[(i + 1) % k]!
    if a == b then continue
    let (lo, hi, s) := if a < b then (a, b, (1 : Int)) else (b, a, -1)
    match z.findIdx? (fun t => t.1 == lo && t.2.1 == hi) with
    | some j => z := z.modify j fun t => (t.1, t.2.1, t.2.2 + s)
    | none => z := z.push (lo, hi, s)
  let zOf : Nat → Nat → Int := fun a b =>
    if a < b then ((z.find? fun t => t.1 == a && t.2.1 == b).map (·.2.2)).getD 0
    else -(((z.find? fun t => t.1 == b && t.2.1 == a).map (·.2.2)).getD 0)
  -- propagate Q from face 0
  let nF := N.F.size
  let mut Q : Array Int := Array.replicate nF 0
  let mut seen : Array Bool := (Array.replicate nF false).set! 0 true
  let mut stack := #[0]
  while h : stack.size > 0 do
    let f := stack.back!
    stack := stack.pop
    let (a, b, c) := N.F[f]!
    for (x, y) in [(a, b), (b, c), (c, a)] do
      let g := N.fod[y * V + x]!
      if g < nF && !seen[g]! then
        Q := Q.set! g (Q[f]! - zOf x y)
        seen := seen.set! g true
        stack := stack.push g
  -- verify on every dart
  for f in [0:nF] do
    let (a, b, c) := N.F[f]!
    for (x, y) in [(a, b), (b, c), (c, a)] do
      let g := N.fod[y * V + x]!
      if g ≥ nF || !seen[f]! || Q[f]! - Q[g]! != zOf x y then return true
  -- level sums of unvisited vertices
  let mut lv : Array (Int × Int) := #[]
  for v in [0:V] do
    if w.contains v then continue
    let fs := N.vfs[v]!
    if fs.size == 0 then continue
    let q := Q[fs[0]!]!
    if fs.all (fun f => Q[f]! == q) then
      match lv.findIdx? (·.1 == q) with
      | some j => lv := lv.modify j fun t => (t.1, t.2 + N.dfc[v]!)
      | none => lv := lv.push (q, N.dfc[v]!)
  return lv.all (·.2 ≤ 6)

/-- some closed walk of 2 to `K` steps, all vertices ≥ its first, is balanced -/
partial def CNet.circLe (N : CNet) (K : Nat) : Bool := Id.run do
  for s in [0:N.V] do
    let rec go (w : Array Nat) : Bool :=
      let last := w.back!
      (N.out[last]!).any fun t =>
        if t < s then false
        else if t == s && w.size ≥ 2 && N.balanced w then true
        else if w.size < K then go (w.push t) else false
    if go #[s] then return true
  return false

end Trial
