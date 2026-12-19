import TetvolCore.Eval

/-!
# Reference leaves and the relabelling search (spec notes/lean-spec-L3-M5-leaves.md, change 3)

A reference is a leaf net on `0, …, k − 1` with an integer potential on its sorted triples. At a leaf `F` of the
evaluator, `cands refs F` looks for a relabelling `σ` of `F`, or of `F` with every face reversed, onto a reference:
it numbers the vertices breadth first in rotation order from a directed edge, as it numbers the reference from the
first edge of its first face, and accepts when every face lands on a face of the reference. It returns the
reference's potential pulled back along `σ` (`pullback`, TetvolCore/Eval.lean). Core Lean only (precompiled).
Nothing here is proved or needs to be: the
evaluator `tvC` checks `leafOK` on what it is given, so a wrong `σ` can only make a leaf fail.
-/

namespace Tetvol

/-- a reference leaf: its vertex count, faces on `0, …, k − 1`, scale and potential on sorted triples -/
structure LeafRef where
  k : Nat
  faces : List (Nat × Nat × Nat)
  M : Nat
  r : List ((Nat × Nat × Nat) × Int)

/-- a face rotated to put its least label first -/
def rot3 (a b c : Nat) : Nat × Nat × Nat :=
  if a ≤ b ∧ a ≤ c then (a, b, c) else if b ≤ a ∧ b ≤ c then (b, c, a) else (c, a, b)

/-- the rotation system: `(a, b) ↦ c` for each face `(a, b, c)` and its rotations -/
def nxtMap (F : List (Nat × Nat × Nat)) : Std.HashMap (Nat × Nat) Nat :=
  F.foldl (fun m f => ((m.insert (f.1, f.2.1) f.2.2).insert (f.2.1, f.2.2) f.1).insert (f.2.2, f.1) f.2.1) {}

/-- breadth-first numbering from the directed edge `(u0, v0)`, the neighbours of each vertex in rotation order from
the edge it was reached by -/
def bfsNum (nx : Std.HashMap (Nat × Nat) Nat) (fuel u0 v0 : Nat) : Std.HashMap Nat Nat := Id.run do
  let mut num : Std.HashMap Nat Nat := (({} : Std.HashMap Nat Nat).insert u0 0)
  let mut q : Array (Nat × Nat) := #[(u0, v0)]
  let mut i := 0
  for _ in [0:fuel] do
    if h : i < q.size then
      let (x, y) := q[i]
      i := i + 1
      let mut w := y
      for _ in [0:fuel] do
        if !num.contains w then
          num := num.insert w num.size
          q := q.push (w, x)
        match nx.get? (x, w) with
        | some w' => w := w'
        | none => break
        if w == y then break
    else break
  return num

def degMap (F : List (Nat × Nat × Nat)) : Std.HashMap Nat Nat :=
  F.foldl (fun m f => [f.1, f.2.1, f.2.2].foldl (fun m v => m.insert v (m.getD v 0 + 1)) m) {}

/-- a reference prepared for the search -/
structure RefData where
  k : Nat
  nf : Nat
  d0 : Nat
  d1 : Nat
  set : Std.HashSet (Nat × Nat × Nat)
  rinv : Array Nat
  M : Nat
  fn : Nat → Nat → Nat → Int

def LeafRef.prep (R : LeafRef) : RefData :=
  let (u0, v0) := match R.faces with
    | f :: _ => (f.1, f.2.1)
    | [] => (0, 0)
  let num := bfsNum (nxtMap R.faces) (4 * R.faces.length + 8) u0 v0
  let dg := degMap R.faces
  let set : Std.HashSet (Nat × Nat × Nat) := R.faces.foldl (fun s f =>
    match num.get? f.1, num.get? f.2.1, num.get? f.2.2 with
    | some x, some y, some z => s.insert (rot3 x y z)
    | _, _, _ => s) {}
  let rinv := num.fold (fun (a : Array Nat) v i => a.set! i v) (Array.replicate R.k 0)
  ⟨R.k, R.faces.length, dg.getD u0 0, dg.getD v0 0, set, rinv, R.M, potOfList R.r⟩

/-- the relabelling of an oriented face list onto a reference, if the search finds one -/
def findSigma (D : RefData) (G : List (Nat × Nat × Nat)) (dg : Std.HashMap Nat Nat) : Option (Std.HashMap Nat Nat) := Id.run do
  let nx := nxtMap G
  for f in G do
    for e in [(f.1, f.2.1), (f.2.1, f.2.2), (f.2.2, f.1)] do
      if dg.getD e.1 0 == D.d0 && dg.getD e.2 0 == D.d1 then
        let num := bfsNum nx (4 * G.length + 8) e.1 e.2
        if num.size == D.k && G.all (fun g => match num.get? g.1, num.get? g.2.1, num.get? g.2.2 with
            | some x, some y, some z => D.set.contains (rot3 x y z)
            | _, _, _ => false) then
          return some num
  return none

/-- the candidate certificates at a leaf: the first relabelling found onto a reference, as a pulled-back potential -/
def cands (refs : List RefData) {n : Nat} (F : List (Tri n)) : List LeafCert := Id.run do
  let G := F.map fun f => (f.1.val, f.2.1.val, f.2.2.val)
  let dg := degMap G
  for D in refs do
    if D.nf == G.length && D.k == dg.size then
      for H in [G, G.map fun f => (f.1, f.2.2, f.2.1)] do
        match findSigma D H dg with
        | some num =>
          let σ : Array (Option Nat) := (Array.range n).map fun v => (num.get? v).map fun i => D.rinv.getD i 0
          return [⟨D.M, pullback σ D.fn⟩]
        | none => pure ()
  return []

end Tetvol
