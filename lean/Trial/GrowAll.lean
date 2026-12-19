import Trial.Grow

/-!
# Trial: the grower of all 6-nets (spec L7 draft), executable part, for measurement only

All 6-nets with V vertices, V ≥ 5, are: the minimum-degree-5 nets, the nets with a vertex of degree 3 (a degree-3
vertex added inside a face of a 6-net with V − 1 vertices whose three vertices have degree ≤ 5), and the nets with
minimum degree 4 (an inverse flattening of a 6-net with V − 1 vertices along an edge yz with faces (y,z,p), (z,y,q),
deg p, deg q ≤ 5). No proofs here.
-/

namespace Trial

/-- a vertex `x = V` of degree 3 inside the face `(a,b,c)` (at `a`, `c` follows `b`): faces `(a,b,x), (b,c,x), (c,a,x)` -/
def RNet.ins3 (N : RNet) (a b c : Nat) : RNet :=
  let x := N.V
  ⟨N.V + 1, (((N.nb.modify a (insertAfter · b x)).modify b (insertAfter · c x)).modify c (insertAfter · a x)).push
    #[a, b, c]⟩

/-- all guarded children: degree-3 insertions and inverse flattenings with maximum degree ≤ 6 -/
def RNet.childrenAll (N : RNet) : Array RNet := Id.run do
  let mut out := #[]
  for a in [0:N.V] do
    let row := N.nb[a]!
    let d := row.size
    for i in [0:d] do
      let b := row[i]!; let c := row[(i + 1) % d]!
      if a < b && a < c && N.deg a ≤ 5 && N.deg b ≤ 5 && N.deg c ≤ 5 then
        out := out.push (N.ins3 a b c)
  for y in [0:N.V] do
    let row := N.nb[y]!
    let d := row.size
    for i in [0:d] do
      let z := row[i]!
      if z < y then continue
      let p := row[(i + 1) % d]!
      let rz := N.nb[z]!
      let q := rz[(posIn rz y + 1) % rz.size]!
      if N.deg p > 5 || N.deg q > 5 then continue
      out := out.push (N.unflat y z p q)
  return out

end Trial
