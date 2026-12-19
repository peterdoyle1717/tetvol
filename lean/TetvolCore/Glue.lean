/-!
# Gluing two caps along a tube (spec L3, M2): executable part

A line-by-line transcription of `caplib.glue` (shared/exchange/math-scripts/dual-circuits/caps/caplib.py, lines
480–563). Core Lean only, so that this module can be precompiled and the fixture checks run at compiled speed; the
proofs about `glue` are in `Tetvol/Glue.lean`.

A cap of type `(p, q)` lists its closed piece's vertices `K 0, …, K (nK-1)` with their degrees, its faces, whose
vertices are `K i` or lattice points `L x y` of the half-tube in the cap's frame, and its end points: the lattice
points of level 0 (reduced) that are vertices of the closed piece. The level of `(x, y)` is `q x - p y`.

Differences from caplib, none changing the result (the fixtures of `TetvolCore/Fixtures` compare outputs):
* the interior vertex of the reduced lattice point `z` of level `L` is numbered by a formula, `n0 + n1 + (L/d - 1) d
  + (x + y) / (c/d)`, in place of caplib's dictionary filled level by level in `level_points` order: the points of a
  level are those `(s - y, y)` with `s ∈ [0, c)`, `q s ≡ L (mod c)`, one `s` in each block of `c/d`, in increasing `s`;
* the vertex links are walked from the least out-neighbour rather than from the first in caplib's dictionary order
  (whether the walk closes up after `deg` steps does not depend on the start, the next-vertex map being a
  permutation of the out-neighbours once directed edges are unique and reversed);
* the out-degree of `u` is counted as the number of face corners at `u`, which is caplib's count of directed edges
  `(u, ·)`.
-/

namespace TetvolCore

/-- a vertex of a cap's face: a vertex of the closed piece, or a lattice point of the half-tube -/
inductive CV where
  | K : Nat → CV
  | L : Int → Int → CV
deriving DecidableEq, Repr, Inhabited

/-- a cap of type `(p, q)` (caplib's dictionary: `deg`, `faces`, `epts`; `nK = deg.length`) -/
structure Cap (p q : Nat) where
  deg : List Nat
  faces : List (CV × CV × CV)
  epts : List ((Int × Int) × Nat)
deriving Repr, Inhabited

/-- caplib `reduce_mod`: subtract `k (p, q)` with `k = ⌊(x + y)/(p + q)⌋` -/
def reduceMod (p q : Nat) (z : Int × Int) : Int × Int :=
  let k := (z.1 + z.2) / ((p : Int) + q)
  (z.1 - k * p, z.2 - k * q)

/-- the level `q x - p y` -/
def level (p q : Nat) (z : Int × Int) : Int := (q : Int) * z.1 - (p : Int) * z.2

/-- caplib `level_points`: the reduced lattice points of level `L` -/
def levelPoints (p q : Nat) (L : Int) : List (Int × Int) :=
  let c : Int := (p : Int) + q
  (List.range (p + q)).filterMap fun (s0 : Nat) =>
    let s : Int := s0
    if (q * s - L) % c == 0 then
      let y := (q * s - L) / c
      some (s - y, y)
    else none

/-- association-list lookup -/
def lookup (l : List ((Int × Int) × Nat)) (z : Int × Int) : Option Nat :=
  (l.find? (fun e => e.1 == z)).map (·.2)

/-- rotate a triangle so that its least vertex comes first -/
def rot (t : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let (a, b, c) := t
  if a ≤ b ∧ a ≤ c then (a, b, c) else if b ≤ a ∧ b ≤ c then (b, c, a) else (c, a, b)

/-- lexicographic `≤` on triples -/
def tleq (s t : Nat × Nat × Nat) : Bool :=
  s.1 < t.1 || (s.1 == t.1 && (s.2.1 < t.2.1 || (s.2.1 == t.2.1 && s.2.2 ≤ t.2.2)))

/-- lexicographic `≤` on pairs -/
def pleq (s t : Nat × Nat) : Bool := s.1 < t.1 || (s.1 == t.1 && s.2 ≤ t.2)

/-- drop adjacent repeats -/
def dedupAdj {α} [BEq α] : List α → List α
  | a :: b :: l => if a == b then dedupAdj (b :: l) else a :: dedupAdj (b :: l)
  | l => l

/-- no two adjacent entries equal -/
def nodupAdj {α} [BEq α] : List α → Bool
  | a :: b :: l => !(a == b) && nodupAdj (b :: l)
  | _ => true

/-- the directed edges of a face list -/
def dedges (F : List (Nat × Nat × Nat)) : List (Nat × Nat) :=
  F.flatMap fun (a, b, c) => [(a, b), (b, c), (c, a)]

/-- the corners of a face list: `(u, v, w)` for each face `(u, v, w)` and its two rotations -/
def corners (F : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  F.flatMap fun (a, b, c) => [(a, b, c), (b, c, a), (c, a, b)]

/-- the link of `u` closes up in one cycle through all `n` of its out-neighbours: from the least, follow
`v ↦ w` (the face `(u, v, w)`) -/
def linkOneCycle (pairs : List (Nat × Nat)) : Bool :=
  match pairs.map (·.1) |>.min? with
  | none => false
  | some v0 =>
    let n := pairs.length
    let next (v : Nat) : Option Nat := (pairs.find? (·.1 == v)).map (·.2)
    let rec go (v : Nat) (k : Nat) (fuel : Nat) : Bool :=
      match fuel with
      | 0 => false
      | fuel + 1 =>
        match next v with
        | none => false
        | some w => if w == v0 then k + 1 == n else if k + 1 ≥ n then false else go w (k + 1) fuel
    go v0 0 (n + 1)

/-- caplib's acceptance tests of a face list on `0..V-1` with prescribed out-degrees `want`: every label below `V`,
no loop, no directed edge twice, every reverse present, out-degrees `want`, every link one cycle -/
def netOK (V : Nat) (want : List Nat) (F : List (Nat × Nat × Nat)) : Bool :=
  let E := (dedges F).mergeSort pleq
  let C := corners F
  F.all (fun t => t.1 < V && t.2.1 < V && t.2.2 < V) &&
  E.all (fun e => e.1 != e.2) &&
  nodupAdj E &&
  ((dedges F).map (fun e => (e.2, e.1))).mergeSort pleq == E &&
  (List.range V).map (fun u => (C.filter (·.1 == u)).length) == want &&
  (List.range V).all (fun u => linkOneCycle ((C.filter (·.1 == u)).map (·.2)))

/-- the interior vertex at the reduced lattice point `z` of level `L`, `0 < L < T` -/
def tid (p q n01 : Nat) (z : Int × Int) (L : Int) : Nat :=
  let c : Int := (p : Int) + q
  let d : Int := (Nat.gcd p q : Int)
  (n01 + ((L / d - 1) * d + (z.1 + z.2) / (c / d))).toNat

/-- the vertex at the lattice point `z` of the closed tube of length `T`, in `X`'s frame (caplib `at`): an interior
vertex strictly between the end lines, an end point of `X` at level 0, an end point of `Y` at level `T` (`Y`'s
point `w - z`), else `none` -/
def atv {p q : Nat} (X Y : Cap p q) (w : Int × Int) (T : Int) (z : Int × Int) : Option Nat :=
  let n0 := X.deg.length
  let n1 := Y.deg.length
  let L := level p q z
  let z' := reduceMod p q z
  if 0 < L ∧ L < T then some (tid p q (n0 + n1) z' L)
  else if L = 0 then lookup X.epts z'
  else if L = T then (lookup Y.epts (reduceMod p q (w.1 - z'.1, w.2 - z'.2))).map (n0 + ·)
  else none

/-- a face of `X` (bottom) in the closed tube -/
def v0 {p q : Nat} (X Y : Cap p q) (w : Int × Int) (T : Int) : CV → Option Nat
  | .K i => some i
  | .L x y => atv X Y w T (x, y)

/-- a face of `Y` (top) in the closed tube: `Y`'s point `z` sits at `w - z` -/
def v1 {p q : Nat} (X Y : Cap p q) (w : Int × Int) (T : Int) : CV → Option Nat
  | .K i => some (X.deg.length + i)
  | .L x y => atv X Y w T (w.1 - x, w.2 - y)

/-- a triangle under a vertex map, rotated least-first -/
def triOf (f : CV → Option Nat) (t : CV × CV × CV) : Option (Nat × Nat × Nat) :=
  match f t.1, f t.2.1, f t.2.2 with
  | some a, some b, some c => some (rot (a, b, c))
  | _, _, _ => none

/-- the lattice triangles with every vertex strictly between the end lines (caplib: levels `L` from `-c` to
`T + c` in steps of `d`, the two triangles at each point of `level_points(L)`) -/
def latFaces {p q : Nat} (X Y : Cap p q) (w : Int × Int) (T : Int) : List (Nat × Nat × Nat) :=
  let c : Int := (p : Int) + q
  let d : Int := (Nat.gcd p q : Int)
  (List.range ((T + 2 * c).toNat / (Nat.gcd p q) + 1)).flatMap fun (k : Nat) =>
    let L : Int := -c + (k : Int) * d
    (levelPoints p q L).flatMap fun z =>
      let (x, y) := z
      [[(x, y), (x + 1, y), (x, y + 1)], [(x + 1, y), (x + 1, y + 1), (x, y + 1)]].filterMap fun tr =>
        if tr.all (fun u => 0 < level p q u ∧ level p q u < T) then
          match tr.map (atv X Y w T) with
          | [some a, some b, some c] => some (rot (a, b, c))
          | _ => none
        else none

/-- the number of vertices of the closed tube of length `T` -/
def nV {p q : Nat} (X Y : Cap p q) (T : Int) : Nat :=
  X.deg.length + Y.deg.length + (T / (Nat.gcd p q : Int) - 1).toNat * Nat.gcd p q

/-- caplib `glue(cap0, cap1, w)`: the net with `X` at the bottom and `Y` at the top, the point `z` of `Y`'s frame
at `w - z` in `X`'s frame; `(V, faces)` with faces rotated least-first and sorted, or `none` -/
def glue {p q : Nat} (X Y : Cap p q) (w : Int × Int) : Option (Nat × List (Nat × Nat × Nat)) :=
  let d : Int := (Nat.gcd p q : Int)
  let T := level p q w
  if T < d ∨ T % d ≠ 0 then none else
  let V := nV X Y T
  match X.faces.mapM (triOf (v0 X Y w T)), Y.faces.mapM (triOf (v1 X Y w T)) with
  | some F0, some F1 =>
    let F := dedupAdj ((F0 ++ F1 ++ latFaces X Y w T).mergeSort tleq)
    if F.length ≠ 2 * V - 4 then none
    else if netOK V (X.deg ++ Y.deg ++ List.replicate (V - X.deg.length - Y.deg.length) 6) F then some (V, F)
    else none
  | _, _ => none

/-- transitions.py `unit_level`: the first `(x, y)`, `x` then `y` running over `[-c-1, c+1]`, of level `d` -/
def unitLevel (a b : Nat) : Int × Int :=
  let c := a + b
  let r := (List.range (2 * c + 3)).map (fun (i : Nat) => (i : Int) - ((c + 1 : Nat) : Int))
  ((r.flatMap fun x => r.map fun y => (x, y)).find? (fun z => level a b z == (Nat.gcd a b : Int))).getD (0, 0)

/-- transitions.py `wpos`: `(T/d) u₀ + s (a, b)/d`, for `s` given as a natural number in `[0, d)` -/
def wposN (a b : Nat) (T s : Nat) : Int × Int :=
  let d := Nat.gcd a b
  let u := unitLevel a b
  let k : Int := (T / d : Nat)
  (k * u.1 + (s * a / d : Nat), k * u.2 + (s * b / d : Nat))

/-- the gluing at length `T` and position `s ∈ [0, d)` -/
def glueTSN {a b : Nat} (X Y : Cap a b) (T s : Nat) : Option (Nat × List (Nat × Nat × Nat)) :=
  glue X Y (wposN a b T s)

/-- a hash of a gluing's output, for the fixtures: `none ↦ 0`; else `1 +` the polynomial hash of `V` and the face
list modulo `2^61 - 1` (the same function as `scripts/gen-glue-fixtures.py`) -/
def ghash : Option (Nat × List (Nat × Nat × Nat)) → Nat
  | none => 0
  | some (V, F) =>
    let M := 2305843009213693951
    let step (h x : Nat) : Nat := (h * 1000003 + x + 1) % M
    1 + (F.foldl (fun h t => step (step (step h t.1) t.2.1) t.2.2) (step 0 V))

end TetvolCore
