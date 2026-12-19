import TetvolExec.Wit

/-! # The check over marked tubes (spec notes/lean-spec-L8-handoff.md §4; exec, core Lean, compiled)

For a net `F` and a tube type `(a, b)`: every way to lay the lattice cylinder of period `(a, b)` and length `T` on `F` is
developed from one corner of `F`, and the end of height 0 is compared with the listed caps, symbol by symbol. -/

namespace TetvolCore.Marks
open Tetvol TetvolCore.Cover

abbrev Pt := Int × Int

/-! ## Lattice triangles (as `Chambers.Tube.corners`) -/

def tri : Bool × Pt → Pt × Pt × Pt
  | (true, (i, j)) => ((i, j), (i + 1, j), (i, j + 1))
  | (false, (i, j)) => ((i + 1, j), (i + 1, j + 1), (i, j + 1))

def lo3 (x y z : Int) : Int := min (min x y) z
def hi3 (x y z : Int) : Int := max (max x y) z

/-- the triangle meets the open strip `0 < level < T` -/
def active (a b T : Nat) (D : Bool × Pt) : Bool :=
  let t := tri D
  let x := level a b t.1; let y := level a b t.2.1; let z := level a b t.2.2
  lo3 x y z < T && 0 < hi3 x y z

/-- one triangle of each class modulo `(a, b)` that meets the strip: base points with `0 ≤ i + j < a + b` -/
def actives (a b T : Nat) : List (Bool × Pt) :=
  let c := a + b
  ((List.range c).flatMap fun (s : Nat) => (List.range (2 * (T + 2 * c) + 1)).flatMap fun (k : Nat) =>
    let i : Int := (k : Int) - (T + 2 * c : Nat)
    [(true, (i, (s : Int) - i)), (false, (i, (s : Int) - i))]).filter (active a b T)

/-- the base triangle, corners of levels `a + b`, `b`, `0` -/
def base : Bool × Pt := (false, (0, -1))

/-- a step: corners `x, y, z` of an active triangle, counterclockwise, `x` and `y` already placed -/
abbrev Step := Pt × Pt × Pt

def rots (t : Pt × Pt × Pt) : List (Pt × Pt × Pt) := [t, (t.2.1, t.2.2, t.1), (t.2.2, t.1, t.2.1)]

/-- a traversal of the active classes from the base triangle: `done` the placed points (reduced), `todo` the triangles left -/
def order (a b : Nat) : Nat → List Pt → List (Bool × Pt) → List (Pt × Pt) → List Step
  | 0, _, _, _ => []
  | fuel + 1, done, todo, edges =>
    let r := reduceMod a b
    -- a triangle of `todo` with a directed edge reverse to an edge of a placed triangle
    let cand := todo.findSome? fun D => ((rots (tri D)).find? fun t => edges.contains (r t.2.1, r t.1)).map fun t => (D, t)
    match cand with
    | none => []
    | some (D, t) =>
      t :: order a b fuel (r t.2.2 :: done) (todo.erase D)
        ((r t.1, r t.2.1) :: (r t.2.1, r t.2.2) :: (r t.2.2, r t.1) :: edges)

def steps (a b T : Nat) : List Step :=
  let r := reduceMod a b
  let t := tri base
  let A := actives a b T
  order a b A.length [r t.1, r t.2.1, r t.2.2]
    (A.filter fun D => !((rots (tri D)).any fun u => r u.1 == r t.1 && r u.2.1 == r t.2.1 && r u.2.2 == r t.2.2))
    [(r t.1, r t.2.1), (r t.2.1, r t.2.2), (r t.2.2, r t.1)]

/-! ## A net's tables -/

/-- the third vertex of the face with the directed edge `(u, v)`, and the degrees, as arrays -/
structure Tab where
  n : Nat
  F : List Face
  nx : Array (Option Nat)
  deg : Array Nat

def mkTab (n : Nat) (F : List Face) : Tab :=
  { n := n, F := F
    nx := F.foldl (fun A t =>
      ((A.set! (t.1 * n + t.2.1) (some t.2.2)).set! (t.2.1 * n + t.2.2) (some t.1)).set! (t.2.2 * n + t.1) (some t.2.1))
      (Array.replicate (n * n) none)
    deg := F.foldl (fun A t => ((A.modify t.1 (· + 1)).modify t.2.1 (· + 1)).modify t.2.2 (· + 1)) (Array.replicate n 0) }

def Tab.next (N : Tab) (u v : Nat) : Option Nat := (N.nx[u * N.n + v]?).join
def Tab.dg (N : Tab) (u : Nat) : Nat := N.deg.getD u 0

/-! ## Development -/

/-- the map of the cylinder: reduced lattice points and their vertices -/
abbrev Lay := List (Pt × Nat)

def Lay.at (a b : Nat) (L : Lay) (z : Pt) : Option Nat :=
  let w := reduceMod a b z
  (L.find? fun e => e.1 == w).map (·.2)

/-- place `v` at `z`; `none` on a clash, or if `z` is strictly inside and `v` is not of degree 6 or is already the image of
another inside point -/
def put (a b T : Nat) (N : Tab) (L : Lay) (z : Pt) (v : Nat) : Option Lay :=
  match Lay.at a b L z with
  | some v' => if v = v' then some L else none
  | none =>
    let w := reduceMod a b z
    let h := level a b w
    if 0 < h ∧ h < T then
      if N.dg v = 6 ∧ L.all (fun e => !(e.2 == v && 0 < level a b e.1 && level a b e.1 < T)) then some ((w, v) :: L) else none
    else some ((w, v) :: L)

def develop (a b T : Nat) (N : Tab) (S : List Step) (u v w : Nat) : Option Lay := do
  if N.dg w = 6 then none
  let t := tri base
  let L ← put a b T N [] t.1 u
  let L ← put a b T N L t.2.1 v
  let L ← put a b T N L t.2.2 w
  let L ← S.foldlM (fun L s => do
    let x ← Lay.at a b L s.1
    let y ← Lay.at a b L s.2.1
    let z ← N.next x y
    put a b T N L s.2.2 z) L
  -- the end line of height `T` carries a vertex of degree other than 6
  if L.any (fun e => level a b e.1 == T && N.dg e.2 != 6) then some L else none

/-! ## Comparison with a cap -/

def shift (a b : Nat) (m : Nat) (z : Pt) : Pt :=
  let d := Nat.gcd a b
  (z.1 + (m * (a / d) : Nat), z.2 + (m * (b / d) : Nat))

def unshift (a b : Nat) (m : Nat) (z : Pt) : Pt :=
  let d := Nat.gcd a b
  (z.1 - (m * (a / d) : Nat), z.2 - (m * (b / d) : Nat))

abbrev Row := CV × CV × CV
def rotEq (r s : Row) : Bool := r == s || r == (s.2.1, s.2.2, s.1) || r == (s.2.2, s.1, s.2.1)

/-- the vertex of a symbol under a partial numbering -/
def evalS (a b : Nat) (L : Lay) (m : Nat) (K : Array (Option Nat)) : CV → Option Nat
  | .K i => (K[i]?).join
  | .L x y => Lay.at a b L (shift a b m (x, y))

/-- one pass over the rows: a `K` symbol is placed across an edge whose two ends are known -/
def growK (a b : Nat) (N : Tab) (L : Lay) (m : Nat) (rows : List Row) (K : Array (Option Nat)) : Array (Option Nat) :=
  rows.foldl (fun K r => [r, (r.2.1, r.2.2, r.1), (r.2.2, r.1, r.2.1)].foldl (fun K t =>
    match t.2.2 with
    | .K i => if (K[i]?).join.isNone then
        match evalS a b L m K t.1, evalS a b L m K t.2.1 with
        | some x, some y => match N.next x y with
          | some z => K.set! i (some z)
          | none => K
        | _, _ => K
      else K
    | .L _ _ => K) K) K

/-- a numbering of the end piece, from the end points and the rows of the cap (untrusted: `capMatch` checks it) -/
def guessK {a b : Nat} (N : Tab) (L : Lay) (X : Cap a b) (m : Nat) : Array (Option Nat) :=
  let K0 := X.epts.foldl (fun K e => match Lay.at a b L (shift a b m e.1) with
    | some v => K.set! e.2 (some v)
    | none => K) (Array.replicate X.deg.length none)
  (List.range X.deg.length).foldl (fun K _ => growK a b N L m X.faces K) K0

/-- strictly between the end lines -/
def insideP (a b T : Nat) (z : Pt) : Bool := 0 < level a b z && level a b z < T

/-- the symbol `L` of a lattice point, in the cap's frame -/
def symL (a b m : Nat) (z : Pt) : CV := let w := reduceMod a b (unshift a b m z); .L w.1 w.2

/-- the symbol seen at the corner `z` of a low triangle (spec D2) -/
def sees (a b T : Nat) (L : Lay) (K : List Nat) (m : Nat) (z : Pt) : Option CV :=
  if 0 < level a b z then some (symL a b m z) else
    match Lay.at a b L z with
    | none => none
    | some v =>
      match K.findIdx? (· == v) with
      | some i => some (.K i)
      | none => (L.find? fun e => e.2 == v && insideP a b T e.1 && level a b e.1 < ((a + b : Nat) : Int)).map
          fun e => symL a b m e.1

def seesRow (a b T : Nat) (L : Lay) (K : List Nat) (m : Nat) (D : Bool × Pt) : Option Row :=
  match sees a b T L K m (tri D).1, sees a b T L K m (tri D).2.1, sees a b T L K m (tri D).2.2 with
  | some x, some y, some z => some (x, y, z)
  | _, _, _ => none

/-- a corner on or below the end line of height 0 -/
def lowT (a b : Nat) (D : Bool × Pt) : Bool :=
  level a b (tri D).1 ≤ 0 || level a b (tri D).2.1 ≤ 0 || level a b (tri D).2.2 ≤ 0

/-- the vertex `v` is on the open tube -/
def innerV (a b T : Nat) (L : Lay) (v : Nat) : Bool := L.any fun e => e.2 == v && insideP a b T e.1

/-- the triangle `D` goes to the face `f` -/
def onto (a b : Nat) (L : Lay) (D : Bool × Pt) (f : Nat × Nat × Nat) : Bool :=
  match Lay.at a b L (tri D).1, Lay.at a b L (tri D).2.1, Lay.at a b L (tri D).2.2 with
  | some x, some y, some z => f == (x, y, z) || f == (y, z, x) || f == (z, x, y)
  | _, _, _ => false

/-- the faces not covered -/
def uncov (a b : Nat) (F : List (Nat × Nat × Nat)) (A : List (Bool × Pt)) (L : Lay) : List (Nat × Nat × Nat) :=
  F.filter fun f => !A.any fun D => onto a b L D f

def allK (K : List Nat) (f : Nat × Nat × Nat) : Bool := K.contains f.1 && K.contains f.2.1 && K.contains f.2.2

/-- the row of a face inside the piece -/
def rowK (K : List Nat) (f : Nat × Nat × Nat) : Row := (.K (K.idxOf f.1), .K (K.idxOf f.2.1), .K (K.idxOf f.2.2))

/-- the conditions of `capCheck` on faces and end points, `U` the faces not covered -/
def capCheck2 {a b : Nat} (T : Nat) (A : List (Bool × Pt)) (L : Lay) (X : Cap a b) (m : Nat) (K : List Nat)
    (U : List (Nat × Nat × Nat)) : Bool :=
  A.all (fun D => !lowT a b D || match seesRow a b T L K m D with
    | some r => X.faces.any (rotEq r)
    | none => false) &&
  U.all (fun f => !allK K f || X.faces.any (rotEq (rowK K f))) &&
  X.faces.all (fun r => A.any (fun D => lowT a b D && match seesRow a b T L K m D with
    | some s => rotEq s r
    | none => false) || U.any fun f => allK K f && rotEq (rowK K f) r) &&
  (levelPoints a b 0).all (fun z => match lookup X.epts z with
    | some i => Lay.at a b L (shift a b m z) == K[i]? && i < K.length
    | none => false) &&
  K.all (fun v => !innerV a b T L v) &&
  A.all (fun D => [(tri D).1, (tri D).2.1, (tri D).2.2].all fun z => match Lay.at a b L z with
    | some v => innerV a b T L v || ((!decide (level a b z ≤ 0) || K.contains v) &&
        (!decide ((T : Int) ≤ level a b z) || !K.contains v))
    | none => false) &&
  U.all (fun f => allK K f || (!K.contains f.1 && !K.contains f.2.1 && !K.contains f.2.2 &&
    !innerV a b T L f.1 && !innerV a b T L f.2.1 && !innerV a b T L f.2.2))

/-- the end of height 0 matches the cap `X` with shift `m` (spec D3), the piece having the vertices `K` in this order; the last
three conditions say that `K` is the closed piece (`Ends`) -/
def capCheck {a b : Nat} (T : Nat) (N : Tab) (A : List (Bool × Pt)) (L : Lay) (X : Cap a b) (m : Nat) (K : List Nat) : Bool :=
  K.length == X.deg.length && K.all (· < N.n) && decide K.Nodup && K.map N.dg == X.deg &&
  capCheck2 T A L X m K (uncov a b N.F A L)

/-- the check at the guessed numbering of the piece -/
def capMatch {a b : Nat} (T : Nat) (N : Tab) (A : List (Bool × Pt)) (L : Lay) (X : Cap a b) (m : Nat) : Bool :=
  let K := guessK N L X m
  !K.any Option.isNone && capCheck T N A L X m (K.toList.filterMap id)

/-! ## All marks of a net -/

def rev (F : List Face) : List Face := F.map fun t => (t.1, t.2.2, t.2.1)

/-- for one orientation of the face list: the marks that develop, each with the cap and shift that match, if any -/
def marks1 {a b : Nat} (caps : List (Cap a b)) (T n : Nat) (A : List (Bool × Pt)) (S : List Step) (F : List Face) :
    List (Option (Nat × Nat)) :=
  let N := mkTab n F
  (F.flatMap fun t => [(t.1, t.2.1, t.2.2), (t.2.1, t.2.2, t.1), (t.2.2, t.1, t.2.1)]).filterMap fun t =>
    (develop a b T N S t.1 t.2.1 t.2.2).map fun L =>
      (List.range caps.length).findSome? fun i => match caps[i]? with
        | some X => ((List.range (Nat.gcd a b)).find? fun m => capMatch T N A L X m).map fun m => (i, m)
        | none => none

def marks {a b : Nat} (caps : List (Cap a b)) (T n : Nat) (F : List Face) : List (Option (Nat × Nat)) :=
  let A := actives a b T
  let S := steps a b T
  marks1 caps T n A S F ++ marks1 caps T n A S (rev F)

/-- the listed caps of the twelve types, in the order of `Bridge.twelve` -/
def capLists : List (Σ a b : Nat, List (Cap a b)) :=
  [⟨2, 1, caps21⟩, ⟨2, 2, caps22⟩, ⟨3, 0, caps30⟩, ⟨3, 1, caps31⟩, ⟨3, 2, caps32⟩, ⟨4, 0, caps40⟩, ⟨4, 1, caps41⟩, ⟨3, 3, caps33⟩,
    ⟨4, 2, caps42⟩, ⟨5, 0, caps50⟩, ⟨5, 1, caps51⟩, ⟨6, 0, caps60⟩]

/-- the size of the auxiliary net of type `(a, b)`, `c = a + b`: for `c ≤ 5`, `2 K + c` with `2 K = c² + c − 2` (`b = 0`) or
`c² − c`; for `c = 6`, 30 or 25 -/
def markBound (a b : Nat) : Nat :=
  if a + b ≤ 5 then (if b = 0 then (a + b) ^ 2 + (a + b) - 2 else (a + b) ^ 2 - (a + b)) + (a + b) else if b = 0 then 30 else 25

/-- every mark that develops on a net of the list matches a listed cap, for the types with `n` within the bound -/
def marksAt (n : Nat) (L : List (List (Nat × Nat × Nat))) : Bool :=
  capLists.all fun D => if markBound D.1 D.2.1 < n then true else
    let T := D.1 + D.2.1 + Nat.gcd D.1 D.2.1
    let A := actives D.1 D.2.1 T
    let S := steps D.1 D.2.1 T
    L.all fun F => (marks1 D.2.2 T n A S F).all Option.isSome && (marks1 D.2.2 T n A S (rev F)).all Option.isSome

end TetvolCore.Marks
