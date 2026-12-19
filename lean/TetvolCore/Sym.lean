import TetvolCore.Glue

/-!
# The symbolic gluing (spec notes/lean-spec-L3-M3-locality.md §1, §3): executable part

`glue` (TetvolCore/Glue.lean) numbers the vertices of the closed tube: the bottom cap's `0..n0-1`, the top cap's
`n0..n0+n1-1`, the lattice points by `tid`. Here the same faces are listed with symbolic vertices `SV`: `B i` (the
bottom cap's vertex `i`), `U k` (the top cap's vertex `k`), `L x y` (the reduced lattice point `(x, y)` in the
bottom cap's frame). `labS` is the numbering; `Tetvol/Sym.lean` proves that `glue`'s faces are the numbered
symbolic ones. `rawG` is `glue` without its checks.

The branch data of a cap's move (`Branch`) and the finite checks on them (`starOK`, `tabOK`, `patchOK`, `freeOK`)
are here too; `TetvolCore/Tube.lean` runs them over a tube type (`locOK`).
-/

namespace TetvolCore

/-- a vertex of the closed tube: of the bottom cap's closed piece, of the top cap's, or a reduced lattice point -/
inductive SV where
  | B : Nat → SV
  | U : Nat → SV
  | L : Int → Int → SV
deriving DecidableEq, Repr, Inhabited

/-- a symbolic triangle -/
abbrev STri := SV × SV × SV

/-- `atv` with symbolic values -/
def atvS {p q : Nat} (X Y : Cap p q) (w : Int × Int) (T : Int) (z : Int × Int) : Option SV :=
  let L := level p q z
  let z' := reduceMod p q z
  if 0 < L ∧ L < T then some (.L z'.1 z'.2)
  else if L = 0 then (lookup X.epts z').map .B
  else if L = T then (lookup Y.epts (reduceMod p q (w.1 - z'.1, w.2 - z'.2))).map .U
  else none

/-- `v0` with symbolic values -/
def v0S {p q : Nat} (X Y : Cap p q) (w : Int × Int) (T : Int) : CV → Option SV
  | .K i => some (.B i)
  | .L x y => atvS X Y w T (x, y)

/-- `v1` with symbolic values -/
def v1S {p q : Nat} (X Y : Cap p q) (w : Int × Int) (T : Int) : CV → Option SV
  | .K i => some (.U i)
  | .L x y => atvS X Y w T (w.1 - x, w.2 - y)

/-- a triangle under a symbolic vertex map (no rotation) -/
def triS (f : CV → Option SV) (t : CV × CV × CV) : Option STri :=
  match f t.1, f t.2.1, f t.2.2 with
  | some a, some b, some c => some (a, b, c)
  | _, _, _ => none

/-- the reduced lattice point as a symbolic vertex -/
def lv (p q : Nat) (u : Int × Int) : SV := let r := reduceMod p q u; .L r.1 r.2

/-- the lattice triangles of `latFaces`' enumeration (base levels `-c, -c+d, …` up to `top + c`, the two
triangles at each reduced point of the level) whose three levels satisfy `P` -/
def latF (p q : Nat) (top : Int) (P : Int → Int → Int → Bool) : List STri :=
  let c : Int := (p : Int) + q
  let d : Int := (Nat.gcd p q : Int)
  (List.range ((top + 2 * c).toNat / (Nat.gcd p q) + 1)).flatMap fun (k : Nat) =>
    let L : Int := -c + (k : Int) * d
    (levelPoints p q L).flatMap fun z =>
      let (x, y) := z
      [[(x, y), (x + 1, y), (x, y + 1)], [(x + 1, y), (x + 1, y + 1), (x, y + 1)]].filterMap fun tr =>
        match tr with
        | [u1, u2, u3] =>
          if P (level p q u1) (level p q u2) (level p q u3) then some (lv p q u1, lv p q u2, lv p q u3) else none
        | _ => none

/-- the lattice triangles strictly between the end lines of a tube of length `T` -/
def latS (p q : Nat) (T : Int) : List STri :=
  latF p q T fun l1 l2 l3 => decide (0 < l1 ∧ l1 < T) && decide (0 < l2 ∧ l2 < T) && decide (0 < l3 ∧ l3 < T)

/-- the lattice triangles above level 0 with every level at most `hi` -/
def latUpTo (p q : Nat) (hi : Int) : List STri :=
  latF p q hi fun l1 l2 l3 => decide (0 < l1 ∧ l1 ≤ hi) && decide (0 < l2 ∧ l2 ≤ hi) && decide (0 < l3 ∧ l3 ≤ hi)

/-- the numbering of the symbolic vertices (as `glue`'s): `B i ↦ i`, `U k ↦ n0 + k`, `L z ↦ tid` -/
def labS (p q n0 n1 : Nat) : SV → Nat
  | .B i => i
  | .U k => n0 + k
  | .L x y => tid p q (n0 + n1) (x, y) (level p q (x, y))

/-- a map on each vertex of a triangle -/
def map3' {α β : Type} (f : α → β) (t : α × α × α) : β × β × β := (f t.1, f t.2.1, f t.2.2)

/-- the symbolic faces of the closed tube (`glue`'s faces before numbering, rotation, sorting and the checks) -/
def symG {p q : Nat} (X Y : Cap p q) (w : Int × Int) : Option (List STri) :=
  let T := level p q w
  match X.faces.mapM (triS (v0S X Y w T)), Y.faces.mapM (triS (v1S X Y w T)) with
  | some A, some B => some (A ++ B ++ latS p q T)
  | _, _ => none

/-- `glue` without its checks: the numbered, rotated symbolic faces -/
def rawG {p q : Nat} (X Y : Cap p q) (w : Int × Int) : Option (List (Nat × Nat × Nat)) :=
  (symG X Y w).map fun S => S.map fun t => rot (map3' (labS p q X.deg.length Y.deg.length) t)

/-- the raw gluing at length `T` and position `s` -/
def rawTS {a b : Nat} (X Y : Cap a b) (T s : Nat) : Option (List (Nat × Nat × Nat)) := rawG X Y (wposN a b T s)

/-! ## Cyclic triangles -/

/-- a key ordering the symbolic vertices -/
def SV.key : SV → Nat × Int × Int
  | .B i => (0, i, 0)
  | .U k => (1, k, 0)
  | .L x y => (2, x, y)

/-- `u ≤ v` in the key order -/
def SV.le (u v : SV) : Bool :=
  let a := u.key; let b := v.key
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 ≤ b.2.2)))

/-- the rotation of a symbolic triangle with its least vertex first -/
def cycN (t : STri) : STri :=
  let (a, b, c) := t
  if SV.le a b && SV.le a c then (a, b, c) else if SV.le b a && SV.le b c then (b, c, a) else (c, a, b)

/-- the same cyclic triangle -/
def cycEq (s t : STri) : Bool := cycN s == cycN t

/-- `A` and `B` have the same cyclic triangles -/
def cycSetEq (A B : List STri) : Bool := A.all (fun t => B.any (cycEq t)) && B.all (fun t => A.any (cycEq t))

/-- the vertex `v` is in the triangle -/
def STri.has (t : STri) (v : SV) : Bool := t.1 == v || t.2.1 == v || t.2.2 == v

/-! ## Branch data -/

/-- one result of a move: the map `φ` on the bottom cap's other vertices and the lattice points of levels in
`(0, ΔT]` (to the result cap's vertex indices), and, for F4, whether this result is the flattening along the
diagonal `yz` (`true`) or `pq` (`false`) -/
structure BRes where
  tab : List (SV × Nat)
  diag : Bool
deriving Repr

/-- a cap's move: the chosen vertex, its link in the cyclic order of its star (`[a, b, c]` or `[y, p, z, q]`), and
the data of each result (aligned with the move's results) -/
structure Branch where
  v : Nat
  link : List SV
  res : List BRes
deriving Repr

/-- the faces of the star of `x` with the link `l` -/
def starFaces (x : SV) : List SV → List STri
  | [a, b, c] => [(x, a, b), (x, b, c), (x, c, a)]
  | [y, p, z, q] => [(x, y, p), (x, p, z), (x, z, q), (x, q, y)]
  | _ => []

/-- the faces replacing the star: F3 `(a, b, c)`; F4 along `yz`: `(y, p, z), (y, z, q)`; along `pq`:
`(p, z, q), (p, q, y)` -/
def newFaces (l : List SV) (diag : Bool) : List STri :=
  match l with
  | [a, b, c] => [(a, b, c)]
  | [y, p, z, q] => if diag then [(y, p, z), (y, z, q)] else [(p, z, q), (p, q, y)]
  | _ => []

/-- the flattening of a face list at `x` -/
def flatS (x : SV) (l : List SV) (diag : Bool) (S : List STri) : List STri :=
  S.filter (fun t => !t.has x) ++ newFaces l diag

/-- the bottom cap's symbolic faces, independent of the length once it exceeds `c` (`w` unused) -/
def capS {p q : Nat} (X : Cap p q) : Option (List STri) :=
  X.faces.mapM (triS (v0S X X (0, 0) ((p : Int) + q + 1)))

/-- the map `ψ` of a result: the table, else the lattice shift `z ↦ r(z − δ)`, `U` fixed -/
def psi (p q : Nat) (tab : List (SV × Nat)) (δ : Int × Int) (u : SV) : SV :=
  match (tab.find? (·.1 == u)).map (·.2) with
  | some k => .B k
  | none =>
    match u with
    | .L x y => lv p q (x - δ.1, y - δ.2)
    | u => u

/-- the shift of a result `(ΔT, Δs)`: `(ΔT/d) u₀ − Δs (a, b)/d` -/
def delta (a b ΔT Δs : Nat) : Int × Int :=
  let d := Nat.gcd a b
  let u := unitLevel a b
  ((ΔT / d : Nat) * u.1 - (Δs * a / d : Nat), (ΔT / d : Nat) * u.2 - (Δs * b / d : Nat))

/-- the reduced lattice points of levels `d, 2d, …, ΔT` -/
def lowPts (p q : Nat) (ΔT : Nat) : List SV :=
  (List.range (ΔT / Nat.gcd p q)).flatMap fun k =>
    (levelPoints p q (((k + 1) * Nat.gcd p q : Nat) : Int)).map fun z => SV.L z.1 z.2

/-- per-cap facts (F2): face labels in range, `epts` values in range, every lattice point of a face at a level in
`[0, c]` and in `epts` at level 0, faces pairwise distinct as cyclic triangles -/
def capF2 {p q : Nat} (X : Cap p q) : Bool :=
  let c : Int := (p : Int) + q
  let n := X.deg.length
  let okV : CV → Bool
    | .K i => decide (i < n)
    | .L x y => decide (0 ≤ level p q (x, y) ∧ level p q (x, y) ≤ c) &&
        (level p q (x, y) != 0 || (lookup X.epts (reduceMod p q (x, y))).isSome)
  X.faces.all (fun t => okV t.1 && okV t.2.1 && okV t.2.2) &&
  X.epts.all (fun e => decide (e.2 < n)) &&
  match capS X with
  | some S => (List.range S.length).all fun k => (List.range S.length).all fun k' =>
      k == k' || match S[k]?, S[k']? with | some s, some t => !cycEq s t | _, _ => false
  | none => false

end TetvolCore
