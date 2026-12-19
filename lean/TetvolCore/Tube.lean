import TetvolCore.Direct
import TetvolCore.Sym

/-! # The value function of the capped tubes and its certificate: executable part

Spec notes/lean-spec-L3-M6M7.md (with its G1 changes). For one tube type `(a, b)`: the caps' moves, the terminal
family, the direct states (M5), a table of values on lengths `T < T1 + P` and slopes; `Gcert` extends the table
periodically, `Rstep` is the one-step recursion of scripts/tubedp.py's `G` with children read through `Gcert`, and
`certOK` is the finite check from which `Tetvol/Tube.lean` proves `Gcert = Rstep` at every admissible state. -/

namespace Tetvol
open TetvolCore

/-- a cap's move: F3 (one result) or F4 (two), each result `(j₂, ΔT, Δs)` -/
structure Move where
  f3 : Bool
  res : List (Nat × Nat × Nat)

/-- the terminal family: from length `Tfam` on, the value `(V − v0) / D` for `V ≥ v0` (`D = 0`: the value `0`) -/
structure Fam where
  Tfam : Nat
  v0 : Int
  D : Nat

/-- the family's value at `V` vertices -/
def Fam.val (f : Fam) (V : Int) : Option Int := if f.v0 ≤ V then some ((V - f.v0) / (f.D : Int)) else none

/-- six times the area of a cap: the sum of its prescribed degrees less `3d` (as `capA6` in `Tetvol/Glue.lean`) -/
def capA6I {a b : Nat} (X : Cap a b) : Int := (X.deg.foldr (· + ·) 0 : Nat) - 3 * (Nat.gcd a b : Int)

/-- the data of one tube type -/
structure TubeData (a b : Nat) where
  caps : List (Cap a b)
  mv : List (Option Move)
  fam : Option Fam
  P : Nat
  T0 : Nat
  T1 : Nat
  tab : Std.HashMap (Nat × Nat × Nat × Nat) Int
  slope : Std.HashMap (Nat × Nat × Nat) Int
  dir : List DState
  dirIdx : Std.HashMap (Nat × Nat × Nat × Nat) Nat
  br : List (Option Branch)

namespace TubeData
variable {a b : Nat} (D : TubeData a b)

def c (_ : TubeData a b) : Nat := a + b
def d (_ : TubeData a b) : Nat := Nat.gcd a b
def n : Nat := D.caps.length

/-- the vertex count of the gluing of caps `i`, `j` at length `T` (`glue_verts`) -/
def Vof (i j T : Nat) : Int :=
  match D.caps[i]?, D.caps[j]? with
  | some X, some Y => 2 + (T : Int) + (capA6I X + capA6I Y) / 6
  | _, _ => 0

/-- the least length from which a move of cap `i` applies: `c + d + max ΔT` -/
def TV (m : Move) : Nat := D.c + D.d + m.res.foldr (fun r acc => max r.2.1 acc) 0

/-- cap `i`'s move, if it has one and it applies at length `T` -/
def mvAt (i T : Nat) : Option Move :=
  match D.mv[i]? with
  | some (some m) => if D.TV m ≤ T then some m else none
  | _ => none

/-- cap `i` is terminal -/
def term (i : Nat) : Bool := match D.mv[i]? with | some none => true | _ => false

/-- the family value of a state, when both caps are terminal, `T ≥ Tfam` and `V` is in the family's domain -/
def famAt (i j T : Nat) : Option Int :=
  match D.fam with
  | some f => if D.term i && D.term j && decide (f.Tfam ≤ T) then f.val (D.Vof i j T) else none
  | none => none

/-- the table extended periodically: `T < T1` read off the table; else `T = T' + m P` with `T' ∈ [T1, T1 + P)` -/
def Gcert (i j T s : Nat) : Option Int :=
  if T < D.T1 then D.tab[(i, j, T, s)]?
  else
    let m := (T - D.T1) / D.P
    (D.tab[(i, j, T - m * D.P, s)]?).map (· + (m : Int) * D.slope.getD (i, j, s) 0)

/-- the value of a direct state from its M5 entry: the index gives a position in `dir`, and the entry there must
have the queried key -/
def directVal (i j T s : Nat) : Option Int :=
  match D.dirIdx[(i, j, T, s)]? with
  | some k =>
    match D.dir[k]? with
    | some e => if e.i == i && e.j == j && e.T == T && e.s == s then some (2 * (e.V : Int) - 10 - e.t) else none
    | none => none
  | none => none

/-- the maximum of a nonempty list of optional values (`none` if any is `none`) -/
def maxOpt : List (Option Int) → Option Int
  | [] => none
  | [x] => x
  | x :: l => match x, maxOpt l with
    | some u, some v => some (max u v)
    | _, _ => none

/-- the value of a result `r` of a move at state `(·, j, T, s)`: `w + Gcert j₂ j (T − ΔT) ((s + Δs) % d)` -/
def resVal (m : Move) (j T s : Nat) (r : Nat × Nat × Nat) : Option Int :=
  (D.Gcert r.1 j (T - r.2.1) ((s + r.2.2) % D.d)).map (· + if m.f3 then 1 else 0)

/-- the one-step recursion (tubedp.G) -/
def Rstep (i j T s : Nat) : Option Int :=
  match D.famAt i j T with
  | some v => some v
  | none =>
    match D.mvAt i T with
    | some m => maxOpt (m.res.map (D.resVal m j T s))
    | none =>
      match D.mvAt j T with
      | some _ => D.Gcert j i T s
      | none => D.directVal i j T s

/-- the admissible lengths in `[lo, hi)`: multiples of `d` -/
def lens (lo hi : Nat) : List Nat := (List.range hi).filter fun T => lo ≤ T && T % D.d == 0

/-- every admissible state `(i, j, T, s)` with `T ∈ [lo, hi)` satisfies `p` -/
def allStates (lo hi : Nat) (p : Nat → Nat → Nat → Nat → Bool) : Bool :=
  (List.range D.n).all fun i => (List.range D.n).all fun j =>
    (D.lens lo hi).all fun T => (List.range D.d).all fun s => p i j T s

/-- `some` values that agree -/
def someEq : Option Int → Option Int → Bool
  | some x, some y => x == y
  | _, _ => false

/-- 0. the moves: one per cap, F3 with one result and F4 with two, results in range with `d ∣ ΔT`, `Δs < d`, and
the closed piece losing `1 − ΔT` vertices (`|X| − |X'| + ΔT = 1`) -/
def movesOK : Bool :=
  D.mv.length == D.n &&
  (List.range D.n).all fun i =>
    match D.mv[i]?, D.caps[i]? with
    | some none, _ => true
    | some (some m), some X =>
      (if m.f3 then m.res.length == 1 else m.res.length == 2) &&
      m.res.all fun r => decide (r.1 < D.n) && r.2.1 % D.d == 0 && decide (r.2.2 < D.d) &&
        match D.caps[r.1]? with
        | some X' => (X.deg.length : Int) - X'.deg.length + r.2.1 == 1
        | none => false
    | _, _ => false

/-- 1. the range: `0 < P`, `d ∣ P, T0, T1`, `c ≤ T0 ≤ T1`, `T1 ≥ Tfam`, `T1 ≥ TV` of every move, `T1 − ΔT ≥ T0`;
the family's `D ∣ P` (or `D = 0`) -/
def rangeOK : Bool :=
  0 < D.P && D.P % D.d == 0 && D.T0 % D.d == 0 && D.T1 % D.d == 0 && decide (D.c ≤ D.T0) && decide (D.T0 ≤ D.T1) &&
  (match D.fam with | some f => decide (f.Tfam ≤ D.T1) && (f.D == 0 || D.P % f.D == 0) | none => true) &&
  D.mv.all fun o => match o with
    | some m => decide (D.TV m ≤ D.T1) && m.res.all fun r => decide (D.T0 + r.2.1 ≤ D.T1)
    | none => true

/-- 2. the recursion on the table: `Gcert = Rstep` below `T1 + P` (`none = none` allowed below `T0`) -/
def recOK : Bool :=
  D.allStates D.c (D.T1 + D.P) fun i j T s =>
    if T < D.T0 then D.Gcert i j T s == D.Rstep i j T s else someEq (D.Gcert i j T s) (D.Rstep i j T s)

/-- 3. coverage: below `T1`, a state dispatched to the direct case has its M5 entry; below `c + d` it may instead
fail to glue -/
def coverOK : Bool :=
  D.allStates D.c D.T1 fun i j T s =>
    match D.famAt i j T, D.mvAt i T, D.mvAt j T with
    | none, none, none =>
      match D.caps[i]?, D.caps[j]? with
      | some X, some Y => (decide (T < D.c + D.d) && (glueTSN X Y T s).isNone) || (D.directVal i j T s).isSome
      | _, _ => false
    | _, _, _ => true

/-- 4. periodicity below `T1`: `Gcert (t + P) = Gcert t + slope` for `T0 ≤ t < T1` -/
def periodOK : Bool :=
  D.allStates D.T0 D.T1 fun i j t s =>
    someEq (D.Gcert i j (t + D.P) s) ((D.Gcert i j t s).map (· + D.slope.getD (i, j, s) 0))

/-- 5. dominance on the window `[T1, T1 + P)`: at a move state, every result's slope is at most the state's and a
result of the state's slope attains the value; at a half-turn state the slopes of `(i, j)` and `(j, i)` agree; at a
terminal pair the family is defined and the slope is `P / D` -/
def domOK : Bool :=
  D.allStates D.T1 (D.T1 + D.P) fun i j T s =>
    let k := D.slope.getD (i, j, s) 0
    match D.famAt i j T with
    | some _ => match D.fam with
      | some f => k == ((D.P / f.D : Nat) : Int)
      | none => false
    | none =>
      match D.mvAt i T with
      | some m =>
        m.res.all (fun r => decide (D.slope.getD (r.1, j, (s + r.2.2) % D.d) 0 ≤ k)) &&
        m.res.any (fun r => D.slope.getD (r.1, j, (s + r.2.2) % D.d) 0 == k &&
          someEq (D.resVal m j T s r) (D.Gcert i j T s))
      | none =>
        match D.mvAt j T with
        | some _ => D.slope.getD (j, i, s) 0 == k
        | none => false

/-! ### 6. Locality (spec notes/lean-spec-L3-M3-locality.md §3, §10) -/

/-- a result's check: the table is a bijection from the bottom cap's other vertices and the lattice points of levels
in `(0, ΔT]` onto the result cap's vertices; the area identity; `ψ` carries the flattened patch (levels up to
`ΔT + c`) onto the result's patch (levels up to `c`), as sets of cyclic triangles -/
def resOK (X : Cap a b) (B : Branch) (r : Nat × Nat × Nat) (br : BRes) : Bool :=
  match D.caps[r.1]? with
  | none => false
  | some X' =>
    let keys := ((List.range X.deg.length).filter (· != B.v)).map SV.B ++ lowPts a b r.2.1
    let ks := br.tab.map (·.1)
    let vs := br.tab.map (·.2)
    ks.length == keys.length && keys.all (fun k => ks.contains k) && ks.all (fun k => keys.contains k) &&
    decide ks.Nodup && decide vs.Nodup &&
    vs.all (· < X'.deg.length) && vs.length == X'.deg.length &&
    capA6I X' + 6 == capA6I X + 6 * (r.2.1 : Int) &&
    match capS X, capS X' with
    | some SX, some SX' =>
      cycSetEq ((flatS (.B B.v) B.link br.diag (SX ++ latUpTo a b (r.2.1 + D.c))).map
          (map3' (psi a b br.tab (delta a b r.2.1 r.2.2))))
        (SX' ++ latUpTo a b D.c)
    | _, _ => false

/-- the star of `B v` in the bottom cap is the listed link, each face once -/
def starOK (X : Cap a b) (B : Branch) : Bool :=
  (B.link.length == 3 || B.link.length == 4) && decide B.link.Nodup && !B.link.contains (.B B.v) &&
  match capS X with
  | some SX => cycSetEq (SX.filter (·.has (.B B.v))) (starFaces (.B B.v) B.link) &&
      (SX.filter (·.has (.B B.v))).length == B.link.length
  | none => false

/-- no face other than those at `B v` joins the ends of either diagonal (F4), resp. the face `{a, b, c}` is absent
(F3) -/
def freeIn (B : Branch) (S : List STri) : Bool :=
  match B.link with
  | [a, b', c'] => S.all fun t => !(t.has a && t.has b' && t.has c')
  | [y, p, z, q] => S.all fun t => t.has (.B B.v) || (!(t.has y && t.has z) && !(t.has p && t.has q))
  | _ => false

/-- the check of cap `i`'s move: star, results, the F4 diagonals one per result, free diagonals on the levels up
to `2c` (lengths beyond `2c`) and on every full gluing of length `TV ≤ T ≤ 2c` -/
def brOK (i : Nat) : Bool :=
  match D.mv[i]?, D.br[i]?, D.caps[i]? with
  | some none, some none, _ => true
  | some (some m), some (some B), some X =>
    starOK X B && (m.f3 == (B.link.length == 3)) && B.res.length == m.res.length &&
    (m.res.zip B.res).all (fun (r, br) => D.resOK X B r br) && decide (B.res.map (·.diag)).Nodup &&
    match capS X with
    | none => false
    | some SX =>
      freeIn B (SX ++ latUpTo a b (2 * D.c)) &&
      (List.range D.n).all fun j => (D.lens (D.TV m) (2 * D.c + 1)).all fun T => (List.range D.d).all fun s =>
        match D.caps[j]? with
        | some Y => match symG X Y (wposN a b T s) with
          | some S => freeIn B S
          | none => true
        | none => false
  | _, _, _ => false

/-- 6. locality: the per-cap facts and every cap's move data -/
def locOK : Bool :=
  level a b (unitLevel a b) == (Nat.gcd a b : Int) && D.caps.all capF2 && D.br.length == D.n &&
  (List.range D.n).all D.brOK

/-- the certificate -/
def certOK : Bool := D.movesOK && D.rangeOK && D.recOK && D.coverOK && D.periodOK && D.domOK && D.locOK

end TubeData

/-! ## Reading the data -/

/-- the rows of a string, each a list of integers -/
def intRows (str : String) : List (List Int) :=
  (str.splitOn "\n").filterMap fun l =>
    let ns := (l.splitOn " ").filterMap String.toInt?
    if ns.isEmpty then none else some ns

/-- a table from rows `i j T s v` -/
def parseTab (str : String) : Std.HashMap (Nat × Nat × Nat × Nat) Int :=
  Std.HashMap.ofList ((intRows str).filterMap fun r => match r with
    | [i, j, T, s, v] => some ((i.toNat, j.toNat, T.toNat, s.toNat), v)
    | _ => none)

/-- slopes from rows `i j s k` -/
def parseSlope (str : String) : Std.HashMap (Nat × Nat × Nat) Int :=
  Std.HashMap.ofList ((intRows str).filterMap fun r => match r with
    | [i, j, s, k] => some ((i.toNat, j.toNat, s.toNat), k)
    | _ => none)

/-- the index of a list of direct states: key ↦ position (the last one, for a repeated key) -/
def dirIndex (l : List DState) : Std.HashMap (Nat × Nat × Nat × Nat) Nat :=
  Std.HashMap.ofList ((List.range l.length).zip l |>.map fun (k, e) => ((e.i, e.j, e.T, e.s), k))

end Tetvol
