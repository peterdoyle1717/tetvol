import Std.Data.HashMap
import Std.Data.HashSet
/-!
# The F3/F4 evaluators and the leaf checker: executable part (core Lean only)

The definitions of `Tetvol/Eval.lean` (spec L2a), `Tetvol/EvalPot.lean`, `Tetvol/EvalMemo.lean` and the relabelling
search (spec notes/lean-spec-L3-M5-leaves.md), moved here unchanged in meaning so that this module can be
precompiled and `native_decide` runs them at compiled speed. Every theorem about them is in `Tetvol/`. Absolute
values are written with `Int.natAbs` (core Lean has no `|·|`).
-/

namespace Tetvol

variable {n : Nat}

abbrev Tri (n : Nat) := Fin n × Fin n × Fin n

/-! ## The F3/F4 steps (Eval.lean) -/

/-- `rot x f = some (u,v)` when `f` is a rotation of `(x,u,v)` -/
def rot (x : Fin n) (f : Tri n) : Option (Fin n × Fin n) :=
  if f.1 = x then some (f.2.1, f.2.2) else if f.2.1 = x then some (f.2.2, f.1)
  else if f.2.2 = x then some (f.1, f.2.1) else none

/-- the link edges of the faces at `x`, every occurrence kept -/
def star (x : Fin n) (F : List (Tri n)) : List (Fin n × Fin n) := F.filterMap (rot x)

def HasV (x : Fin n) (f : Tri n) : Prop := f.1 = x ∨ f.2.1 = x ∨ f.2.2 = x
instance (x : Fin n) (f : Tri n) : Decidable (HasV x f) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- the faces not containing `x` -/
def removeX (x : Fin n) (F : List (Tri n)) : List (Tri n) := F.filter fun f => ¬ HasV x f

/-- `f` is a rotation of the reverse of `t` -/
def IsRevRot (t f : Tri n) : Prop :=
  f = (t.1, t.2.2, t.2.1) ∨ f = (t.2.2, t.2.1, t.1) ∨ f = (t.2.1, t.1, t.2.2)
instance (t f : Tri n) : Decidable (IsRevRot t f) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- add `t`, cancelling the first listed reverse of it if there is one -/
def addCancel (F : List (Tri n)) (t : Tri n) : List (Tri n) :=
  match F.find? (fun f => decide (IsRevRot t f)) with
  | some f => F.erase f
  | none => F ++ [t]

/-- the edge of the star leaving `u` -/
def nextOf (S : List (Fin n × Fin n)) (u : Fin n) : Option (Fin n) := (S.find? (fun e => e.1 = u)).map Prod.snd

/-- F3 at `x`: the star is exactly the cycle a→b→c→a -/
def step3 (x : Fin n) (F : List (Tri n)) : Option (List (Tri n)) :=
  match star x F with
  | (a, b) :: _ =>
    match nextOf (star x F) b with
    | some c =>
      if x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (star x F).Perm [(a, b), (b, c), (c, a)] then
        some (addCancel (removeX x F) (a, b, c)) else none
    | none => none
  | [] => none

/-- F4 at `x`: the star is exactly the cycle y→p→z→q→y; the two flattenings -/
def step4 (x : Fin n) (F : List (Tri n)) : Option (List (Tri n) × List (Tri n)) :=
  match star x F with
  | (y, p) :: _ =>
    match nextOf (star x F) p with
    | some z =>
      match nextOf (star x F) z with
      | some q =>
        if x ≠ y ∧ x ≠ p ∧ x ≠ z ∧ x ≠ q ∧ y ≠ p ∧ y ≠ z ∧ y ≠ q ∧ p ≠ z ∧ p ≠ q ∧ z ≠ q ∧
            (star x F).Perm [(y, p), (p, z), (z, q), (q, y)] then
          some (addCancel (addCancel (removeX x F) (y, p, z)) (y, z, q),
                addCancel (addCancel (removeX x F) (p, z, q)) (p, q, y))
        else none
      | none => none
    | none => none
  | [] => none

def pick3 (F : List (Tri n)) : Option (List (Tri n)) := (List.finRange n).findSome? fun x => step3 x F
def pick4 (F : List (Tri n)) : Option (List (Tri n) × List (Tri n)) := (List.finRange n).findSome? fun x => step4 x F

/-- the exact evaluator -/
def tv : Nat → List (Tri n) → Option Nat
  | _, [] => some 0
  | 0, _ :: _ => none
  | k + 1, F@(_ :: _) =>
    match pick3 F with
    | some G => (tv k G).map (1 + ·)
    | none =>
      match pick4 F with
      | some (G1, G2) =>
        match tv k G1, tv k G2 with
        | some a, some b => some (2 + min a b)
        | _, _ => none
      | none => none

/-- the cone bound: the least number of listed faces avoiding a vertex -/
def coneBound (F : List (Tri n)) : Nat :=
  ((List.finRange n).map fun x => (removeX x F).length).foldr min F.length

/-- the upper-bound evaluator, following the choices `cs` at F4 steps (`true` = second flattening) -/
def ub : Nat → List Bool → List (Tri n) → Nat
  | _, _, [] => 0
  | 0, _, F@(_ :: _) => coneBound F
  | k + 1, cs, F@(_ :: _) =>
    match pick3 F with
    | some G => 1 + ub k cs G
    | none =>
      match pick4 F with
      | some (G1, G2) =>
        match cs with
        | true :: cs' => 2 + ub k cs' G2
        | false :: cs' => 2 + ub k cs' G1
        | [] => 2 + ub k [] G1
      | none => coneBound F

/-! ## Leaf certificates (EvalPot.lean) -/

/-- the sign of the permutation that sorts three distinct numbers -/
def tsign (a b c : Nat) : Int := if a < b ∧ b < c ∨ b < c ∧ c < a ∨ c < a ∧ a < b then 1 else -1

/-- a leaf certificate: an integer potential, read on sorted triples, and its scale -/
structure LeafCert where
  M : Nat
  fn : Nat → Nat → Nat → Int

/-- a potential listed on sorted triples where nonzero, as a function, through a hash map -/
def potOfList (r : List ((Nat × Nat × Nat) × Int)) : Nat → Nat → Nat → Int :=
  let m : Std.HashMap (Nat × Nat × Nat) Int := Std.HashMap.ofList r
  fun a b d => m.getD (a, b, d) 0

/-- the certificate of a potential listed on sorted triples -/
def LeafCert.ofList (M : Nat) (r : List ((Nat × Nat × Nat) × Int)) : LeafCert := ⟨M, potOfList r⟩

/-- `r` on the sorted triple of three numbers -/
def rSorted (r : Nat → Nat → Nat → Int) (x y z : Nat) : Int :=
  r (min x (min y z)) (max (min x y) (max (min x z) (min y z))) (max x (max y z))

/-- the pullback of a potential `g` on sorted triples along a vertex map `σ` (`σ a = none`: `0` on triples through
`a`): on `a < b < c` it is `g` on the sorted image, times the sign of the sort (`0` if two images agree). Nothing is
assumed of `σ`: the checker tests the result. -/
def pullback (σ : Array (Option Nat)) (g : Nat → Nat → Nat → Int) : Nat → Nat → Nat → Int :=
  fun a b c =>
    match σ.getD a none, σ.getD b none, σ.getD c none with
    | some x, some y, some z => if x = y ∨ y = z ∨ x = z then 0 else tsign x y z * rSorted g x y z
    | _, _, _ => 0

/-- the value of an integer potential on a face list over `Fin n` (degenerate faces count 0) -/
def valueL (r : Nat → Nat → Nat → Int) (F : List (Tri n)) : Int :=
  (F.map fun f => if f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.1 ≠ f.2.2 then
    tsign f.1.val f.2.1.val f.2.2.val * rSorted r f.1.val f.2.1.val f.2.2.val else 0).sum

/-- the labels used by a face list, as an array over `0, …, n − 1` -/
def usedArr (F : List (Tri n)) : Array Bool :=
  (Array.range n).map fun x => F.any fun f => f.1.val == x || f.2.1.val == x || f.2.2.val == x

/-- the coboundary bound on the quadruples of used labels: every `a < b < c < d < n` with `u` true at all four has
`|r b c d − r a c d + r a b d − r a b c| ≤ M` -/
def potOKOn (n : Nat) (u : Array Bool) (M : Nat) (r : Nat → Nat → Nat → Int) : Bool :=
  (List.range n).all fun d => !u.getD d false || (List.range d).all fun c => !u.getD c false ||
    (List.range c).all fun b => !u.getD b false || (List.range b).all fun a => !u.getD a false ||
      decide ((r b c d - r a c d + r a b d - r a b c).natAbs ≤ M)

/-- the certificate gives a bound above `m − 1` -/
def leafOK (n : Nat) (c : LeafCert) (F : List (Tri n)) (m : Nat) : Bool :=
  0 < c.M && potOKOn n (usedArr F) c.M c.fn && decide (((m : Int) - 1) * c.M < ((valueL c.fn F).natAbs : Int))

/-- the evaluator with certified leaves -/
def tvC : Nat → (List (Tri n) → List LeafCert) → List (Tri n) → Option Nat
  | _, _, [] => some 0
  | 0, _, _ :: _ => none
  | k + 1, L, F@(_ :: _) =>
    match pick3 F with
    | some G => (tvC k L G).map (1 + ·)
    | none =>
      match pick4 F with
      | some (G1, G2) =>
        match tvC k L G1, tvC k L G2 with
        | some a, some b => some (2 + min a b)
        | _, _ => none
      | none => if (L F).any (fun c => leafOK n c F (coneBound F)) then some (coneBound F) else none

/-! ## The cached evaluator (EvalMemo.lean) -/

/-- the face list sorted by the encoding `a·n² + b·n + c` -/
def normL (F : List (Tri n)) : List (Tri n) :=
  F.mergeSort fun f g => decide (f.1.val * n * n + f.2.1.val * n + f.2.2.val ≤ g.1.val * n * n + g.2.1.val * n + g.2.2.val)

abbrev Cache (n : Nat) := Std.HashMap (List (Tri n)) Nat

/-- store a computed value -/
def store (c : Cache n) (K : List (Tri n)) : Option Nat → Cache n
  | some v => c.insert K v
  | none => c

/-- the certified evaluator with a cache -/
def tvM (L : List (Tri n) → List LeafCert) : Nat → List (Tri n) → Cache n → Option Nat × Cache n
  | _, [], c => (some 0, c)
  | 0, _ :: _, c => (none, c)
  | k + 1, F@(_ :: _), c =>
    match c.get? (normL F) with
    | some v => (some v, c)
    | none =>
      match pick3 F with
      | some G =>
        match tvM L k G c with
        | (r, c1) => let r' := r.map (1 + ·); (r', store c1 (normL F) r')
      | none =>
        match pick4 F with
        | some (G1, G2) =>
          match tvM L k G1 c with
          | (a, c1) =>
            match tvM L k G2 c1 with
            | (b, c2) =>
              let r' := match a, b with
                | some a, some b => some (2 + min a b)
                | _, _ => none
              (r', store c2 (normL F) r')
        | none =>
          let r' := if (L F).any (fun c => leafOK n c F (coneBound F)) then some (coneBound F) else none
          (r', store c (normL F) r')

end Tetvol
