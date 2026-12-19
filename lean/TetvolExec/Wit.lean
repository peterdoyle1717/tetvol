import TetvolCore.Caps
import TetvolCore.Tube
import TetvolExec.Cover
import TetvolExec.Circ
import TetvolExec.NetCheck

/-! # Witness keys and the check of one entry (spec notes/lean-spec-L7-coverage.md §6a; exec, core Lean, compiled) -/

namespace TetvolCore.Wit
open Tetvol TetvolCore.Cover

/-! ## Seed data: one net per line, three characters per face, label `v` as the character `48 + v` -/

def decodeFaces : List Char → List Face
  | a :: b :: c :: r => (a.toNat - 48, b.toNat - 48, c.toNat - 48) :: decodeFaces r
  | _ => []

def decodeNets (s : String) : List (List Face) :=
  ((s.splitOn "\n").filter (fun l => !l.isEmpty)).map fun l => decodeFaces l.toList

/-! ## Gluings -/

/-- the key of the gluing of caps `i`, `j` at length `T` and position `s`, when the state is admissible with
`a + b ≤ T`, the gluing exists, has `n` vertices and passes the net check -/
def glueKey {a b : Nat} (caps : List (Cap a b)) (n i j T s : Nat) : Option (List Face) :=
  if a + b ≤ T ∧ T % Nat.gcd a b = 0 ∧ s < Nat.gcd a b then
    match caps[i]?, caps[j]? with
    | some X, some Y =>
      match glueTSN X Y T s with
      | some (W, F) => if W = n ∧ NC.netCheckE n F = true then key n F else none
      | none => none
    | _, _ => none
  else none

/-- the one length at which the gluing of caps `X`, `Y` can have `n` vertices (`Vof`); 0 if negative -/
def lenFor {a b : Nat} (n : Nat) (X Y : Cap a b) : Nat :=
  let t : Int := (n : Int) - 2 - (capA6I X + capA6I Y) / 6
  if 0 ≤ t then t.toNat else 0

/-- the key of the gluing of caps `i`, `j` at position `s` that has `n` vertices -/
def glueKeyAt {a b : Nat} (caps : List (Cap a b)) (n i j s : Nat) : Option (List Face) :=
  match caps[i]?, caps[j]? with
  | some X, some Y => glueKey caps n i j (lenFor n X Y) s
  | _, _ => none

/-- the same, the type given by its place `t` in the order of `Bridge.twelve` -/
def hintKey (n t i j s : Nat) : Option (List Face) :=
  match t with
  | 0 => glueKeyAt caps21 n i j s
  | 1 => glueKeyAt caps22 n i j s
  | 2 => glueKeyAt caps30 n i j s
  | 3 => glueKeyAt caps31 n i j s
  | 4 => glueKeyAt caps32 n i j s
  | 5 => glueKeyAt caps40 n i j s
  | 6 => glueKeyAt caps41 n i j s
  | 7 => glueKeyAt caps33 n i j s
  | 8 => glueKeyAt caps42 n i j s
  | 9 => glueKeyAt caps50 n i j s
  | 10 => glueKeyAt caps51 n i j s
  | 11 => glueKeyAt caps60 n i j s
  | _ => none

/-- number of caps and number of positions of type `t` -/
def typeSize (t : Nat) : Nat × Nat :=
  [(caps21.length, 1), (caps22.length, 2), (caps30.length, 3), (caps31.length, 1), (caps32.length, 1),
    (caps40.length, 4), (caps41.length, 1), (caps33.length, 3), (caps42.length, 2), (caps50.length, 5),
    (caps51.length, 1), (caps60.length, 6)].getD t (0, 0)

/-! ## One entry, with a hint

A hint says which witness to look at. It is untrusted: the check below is sound for every hint. -/

inductive Hint where
  /-- the gluing of caps `i`, `j` of type `t` at position `s` -/
  | glue (t i j s : Nat)
  /-- a net of the two lists -/
  | list
  /-- circumference above 6 -/
  | wide
deriving Repr, Inhabited

/-- one hint per line: `t i j s`, or `L`, or anything else for `wide` -/
def decodeHints (s : String) : Array Hint :=
  ((s.splitOn "\n").map fun l =>
    if l == "L" then Hint.list else
      match (l.splitOn " ").map String.toNat? with
      | [some t, some i, some j, some k] => .glue t i j k
      | _ => .wide).toArray

/-- well formed, a Chambers 6-net, and: its key is that of the hinted gluing, or is in `S`, or the circumference search
rejects it -/
def checkEntry (S : Std.HashSet (List Face)) (h : Hint) (n : Nat) (F : List Face) : Bool :=
  wfE n F && NC.netCheckE n F &&
    match h with
    | .glue t i j s =>
      match key n F, hintKey n t i j s with
      | some K, some K' => K == K'
      | _, _ => false
    | .list => match key n F with | some K => S.contains K | none => false
    | .wide => !Circ.circExec n F

/-- `checkEntry` along a list, the hints read from position `i` on -/
def checkFrom (S : Std.HashSet (List Face)) (H : Array Hint) (n : Nat) : Nat → List (List Face) → Bool
  | _, [] => true
  | i, F :: L => checkEntry S (H.getD i .wide) n F && checkFrom S H n (i + 1) L

end TetvolCore.Wit
