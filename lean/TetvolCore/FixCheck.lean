import TetvolCore.Caps

/-! Parsing and checking the fixture rows `i j T s h`: `ghash (glueTSN caps[i] caps[j] T s) = h`. -/

namespace TetvolCore

/-- the rows of a fixture string, each a list of five numbers -/
def rows (s : String) : List (List Nat) :=
  (s.splitOn "\n").filterMap fun l =>
    let ns := (l.splitOn " ").filterMap String.toNat?
    if ns.length = 5 then some ns else none

def rowCount (s : String) : Nat := (rows s).length

/-- every row agrees with `glueTSN` on the listed caps (an index out of range fails) -/
def checkRows {a b : Nat} (caps : List (Cap a b)) (s : String) : Bool :=
  (rows s).all fun r =>
    match r with
    | [i, j, T, t, h] =>
      match caps[i]?, caps[j]? with
      | some X, some Y => ghash (glueTSN X Y T t) == h
      | _, _ => false
    | _ => false

end TetvolCore

namespace TetvolCore

/-- every listed cap has a vertex and positive prescribed degrees -/
def capsOK {a b : Nat} (l : List (Cap a b)) : Bool := l.all fun X => !X.deg.isEmpty && X.deg.all (0 < ·)

theorem capsOK_all : capsOK caps21 && capsOK caps22 && capsOK caps30 && capsOK caps31 && capsOK caps32 &&
    capsOK caps33 && capsOK caps40 && capsOK caps41 && capsOK caps42 && capsOK caps50 && capsOK caps51 &&
    capsOK caps60 = true := by decide

end TetvolCore
