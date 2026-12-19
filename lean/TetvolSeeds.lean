import TetvolExec.Wit

/-! # The external seed lists: buckygen's 6-nets of minimum degree 5 (spec notes/lean-spec-L7-coverage.md §6a)

The files data/seeds/md5-n.txt, 12 ≤ n ≤ 41 (none at 13), 99,275 nets; provenance and checksums in data/seeds/README.md.
Nothing is asserted about them here: their completeness is the hypothesis `Seeds5Complete seeds n`. -/

namespace Tetvol
open TetvolCore TetvolCore.Cover

/-- the text of the seed list at `n` vertices -/
def rawSeeds : Nat → String
  | 12 => include_str "../data/seeds/md5-12.txt"
  | 14 => include_str "../data/seeds/md5-14.txt"
  | 15 => include_str "../data/seeds/md5-15.txt"
  | 16 => include_str "../data/seeds/md5-16.txt"
  | 17 => include_str "../data/seeds/md5-17.txt"
  | 18 => include_str "../data/seeds/md5-18.txt"
  | 19 => include_str "../data/seeds/md5-19.txt"
  | 20 => include_str "../data/seeds/md5-20.txt"
  | 21 => include_str "../data/seeds/md5-21.txt"
  | 22 => include_str "../data/seeds/md5-22.txt"
  | 23 => include_str "../data/seeds/md5-23.txt"
  | 24 => include_str "../data/seeds/md5-24.txt"
  | 25 => include_str "../data/seeds/md5-25.txt"
  | 26 => include_str "../data/seeds/md5-26.txt"
  | 27 => include_str "../data/seeds/md5-27.txt"
  | 28 => include_str "../data/seeds/md5-28.txt"
  | 29 => include_str "../data/seeds/md5-29.txt"
  | 30 => include_str "../data/seeds/md5-30.txt"
  | 31 => include_str "../data/seeds/md5-31.txt"
  | 32 => include_str "../data/seeds/md5-32.txt"
  | 33 => include_str "../data/seeds/md5-33.txt"
  | 34 => include_str "../data/seeds/md5-34.txt"
  | 35 => include_str "../data/seeds/md5-35.txt"
  | 36 => include_str "../data/seeds/md5-36.txt"
  | 37 => include_str "../data/seeds/md5-37.txt"
  | 38 => include_str "../data/seeds/md5-38.txt"
  | 39 => include_str "../data/seeds/md5-39.txt"
  | 40 => include_str "../data/seeds/md5-40.txt"
  | 41 => include_str "../data/seeds/md5-41.txt"
  | _ => ""

/-- the seed nets with `n` vertices -/
def seeds (n : Nat) : List (List Face) := Wit.decodeNets (rawSeeds n)

end Tetvol
