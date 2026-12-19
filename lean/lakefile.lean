import Lake
open Lake DSL

package «Tetvol» where

require Taut from git
  "https://github.com/peterdoyle1717/taut-lean.git" @ "ff3ec671ba15791e2aa4c926a2a206b6ad62050e"

require Chambers from git
  "https://github.com/peterdoyle1717/phyllohedra.git" @ "9757c5ec0db613499b30da57eaac33294f34843d"

lean_lib «TetvolCore» where
  precompileModules := true

@[default_target]
lean_lib «Tetvol» where

-- the compiled layer of spec L7 (generation, net check, circumference, witness keys). Apart from TetvolCore: every
-- module importing TetvolCore depends on the hash of its whole shared library, so adding a module there rebuilds the
-- 231 modules of Tetvol.Direct (19 hours on doob)
lean_lib «TetvolExec» where
  precompileModules := true

/-- the .txt files of a directory as build inputs: the hash of each goes into the trace. (Lake 4.29's `input_dir` hands
its dependents an empty trace: an edited seed file was not noticed, 2026-12-16.) -/
def txtTrace (dir : System.FilePath) : FetchM (Job Unit) := Job.async do
  let ps := (← dir.walkDir).filter fun p => p.extension == some "txt"
  for p in ps.qsort (toString · < toString ·) do
    addTrace (← computeTrace p)

-- the check over marked tubes (spec L8 §4); apart from TetvolExec so that it does not touch the chunk certificates
lean_lib «TetvolMarks» where
  precompileModules := true

-- the seed lists read by `include_str` in TetvolSeeds.lean
target seedData pkg : Unit := txtTrace (pkg.dir / ".." / "data" / "seeds")

lean_lib «TetvolSeeds» where
  extraDepTargets := #[`seedData]

-- the hints, one generated module per size
lean_lib «TetvolHints» where

-- the generated finite certificate
lean_lib «TetvolChunks» where

lean_lib «Trial» where
  precompileModules := true

lean_exe growtrial where
  root := `Trial.Main

lean_exe circtrial where
  root := `Trial.CircMain

lean_exe growall where
  root := `Trial.MainAll

lean_exe circch where
  root := `Trial.CircChMain

lean_exe covergen where
  root := `Trial.CoverMain

lean_exe circex where
  root := `Trial.CircExMain

lean_exe nccheck where
  root := `Trial.NCMain

lean_exe mkhints where
  root := `Trial.WitMain

-- the generated certificates over marked tubes at 4 to 33 vertices
lean_lib «TetvolMarkCert» where

-- the certificates joined to the final theorem
lean_lib «TetvolFinal» where

lean_exe marktest where
  root := `Trial.MarkMain
