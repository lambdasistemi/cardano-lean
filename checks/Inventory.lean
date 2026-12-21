import Lean
import Correspondence

open Lean

-- Count source declarations, excluding the equation and injection lemmas Lean generates.
run_cmd do
  let env ← getEnv
  for file in ← System.FilePath.readDir "lean" do
    if file.path.extension != some "lean" || file.fileName == "Axioms.lean" then continue
    let mod := Name.mkSimple file.path.fileStem.get!
    let some i := env.getModuleIdx? mod | throwError "missing module {mod}"
    for c in env.header.moduleData[i.toNat]!.constants do
      if c.isTheorem && !c.name.isInternal && (← findDeclarationRanges? c.name).isSome then
        IO.println s!"{mod} {c.name}"
