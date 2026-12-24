module

import Lean
import all Lake.Check.Axioms

/-! Trace the local module and declaration dependency closure of each target theorem on a trusted local build. -/

open Lean

private def localModule (n : Name) :=
  n == `Solution || [`XY, `XXZ, `J1J2].any fun p => p.isPrefixOf n

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let source :: output :: roots := args | throw (IO.userError "Expected module, log, roots")
  unless !roots.isEmpty do throw (IO.userError "Empty target list")
  let imports : Array Import := #[{module := source.toName}]
  let e ← withImporting do
    let (_,state) ← (importModulesCore imports).run
    finalizeImport state imports {} (leakEnv := false) (loadExts := false)
  let sol : LeanExport.ExportedEnv := { constMap := e.constants.map₁, constOrder := #[] }
  let allowed : Std.HashSet Name := Std.HashSet.ofArray #[`propext,`Classical.choice,`Quot.sound]
  let ctx : Lake.Check.Axioms.Context := { solution := sol, legalAxioms := allowed }
  let out ← IO.FS.Handle.mk output .writeNew
  let mut total := 0
  for m in e.header.moduleNames do
    if localModule m then total := total + 1
  IO.println s!"import {source} localModules={total}"
  for root in roots do
    let n := root.toName
    let some (.thmInfo _) := sol.constMap[n]? | throw (IO.userError s!"No theorem: {n}")
    let (_,s) ← IO.ofExcept <|
      (Lake.Check.Axioms.loop.run ctx).run { worklist := #[n], checked := {} }
    let mut modules := 0
    let mut decls := 0
    let mut proofs := 0
    for m in e.header.moduleNames, data in e.header.moduleData do
      unless localModule m do continue
      let before := decls
      for c in data.constNames do
        unless s.checked.contains c do continue
        decls := decls + 1
        let some ci := sol.constMap[c]? | throw (IO.userError s!"Missing {c}")
        if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"Unsafe dependency: {c}")
        if let .thmInfo _ := ci then proofs := proofs + 1
        out.putStrLn s!"{root}\t{m}\t{c}"
      if before != decls then modules := modules + 1
    IO.println s!"{root} localModules={modules} localDecls={decls} theorems={proofs} allDecls={s.checked.size}"
  out.flush
