import Lean.Replay
import Lean.Util.CollectAxioms

/-!
# Replay the local proofs in Lean's kernel

After a fresh `lake build`, run `lake env lean --run checks/Replay.lean`.
The checker reads compiled declarations from project modules, including private
helpers. Only external dependencies are imported into the initial environment.
Lean's built-in replay routine excludes unsafe and partial implementation code.
-/

open Lean

namespace ProjectCheck

private def roots := #[`Elliptope, `RankCertificates, `SignPatterns]

private def isProject (n : Name) : Bool := roots.any (·.isPrefixOf n)

private structure Project where
  modules : Std.HashSet Name := {}
  imports : Array Import := #[]
  decls : Std.HashMap Name ConstantInfo := {}
  skipped : Array Name := #[]

/-- Read the proof-bearing part even for modules with split object files. -/
private def readData (mod : Name) : IO ModuleData := do
  let path ← findOLean mod
  if ← (path.addExtension "private").pathExists then
    let files := #[path, path.addExtension "server", path.addExtension "private"]
    let some (data, _) := (← readModuleDataParts files).back?
      | throw <| IO.userError s!"Cannot read object files for {mod}"
    return data
  let (data, _) ← readModuleData path
  if data.isModule then
    throw <| IO.userError s!"Missing private proof data for {mod}"
  return data

/-- Select by the module that defined each constant. Private and automatically
generated declarations need not start with a project namespace. -/
private def readProject : IO Project := do
  let mut todo := roots
  let mut p : Project := {}
  while !todo.isEmpty do
    let mod := todo.back!
    todo := todo.pop
    if p.modules.contains mod then continue
    p := { p with modules := p.modules.insert mod }
    let data ← readData mod
    for imp in data.imports do
      if isProject imp.module then
        todo := todo.push imp.module
      else
        p := { p with imports := p.imports.push imp }
    for ci in data.constants do
      if ci.isAxiom then
        throw <| IO.userError s!"Unexpected project axiom {ci.name} in {mod}"
      if ci.isUnsafe || ci.isPartial then
        p := { p with skipped := p.skipped.push ci.name }
        continue
      if let some prev := p.decls[ci.name]? then
        -- Different modules can generate the same equation theorem on demand.
        if let .thmInfo a := prev then
          if let .thmInfo b := ci then
            if a == b then continue
        throw <| IO.userError s!"Conflicting project declarations of {ci.name}"
      p := { p with decls := p.decls.insert ci.name ci }
  return p

/-- A single visited set covers the full transitive dependency graph. -/
private def checkAxioms (env : Environment) (p : Project) : IO Unit := do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut state : CollectAxioms.State := {}
  let mut count := 0
  for (name, ci) in p.decls do
    unless env.contains name do
      throw <| IO.userError s!"Missing declaration {name} after replay"
    unless ci matches .thmInfo _ do continue
    count := count + 1
    state := (((CollectAxioms.collect name).run env).run state).2
    for ax in state.axioms do
      unless allowed.contains ax do
        throw <| IO.userError s!"Theorem {name} depends on unexpected axiom {ax}"
  if count == 0 then throw <| IO.userError "No project theorems found"
  IO.println s!"Axiom audit passed for {count} theorems. Used {state.axioms.qsort Name.lt}."

def run : IO Unit := do
  initSearchPath (← findSysroot)
  let p ← readProject
  let base ← importModules p.imports {} (trustLevel := 0)
  for mod in base.header.moduleNames do
    if isProject mod then
      throw <| IO.userError s!"Project module {mod} is already in the base environment"
  for (name, _) in p.decls do
    if base.contains name then
      throw <| IO.userError s!"Project constant {name} already exists before replay"
  let checked ← Environment.replay p.decls base
  IO.println s!"Kernel replay passed for {p.decls.size} declarations from {p.modules.size} modules."
  unless p.skipped.isEmpty do
    IO.println s!"Lean replay excluded unsafe or partial implementations {p.skipped}."
  checkAxioms checked p

end ProjectCheck

def main : IO Unit := ProjectCheck.run
