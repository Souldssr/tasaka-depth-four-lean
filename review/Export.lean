import LeanExport.Basic

/- Use the pinned Lean exporter's dumpEnv. A UTF-8 file of declaration names
   keeps the full list independent of operating system command-line limits. -/
open Lean

def main (args : List String) : IO Unit := do
  let [moduleName, path] := args |
    throw <| IO.userError "expected module name and declaration list"
  initSearchPath (← findSysroot)
  let imports := #[{ module := moduleName.toName : Import }]
  let env ← importModules imports {}
  let targets ← (← IO.FS.lines path).toList.mapM fun line => do
    let some name := Syntax.decodeNameLit ("`" ++ line.trimAscii.toString) |
      throw <| IO.userError s!"invalid declaration name {line}"
    unless env.contains name do
      throw <| IO.userError s!"unknown declaration {line}"
    pure name
  if targets.isEmpty then
    throw <| IO.userError "empty declaration list"
  LeanExport.dumpEnv env (some targets)
