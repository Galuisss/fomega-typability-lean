import Lean
import FomegaCollapse

open Lean

/-- Export all safe project declarations, including private helpers.
    The exporter follows their transitive dependencies. -/
def isProject (name : Name) : Bool := (`FomegaCollapse).isPrefixOf name

run_cmd do
  let env ← getEnv
  for (name, info) in env.constants.toList do
    if let some i := env.getModuleIdxFor? name then
      if isProject env.header.moduleNames[i.toNat]! && !info.isUnsafe && !info.isPartial then
        IO.println name.toString
