import Lean
import Lean.Replay
import Lean.Util.CollectAxioms

/-!
Read the supplied project modules as data, never as imports into the replay
base. Reject any declaration that Environment.replay would skip.
-/

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := args.map String.toName
  unless mods.contains `ZTower do
    throw <| IO.userError "missing project root"
  let mut external : Array Import := #[]
  let mut pool : Std.HashMap Name ConstantInfo := {}
  let mut keys : Array Name := #[]
  for mod in mods do
    unless (`ZTower).isPrefixOf mod do
      throw <| IO.userError s!"foreign module {mod}"
    let (data, _) ← readModuleData (← findOLean mod)
    for imp in data.imports do
      if (`ZTower).isPrefixOf imp.module then
        unless mods.contains imp.module do
          throw <| IO.userError s!"omitted project module {imp.module}"
      else external := external.push imp
    IO.println s!"{mod} : {data.constants.size} constants"
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial || pool.contains ci.name then
        throw <| IO.userError s!"unsupported or duplicate declaration {ci.name}"
      if ci matches .axiomInfo _ then
        throw <| IO.userError s!"axiom declaration {ci.name}"
      pool := pool.insert ci.name ci
      keys := keys.push ci.name
  let base ← importModules external {} 0
  for mod in base.header.moduleNames do
    if (`ZTower).isPrefixOf mod then throw <| IO.userError s!"project in imports {mod}"
  for n in keys do
    if base.contains n then throw <| IO.userError s!"pre-existing declaration {n}"
  let checked ← Environment.replay pool base
  IO.println s!"Kernel replay passed for {keys.size} constants"
  let allow : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut num := 0
  for n in keys do
    let some ci := checked.find? n | throw <| IO.userError s!"missing after replay {n}"
    let (_, result) := ((CollectAxioms.collect n).run checked).run {}
    for ax in result.axioms do
      unless allow.contains ax do throw <| IO.userError s!"unapproved dependency {ax} in {n}"
    if ci matches .thmInfo _ then
      num := num + 1
      IO.println s!"{n}  {result.axioms.toList}"
  IO.println s!"Axiom audit passed for {keys.size} constants including {num} theorem constants"
