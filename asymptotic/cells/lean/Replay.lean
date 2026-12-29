/- Extra kernel check. Use the same Lean.Kernel.Environment.replay as leanchecker.
   Read the compiled modules directly. Only the external imports of CubeDensity
   form the initial environment. Keep it alive while replaying the entire chain. -/
import Lean.CoreM
import Lean.Replay

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let names := "TileBase TileBits Data20 TileCount TileOffsets TileCheck Check20 TileSafe Table20 TileShapes TileBridge TileLine TileMove TileVolume TileSum TileLimit TileTheorem Bound20 Data36 Table36 Bound36".splitOn " "
  let names := "CubeDensity" :: names
  let fileOf (m : String) := System.FilePath.mk (".lake/build/lib/lean/" ++ m ++ ".olean")
  let (base, _) ← readModuleData (fileOf "CubeDensity")
  for i in base.imports do
    if names.contains i.module.toString then throw <| IO.userError "Project import in base"
  let external ← importModules base.imports {} 0
  let mut k := external.toKernelEnv
  let targets := [`Cube.bound20, `Cube.eventual108, `Cube.above108, `Cube.bound36, `Cube.eventual36, `Cube.Tiles.checked_bound]
  for n in targets ++ [`Cube.Good, `Cube.maxPoints, `Cube.main_bound] do
    if (k.find? n).isSome then throw <| IO.userError s!"{n} already in initial environment"
  IO.println "Initial environment excludes the project theorems and definitions."
  for m in names do
    let file := fileOf m
    let (d, _) ← readModuleData file
    if d.isModule || d.constNames.size != d.constants.size then
      throw <| IO.userError s!"Unexpected module format in {m}"
    let mut constants : Std.HashMap Name ConstantInfo := {}
    for n in d.constNames, c in d.constants do
      if n != c.name then throw <| IO.userError "Unexpected name"
      if c.isAxiom then throw <| IO.userError s!"Project axiom: {n}"
      constants := constants.insert n c
    if constants.size != d.constants.size then throw <| IO.userError "Duplicate name"
    k ← k.replay constants
    for c in d.constants do
      if !c.isUnsafe && !c.isPartial && (k.find? c.name).isNone then
        throw <| IO.userError s!"Missing declaration: {c.name}"
    IO.println s!"{m}: replay OK ({constants.size} entries)"
  for n in targets do
    let some (.thmInfo _) := k.find? n | throw <| IO.userError s!"Missing theorem {n}"
    IO.println s!"Checked: {n}"
