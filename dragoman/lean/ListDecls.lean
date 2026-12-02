/-
listdecls: read compiled modules directly from their .olean files and print
one JSON object per constant with its source range, kind, and flags.

Usage:
  listdecls [--signatures] [--uses] [--owners-file=<path>] <Module.Name> ...
-/
import Lean
open Lean

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

def ppSig (env : Environment) (n : Name) : IO String := do
  let ctx : Core.Context := { fileName := "<listdecls>", fileMap := default,
                              options := Std.Format.format.width.set ({} : Options) 100 }
  let st : Core.State := { env }
  let (fmt, _) ← (PrettyPrinter.ppSignature n).toIO ctx st
  return fmt.fmt.pretty 100

unsafe def main (args : List String) : IO UInt32 := do
  let withSig := args.contains "--signatures"
  let withUses := args.contains "--uses"
  let ownersArg? := args.find? (fun a => a.startsWith "--owners-file=")
  let mut ownersFilter? : Option (Std.HashSet String) := none
  if let some oa := ownersArg? then
    let path := (oa.drop "--owners-file=".length).toString
    let content ← IO.FS.readFile path
    let mut s : Std.HashSet String := {}
    for line in content.splitOn "\n" do
      let t := line.trimAscii.toString
      if !t.isEmpty then
        s := s.insert t
    ownersFilter? := some s
  let modArgs := args.filter (fun a =>
    a != "--signatures" && a != "--uses" && !a.startsWith "--owners-file=")
  if modArgs.isEmpty then
    IO.eprintln "usage: listdecls [--signatures] [--uses] [--owners-file=<path>] <Module.Name> ..."
    return 2
  let modNames := modArgs.map String.toName
  initSearchPath (← findSysroot)
  if withSig then enableInitializersExecution
  let env ← importModules (modNames.map fun m => { module := m }).toArray {} (trustLevel := 1024)
    (loadExts := withSig)
  let mut rows : Array (String × Nat × Nat × String) := #[]
  let mut soloEnvCache : Std.HashMap Name Environment := {}
  for modName in modNames do
    let some mi := env.getModuleIdx? modName | IO.eprintln s!"module not found: {modName}"; return 3
    let idx := mi.toNat
    let modStr := modName.toString
    let md := env.header.moduleData[idx]!
    let mut instNames : Std.HashSet Name := {}
    for e in Meta.instanceExtension.ext.getModuleEntries env mi do
      let entry := match e with
        | .global x => x
        | .scoped _ x => x
      if let some g := entry.globalName? then
        instNames := instNames.insert g
    let mut modRanges : Std.HashMap Name DeclarationRanges := {}
    for (rn, dr) in declRangeExt.toPersistentEnvExtension.getModuleEntries env mi (level := .server) do
      modRanges := modRanges.insert rn dr
    for ci in md.constants do
      let n := ci.name
      let ranges? := modRanges[n]?
      let (line, col) := match ranges? with
        | some r => (r.range.pos.line, r.range.pos.column)
        | none => (0, 0)
      let obj := Json.mkObj [
        ("module", toJson modStr),
        ("name", toJson n.toString),
        ("user_name", toJson ((privateToUserName? n).getD n).toString),
        ("kind", toJson (kindOf ci)),
        ("line", toJson line),
        ("column", toJson col),
        ("has_range", toJson ranges?.isSome),
        ("private", toJson (isPrivateName n)),
        ("internal", toJson n.isInternal),
        ("projection", toJson (env.isProjectionFn n)),
        ("structure", toJson (isStructure env n)),
        ("instance", toJson (instNames.contains n)),
        ("aux_recursor", toJson (isAuxRecursor env n)),
        ("no_confusion", toJson (isNoConfusion env n)),
        ("matcher", toJson (Meta.isMatcherCore env n)),
        ("reserved", toJson (isReservedName env n)),
        ("level_params", toJson (ci.levelParams.map Name.toString)),
        ("end_line", toJson (ranges?.map (·.range.endPos.line) |>.getD 0)),
        ("end_column", toJson (ranges?.map (·.range.endPos.column) |>.getD 0))
      ]
      let obj := if withUses then
          let used := ci.getUsedConstantsAsSet.toList.filterMap fun u =>
            let m := match env.getModuleIdxFor? u with
              | some umi => env.allImportedModuleNames[umi.toNat]!.toString
              | none => ""
            match ownersFilter? with
            | some oset =>
              if oset.contains m && m != modStr then
                some (Json.arr #[toJson u.toString, toJson m])
              else none
            | none =>
              some (Json.arr #[toJson u.toString, toJson m])
          obj.setObjVal! "uses" (Json.arr used.toArray)
        else obj
      let obj ← if withSig && ranges?.isSome && !n.isInternal then do
          let sigEnv ← if env.getModuleIdxFor? n != some mi then
              match soloEnvCache[modName]? with
              | some se => pure se
              | none =>
                enableInitializersExecution
                let se ← importModules #[{ module := modName }] {} (trustLevel := 1024) (loadExts := true)
                soloEnvCache := soloEnvCache.insert modName se
                pure se
            else pure env
          pure (obj.setObjVal! "signature" (toJson (← ppSig sigEnv n)))
        else pure obj
      rows := rows.push (modStr, line, col, obj.compress)
  let lt := fun (a b : String × Nat × Nat × String) =>
    a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 &&
      (a.2.2.1 < b.2.2.1 || (a.2.2.1 == b.2.2.1 && a.2.2.2 < b.2.2.2)))))
  for r in rows.qsort lt do
    IO.println r.2.2.2
  return 0
