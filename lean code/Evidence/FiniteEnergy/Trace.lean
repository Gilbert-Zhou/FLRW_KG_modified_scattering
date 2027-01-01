import FLRW.Main
import Lean

/-! Read changed modules and newly encountered constants only. Stop at the
cached graph outside the plan and at the unchanged thm:long specification. -/
open Lean

namespace AuditGraph

def classify : ConstantInfo → String
  | .axiomInfo _ => "ax"
  | .defnInfo _ => "def"
  | .thmInfo _ => "thm"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

def structural : ConstantInfo → Array Name
  | .inductInfo v => v.ctors.toArray
  | .recInfo v => v.rules.foldl (fun acc rule =>
      (acc.push rule.ctor) ++ rule.rhs.getUsedConstants) v.all.toArray
  | _ => #[]

def clean (n : Name) : String :=
  ((n.toString.replace "\t" "\\t").replace "\n" "\\n").replace "\r" "\\r"

def exportDelta (env : Environment) (roots : Array Name) (path : System.FilePath) : IO Unit := do
  let kern := env.checked.get
  let mut cache : Std.HashSet String := {}
  let mut mods : Std.HashSet String := {}
  for line in (← IO.FS.readFile "Evidence/FiniteEnergy/Plan.tsv").splitOn "\n" do
    let cols := (line.splitOn "\t").toArray
    if cols.size >= 2 then mods := mods.insert cols[1]!
  for line in (← IO.FS.readFile "Evidence/KernelGraph.tsv").splitOn "\n" do
    let cols := (line.splitOn "\t").toArray
    if cols.size >= 3 && (!mods.contains cols[2]! || cols[1]! == "FLRW.LongObstructionStatement") then
      cache := cache.insert cols[1]!
  let mut seq := roots
  let mut seen : Std.HashSet Name := {}
  let mut n := 0
  let h ← IO.FS.Handle.mk path .write
  h.putStrLn "name\tmodule\tkind\tinstance\tunsafe\tpartial\ttype_refs\tbody_refs\tstructure_refs"
  while n < seq.size do
    let key := seq[n]!
    n := n+1
    if seen.contains key || cache.contains (clean key) then continue
    seen := seen.insert key
    let some ci := kern.find? key | throw (IO.userError s!"Missing constant {key}")
    let some idx := env.getModuleIdxFor? key | throw (IO.userError s!"Missing module {key}")
    let m := env.header.moduleNames[idx.toNat]!
    let typeRefs := ci.type.getUsedConstants
    let bodyRefs := match ci.value? (allowOpaque := true) with
      | some e => e.getUsedConstants
      | none => #[]
    let mut fields := #[clean key, clean m, classify ci,
      toString (Meta.isInstanceCore env key), toString ci.isUnsafe, toString ci.isPartial]
    for many in #[typeRefs, bodyRefs, structural ci] do
      seq := seq ++ many
      fields := fields.push (toJson (many.map clean)).compress
    h.putStrLn (String.intercalate "\t" fields.toList)
  h.flush
  IO.println s!"Extracted {seen.size} changed-module or new nodes, reusing prior graph elsewhere."

end AuditGraph

run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array (Name × Name) := #[
    (`FLRW.edsScattering, `FLRW.EdSStatement),
    (`FLRW.scattering, `FLRW.ScatteringStatement),
    (`FLRW.terminalHomeomorph, `FLRW.TerminalStatement),
    (`FLRW.growthLimits, `FLRW.GrowthStatement),
    (`FLRW.main, `FLRW.MainStatement)]
  for (root, spec) in targets do
    let some c := env.checked.get.find? root | throwError "Unresolved theorem {root}"
    let some s := env.checked.get.find? spec | throwError "Unresolved specification {spec}"
    unless c.isTheorem && c.levelParams.isEmpty && c.type.consumeMData == mkConst spec do
      throwError "Expected closed theorem {root} with exactly the type {spec}"
    unless s.isDefinition && s.levelParams.isEmpty && s.type.consumeMData == mkSort .zero do
      throwError "Expected a closed proposition at {spec}"
    IO.println s!"Closed root {root} : {spec}"
  AuditGraph.exportDelta env (targets.map Prod.fst) "Evidence/FiniteEnergy/Delta.tsv"
