import FLRW.Main
import Lean

/-!
Export the actual graph of imported constants. Type, body and inductive
edges are separate. The body of a theorem or opaque definition is visited.
The checked kernel environment supplies the terms used for this audit.
-/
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

def exportGraph (env : Environment) (roots : Array Name) (path : System.FilePath) : IO Unit := do
  let kern := env.checked.get
  let mut seq := roots
  let mut ids : Std.HashMap Name Nat := {}
  for i in [:roots.size] do
    ids := ids.insert roots[i]! i
  let mut n := 0
  let mut rows := #[]
  let h ← IO.FS.Handle.mk path .write
  h.putStrLn "id\tname\tmodule\tkind\tinstance\tunsafe\tpartial\ttype_refs\tbody_refs\tstructure_refs"
  while n < seq.size do
    let key := seq[n]!
    let some ci := kern.find? key | throw (IO.userError s!"Missing constant {key}")
    let some idx := env.getModuleIdxFor? key | throw (IO.userError s!"Missing module {key}")
    let m := env.header.moduleNames[idx.toNat]!
    let typeRefs := ci.type.getUsedConstants
    let bodyRefs := match ci.value? (allowOpaque := true) with
      | some e => e.getUsedConstants
      | none => #[]
    let mut fields := #[toString n, clean key, clean m, classify ci,
      toString (Meta.isInstanceCore env key), toString ci.isUnsafe, toString ci.isPartial]
    for many in #[typeRefs, bodyRefs, structural ci] do
      let mut values := #[]
      for ref in many do
        if let some j := ids[ref]? then
          values := values.push (toString j)
        else
          let j := seq.size
          seq := seq.push ref
          ids := ids.insert ref j
          values := values.push (toString j)
      fields := fields.push (String.intercalate "," values.toList)
    rows := rows.push (String.intercalate "\t" fields.toList)
    n := n+1
    if rows.size == 512 then
      h.putStrLn (String.intercalate "\n" rows.toList)
      rows := #[]
  unless rows.isEmpty do
    h.putStrLn (String.intercalate "\n" rows.toList)
  h.flush
  IO.println s!"Exported {n} kernel declarations from {roots.size} roots."

end AuditGraph

run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array (Name × Name) := #[
    (`FLRW.edsScattering, `FLRW.EdSStatement),
    (`FLRW.scattering, `FLRW.ScatteringStatement),
    (`FLRW.longObstruction, `FLRW.LongObstructionStatement),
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
  AuditGraph.exportGraph env (targets.map Prod.fst) "Evidence/KernelGraph.tsv"
