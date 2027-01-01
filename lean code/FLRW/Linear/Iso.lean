import FLRW.Linear.Synthesis
import FLRW.SobolevPath

/-! The exact real-linear isomorphism on finite-energy data, with arbitrary extra weights. -/
noncomputable section
open MeasureTheory
namespace FLRW
variable {d : ℕ}

def energyAmplitudes (d : ℕ) (s r : ℝ) : Submodule ℝ (CField d) where
  carrier := {w | InH (1/2) 0 w ∧ InH s r w}
  zero_mem' := ⟨inH_zero _ _,inH_zero _ _⟩
  add_mem' := fun ha hb => ⟨ha.1.add hb.1,ha.2.add hb.2⟩
  smul_mem' := fun a _ ha => ⟨ha.1.real_smul a,ha.2.real_smul a⟩

theorem energyAmplitudes_mem {s r : ℝ} (hs : 1/2 < s) {w : CField d} :
    w ∈ energyAmplitudes d s r ↔ InH s r w :=
  ⟨fun h => h.2,fun h => ⟨h.lower hs 0,h⟩⟩

namespace Model
variable (M : Model d) {t : ℝ}

theorem spectral_zero (ht : 0 ≤ t) : M.Spectral t 0 0 := by
  simpa only [zero_smul] using (M.propagate_spec ht (inH_zero _ _)).smul 0

def energyData (ht : 0 ≤ t) (s r : ℝ) : Submodule ℝ (Data d) where
  carrier := {u | M.InAction (1/2) 0 t u ∧ M.InAction s r t u}
  zero_mem' := ⟨(M.spectral_zero ht).inAction ht (inH_zero _ _),
    (M.spectral_zero ht).inAction ht (inH_zero _ _)⟩
  add_mem' := by
    intro u v hu hv
    have h1 := M.extract_spec ht hu.1
    have h2 := M.extract_spec ht hv.1
    exact ⟨(h1.add h2).inAction ht ((h1.inH ht hu.1).add (h2.inH ht hv.1)),
      (h1.add h2).inAction ht ((h1.inH ht hu.2).add (h2.inH ht hv.2))⟩
  smul_mem' := by
    intro a u hu
    have h := M.extract_spec ht hu.1
    exact ⟨(h.smul a).inAction ht ((h.inH ht hu.1).real_smul a),
      (h.smul a).inAction ht ((h.inH ht hu.2).real_smul a)⟩

def exactIso (ht : 0 ≤ t) (s r : ℝ) :
    energyAmplitudes d s r ≃ₗ[ℝ] M.energyData ht s r where
  toFun w := ⟨M.propagate ht w.2.1,(M.propagate_spec ht w.2.1).inAction ht w.2.1,
    (M.propagate_spec ht w.2.1).inAction ht w.2.2⟩
  invFun u := ⟨M.extract ht u.2.1,(M.extract_spec ht u.2.1).inH ht u.2.1,
    (M.extract_spec ht u.2.1).inH ht u.2.2⟩
  left_inv w := Subtype.ext (M.extract_propagate ht w.2.1)
  right_inv u := Subtype.ext (M.propagate_extract ht u.2.1)
  map_add' w v := Subtype.ext ((M.propagate_spec ht (w+v).2.1).unique_data
    ((M.propagate_spec ht w.2.1).add (M.propagate_spec ht v.2.1)))
  map_smul' a w := Subtype.ext ((M.propagate_spec ht (a • w).2.1).unique_data
    ((M.propagate_spec ht w.2.1).smul a))

theorem exactIso_spec (ht : 0 ≤ t) (s r : ℝ) (w : energyAmplitudes d s r) :
    M.Spectral t w.val (M.exactIso ht s r w).val := M.propagate_spec ht w.2.1

theorem exactIso_bounds (ht : 0 ≤ t) (s r : ℝ) (w : energyAmplitudes d s r) :
    M.action s r t (M.exactIso ht s r w).val ≤ Real.sqrt M.energyBound * hNorm s r w.val ∧
    hNorm s r w.val ≤ Real.sqrt M.energyBound * M.action s r t (M.exactIso ht s r w).val :=
  ⟨(M.exactIso_spec ht s r w).action_le ht w.2.2,
   (M.exactIso_spec ht s r w).hNorm_le ht (M.exactIso ht s r w).2.2⟩

end Model
end FLRW
