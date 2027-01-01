import FLRW.SobolevPath
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Measurability of the unbounded closed Fourier weight on its domain. -/
noncomputable section
open MeasureTheory Set Filter
namespace FLRW
variable {d : ℕ} {s r : ℝ} {w : CField d}

def hCoord (hw : CoerciveWeight d s r) : CField d → CField d :=
  Function.extend (synthesis hw) id (fun _ => 0)

theorem hCoord_eq (hw : CoerciveWeight d s r) (h : InH s r w) :
    hCoord hw w = coord h := by
  have he : synthesis hw (coord h) = w := synthesise_coord hw h
  exact (congrArg (hCoord hw) he.symm).trans
    ((synthesis_injective hw).extend_apply id (fun _ => 0) (coord h))

theorem hCoord_ae (hw : CoerciveWeight d s r) (h : InH s r w) :
    hCoord hw w =ᵐ[volume] weighted s r w := by
  rw [hCoord_eq hw h]
  exact h.coeFn_toLp

theorem hCoord_norm (hw : CoerciveWeight d s r) (h : InH s r w) :
    ‖hCoord hw w‖ = hNorm s r w := by
  rw [hCoord_eq hw h,norm_coord]

theorem hCoord_meas (hw : CoerciveWeight d s r) {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {a : X → CField d} (ha : AEStronglyMeasurable a μ) :
    AEStronglyMeasurable (fun t => hCoord hw (a t)) μ := by
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  borelize ↥(CField d)
  have he : MeasurableEmbedding (synthesis hw) :=
    (synthesis hw).continuous.measurableEmbedding (synthesis_injective hw)
  have hm : Measurable (hCoord hw) := he.measurable_extend measurable_id measurable_const
  exact (hm.comp_aemeasurable ha.aemeasurable).aestronglyMeasurable

theorem integral_hCoord (hw : CoerciveWeight d s r)
    {a : Amplitude d} {x y : ℝ}
    (h : ∀ᵐ t ∂volume.restrict (uIoc x y), InH s r (a t))
    (hi : IntervalIntegrable (fun t => hCoord hw (a t)) volume x y) :
    (∫ t in x..y, a t) = synthesis hw (∫ t in x..y, hCoord hw (a t)) := by
  rw [← (synthesis hw).intervalIntegral_comp_comm hi]
  apply intervalIntegral.integral_congr_ae_restrict
  filter_upwards [h] with t ht
  rw [hCoord_eq hw ht,synthesis_apply,synthesise_coord]

end FLRW
