import FLRW.Analysis.HIntegral
import FLRW.Analysis.HLimits
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Primitives with an initial or terminal anchor. We extend the integrand by zero
outside the time window. All the continuity statements hold up to either endpoint. -/
noncomputable section
open Real Filter Set Topology MeasureTheory
namespace FLRW
variable {d : ℕ} {s r : ℝ} {f : Amplitude d} {u : CField d}
  {hw : CoerciveWeight d s r}

def anchored (E : Set ℝ) (u : CField d) (f : Amplitude d) (y : ℝ) :=
  u + (∫ t in Iic y, f t) - ∫ t in E, f t

theorem anchored_sub (hf : Integrable f) (E : Set ℝ) (u : CField d) (a b : ℝ) :
    anchored E u f b - anchored E u f a = ∫ t in a..b, f t := by
  rw [anchored,anchored,sub_sub_sub_cancel_right,add_sub_add_left_eq_sub,
    intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]

@[simp] theorem anchored_initial (u : CField d) (f : Amplitude d) (y : ℝ) :
    anchored (Iic y) u f y = u := by rw [anchored,add_sub_cancel_right]

theorem anchored_terminal (hf : Integrable f) (u : CField d) (y : ℝ) :
    anchored univ u f y = u - ∫ t in Ioi y, f t := by
  rw [anchored,setIntegral_univ,← intervalIntegral.integral_Iic_add_Ioi
    (b := y) hf.integrableOn hf.integrableOn]
  abel

theorem anchored_continuous (hf : Integrable f) (E : Set ℝ) (u : CField d) :
    Continuous (anchored E u f) := by
  have he : anchored E u f = fun y => (∫ t in (0:ℝ)..y, f t) + anchored E u f 0 := by
    ext1 y
    rw [← anchored_sub hf E u 0 y,sub_add_cancel]
  rw [he]
  exact (hf.continuous_primitive 0).add continuous_const

lemma HIntegrable.restrict (hf : HIntegrable hw f volume) (E : Set ℝ) :
    HIntegrable hw f (volume.restrict E) :=
  ⟨ae_restrict_of_ae hf.mem,hf.strong.integrableOn⟩

theorem anchored_strong (hf : HIntegrable hw f volume) (E : Set ℝ) (hu : InH s r u)
    (y : ℝ) : HTendsto s r (anchored E u f) (𝓝 y) (anchored E u f y) := by
  let g := fun t => hCoord hw (f t)
  let U := anchored E (coord hu) g
  have hc : Continuous U := anchored_continuous hf.strong E _
  have he (z : ℝ) : anchored E u f z = synthesis hw (U z) := by
    unfold U anchored g
    rw [map_sub,map_add,synthesis_apply,synthesis_apply,synthesis_apply,synthesise_coord,
      (hf.restrict (Iic z)).integral,(hf.restrict E).integral]
  have hi (z : ℝ) : InH s r (anchored E u f z) := he z ▸ synthesise_mem hw (U z)
  refine ⟨hi _,.of_forall hi,?_⟩
  have ht := tendsto_iff_norm_sub_tendsto_zero.mp (hc.tendsto y)
  refine ht.congr' (.of_forall fun z => ?_)
  change ‖U z-U y‖ = hNorm s r (anchored E u f z-anchored E u f y)
  rw [he,he,← map_sub,synthesis_apply,← norm_coord (synthesise_mem hw _),coord_synthesise]

end FLRW
