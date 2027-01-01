import FLRW.LongRange.PairLimit
import FLRW.Linear.Limit
import FLRW.LongRange.EnergyPaths

/-! Continuity and uniform bounds in the spatial norm used in the
oscillatory pairings. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ} {q C : ℝ} {B : CField d}

theorem QBound.realPart_smul (h : QBound q B C) (c : ℂ) :
    QBound q (realPart (c • B)) (‖c‖ * C) := by
  have he : ∀ᵐ x ∂volume, ‖realPart (c • B) x‖ ≤ ‖(c • (B : Space d → ℂ)) x‖ := by
    filter_upwards [realPart_ae (c • B),Lp.coeFn_smul c B] with x h1 h2
    rw [h1,h2,Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _
  have hm := h.1.const_smul c
  refine ⟨hm.mono (Lp.aestronglyMeasurable _) he,?_⟩
  rw [← toReal_eLpNorm]
  refine (ENNReal.toReal_mono hm.ne (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) he)).trans ?_
  rw [eLpNorm_const_smul,ENNReal.toReal_mul, toReal_eNorm,toReal_eLpNorm]
  exact mul_le_mul_of_nonneg_left h.2 (norm_nonneg _)

namespace Model
variable {M : Model d} {u : Path d} {t : ℝ}

theorem EnergySolution.testBound (h : M.EnergySolution u) (hp : M.p ≤ M.pc) (ht : 0 ≤ t) :
    QBound M.testExponent (u t).1
      (sobolevFactor d 1 M.testExponent * hNorm 1 0 (complexify (u t).1)) :=
  ((show InH 1 0 (complexify (u t).1) from h.first.1 t ht).sobolev
    M.testExponent_two (by linarith [M.testExponent_loss hp])).real

theorem EnergySolution.test_continuous (h : M.EnergySolution u) (hp : M.p ≤ M.pc)
    (ψ : Probe d) : ContinuousOn (fun t => ψ.nonlinear M (u t).1) forwardTime := by
  intro t ht
  apply tendsto_sub_nhds_zero_iff.mp
  apply ψ.tendsto_difference M (v := fun _ => (u t).1)
    (Eventually.of_forall fun _ => h.testBound hp ht)
  apply QSmall.of_sobolev M.testExponent_two (s := 1)
    (by linarith [M.testExponent_loss hp]) (h.first.2 t ht)
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [map_sub]
  exact ⟨(show InH 1 0 (complexify (u y).1) from h.first.1 _ hy).sub (h.first.1 _ ht), le_rfl⟩

theorem test_free (hB : QBound M.testExponent B C) (t : ℝ) :
    QBound M.testExponent (M.C₀ t B) C := by
  simpa only [C₀,M.carrier_norm,one_mul] using hB.realPart_smul (M.carrierWave t)

theorem carrier_cont (M : Model d) : Continuous M.carrierWave := by
  unfold carrierWave
  fun_prop

theorem free_test_continuous (hB : QBound M.testExponent B C) (ψ : Probe d) :
    Continuous (fun t => ψ.nonlinear M (M.C₀ t B)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_sub_nhds_zero_iff.mp
  apply ψ.tendsto_difference M (v := fun _ => M.C₀ t B)
    (Eventually.of_forall fun _ => test_free hB t)
  have h := (((M.carrier_cont.tendsto t).sub_const (M.carrierWave t)).norm).mul_const C
  rw [sub_self,norm_zero,zero_mul] at h
  apply QSmall.of_bound h
  filter_upwards with y
  simpa only [C₀,sub_smul,map_sub] using hB.realPart_smul (M.carrierWave y - M.carrierWave t)

end Model
end FLRW
