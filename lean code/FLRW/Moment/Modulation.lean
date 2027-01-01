import FLRW.Direction.Gradient
import FLRW.Scaled.Tight

noncomputable section
open Real MeasureTheory Filter Set Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ} {u v W : CField d} {G H : Fin d → CField d}
  {w : Space d → ℂ} {x z : Space d} {a b y t : ℝ}

namespace Model
variable {s r b η δ μ r' : ℝ} {M : Model d} {U : LowConstants} {g : Amplitude d}

def osc (V : Space d → Space d) (z x : Space d) := phasor (inner ℝ (V x) z)

lemma osc_bound {V : Space d → Space d} (hV : Measurable V) (z : Space d) :
    MultBound (osc V z) 1 :=
  ⟨(phasor_cont.measurable.comp (((show Continuous (fun x : Space d => inner ℝ x z) from continuous_id.inner continuous_const)).measurable.comp hV)).aestronglyMeasurable,
    .of_forall fun _ => (phasor_norm _).le⟩

lemma increment_bound (M : Model d) (hw : Continuous w) (y : ℝ) (z : Space d) :
    MultBound (fun x => phasor (-M.phaseDifference w y z x)) 1 := by
  refine ⟨Continuous.aestronglyMeasurable ?_,.of_forall fun _ => (phasor_norm _).le⟩
  exact phasor_cont.comp ((continuous_const.mul
    ((M.phaseRate_cont.comp (hw.comp (continuous_id.add continuous_const))).sub
      (M.phaseRate_cont.comp hw))).neg)

lemma increment_limit (M : Model d) (hg : WeakGradient W G) (hw : Rep W w) (z : Space d) :
    Tendsto (fun y => (M.increment_bound hw.1 y z).act W) atTop
      (𝓝 ((osc_bound (M.gamma_measurable W G).neg z).act W)) := by
  refine tendsto_dom (f:=fun y x => phasor (-M.phaseDifference w y z x)*W x)
    (.of_forall fun y => ((M.increment_bound hw.1 y z).ae W).symm) (Lp.memLp W).norm ?_ ?_
  · filter_upwards with y
    filter_upwards with x
    rw [norm_mul,phasor_norm,one_mul]
  filter_upwards [M.phase_difference hg hw z,hw.2,(osc_bound
    (M.gamma_measurable W G).neg z).ae W] with x hx h1 h2
  rw [h2,osc,Pi.neg_apply,inner_neg_left]
  by_cases he : w x = 0
  · rw [h1] at he
    simp only [he,mul_zero]
    exact tendsto_const_nhds
  exact ((phasor_cont.tendsto _).comp (hx he).neg).mul_const _

lemma translated_limit (W : CField d) (z : Space d) :
    Tendsto (fun y : ℝ => move (y⁻¹ • z) W) atTop (𝓝 W) := by
  have he : move 0 W = W := Lp.ext (by simpa only [add_zero] using move_ae 0 W)
  have ht := ((move_continuous W).tendsto _).comp
    ((tendsto_inv_atTop_zero (𝕜:=ℝ)).smul_const z)
  simpa only [Function.comp_def,zero_smul,he] using ht

lemma translated_increment (M : Model d) (hg : WeakGradient W G) (hw : Rep W w) (z : Space d) :
    Tendsto (fun y => (M.increment_bound hw.1 y z).act (move (y⁻¹ • z) W)) atTop
      (𝓝 ((osc_bound (M.gamma_measurable W G).neg z).act W)) := by
  have h := tendsto_iff_norm_sub_tendsto_zero.mp (translated_limit W z)
  have he := tendsto_iff_norm_sub_tendsto_zero.mp (M.increment_limit hg hw z)
  have hh := h.add he
  rw [zero_add] at hh
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
    (fun _ => norm_nonneg _) (fun y => ?_) hh)
  have hn := (M.increment_bound hw.1 y z).lipschitz (move (y⁻¹ • z) W) W
  rw [one_mul] at hn
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hn le_rfl)

end Model
end FLRW
