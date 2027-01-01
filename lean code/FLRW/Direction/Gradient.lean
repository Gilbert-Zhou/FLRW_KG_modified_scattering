import FLRW.Direction.Zero

noncomputable section
open Real MeasureTheory Filter Set Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ} {u v W : CField d} {G H : Fin d → CField d}
  {w : Space d → ℂ} {x z : Space d} {a b y t : ℝ}

namespace Model
variable {s r b η δ μ r' : ℝ} {M : Model d} {U : LowConstants} {g : Amplitude d}

lemma moment_pos (hg : WeakGradient W G) (hw : Rep W w) (hne : W ≠ 0)
    (hi : MemLp (M.momentFunction W G μ) 2 volume) : 0 < M.moment W G μ := by
  refine ENNReal.toReal_pos ?_ hi.ne
  intro h0
  have h := (eLpNorm_eq_zero_iff two_ne_zero).mp h0
  apply hne
  apply M.gamma_nontrivial hg hw
  filter_upwards [h] with x hx hx'
  change ‖W x‖ * ‖M.Gamma W G x‖^μ = 0 at hx
  by_contra hne'
  exact (mul_pos (norm_pos_iff.mpr hx') (rpow_pos_of_pos (norm_pos_iff.mpr hne') μ)).ne' hx

def phaseDifference (M : Model d) (w : Space d → ℂ) (y : ℝ) (z x : Space d) : ℝ :=
  y*(M.phaseRate (w (x+y⁻¹ • z))-M.phaseRate (w x))

theorem phase_difference (M : Model d) (hg : WeakGradient W G) (hw : Rep W w)
    (z : Space d) :
    ∀ᵐ x ∂volume, w x ≠ 0 → Tendsto (fun y => M.phaseDifference w y z x) atTop
      (𝓝 (inner ℝ (M.Gamma W G x) z)) := by
  have hi : Tendsto (fun y : ℝ => y⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.mono_right (nhdsWithin_mono _ fun _ h =>
      mem_compl_singleton_iff.mpr (ne_of_gt h))
  filter_upwards [M.phaseRate_deriv hg hw z] with x hx hn
  simpa only [Function.comp_def,slope_def_module,sub_zero,inv_inv,zero_smul,add_zero,
    smul_eq_mul,phaseDifference] using (hx hn).tendsto_slope.comp hi

end Model
end FLRW
