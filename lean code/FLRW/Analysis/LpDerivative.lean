import FLRW.Analysis.Dominated
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Strong differentiation of L²-valued curves from scalar difference quotients.
The exceptional spatial set may depend on the time increment. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace FLRW
variable {d : ℕ} {t : ℝ} {a : Amplitude d} {v : CField d} {f : ℝ → Space d → ℂ}
  {g : Space d → ℝ}

lemma lp_deriv (he : ∀ y, (a y : Space d → ℂ) =ᵐ[volume] f y)
    (hd : ∀ᵐ x ∂volume, HasDerivAt (fun y => f y x) (v x) t)
    (hg : MemLp g 2 volume)
    (hb : ∀ᶠ y in 𝓝[≠] t, ∀ᵐ x ∂volume, ‖f y x-f t x‖ ≤ |y-t| * g x) :
    HasDerivAt a v t := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine tendsto_dom (f := fun y x => slope (fun z => f z x) t y) ?_ hg ?_ ?_
  · filter_upwards with y
    filter_upwards [he y,he t,Lp.coeFn_sub (a y) (a t),
      Lp.coeFn_smul (y-t)⁻¹ (a y-a t)] with x h1 h2 h3 h4
    simp only [slope_def_module,h4,h3,Pi.smul_apply,Pi.sub_apply,h1,h2]
  · filter_upwards [hb,self_mem_nhdsWithin] with y hy hy'
    have hn : y-t ≠ 0 := sub_ne_zero.mpr hy'
    filter_upwards [hy] with x hx
    rw [slope_def_module,norm_smul,norm_inv,Real.norm_eq_abs]
    exact (inv_mul_le_iff₀ (abs_pos.mpr hn)).mpr hx
  · exact hd.mono fun _ hx => hasDerivAt_iff_tendsto_slope.mp hx

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {z : ℝ → E} {w : E}
  {U V : ℝ → F} {D : F} {C : ℝ}

lemma tangent_transfer (hz : HasDerivAt z w t) (hv : HasDerivAt V D t)
    (he : U t = V t)
    (hb : ∀ᶠ y in 𝓝 t, ‖U y - V y‖ ≤ C * ‖z y - (z t + (y-t) • w)‖) :
    HasDerivAt U D t := by
  rw [hasDerivAt_iff_tendsto_slope] at hz hv ⊢
  have hh := (tendsto_iff_norm_sub_tendsto_zero.mp hz).const_mul C
  rw [mul_zero] at hh
  have h0 : Tendsto (fun y => slope U t y-slope V t y) (𝓝[≠] t) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hh
    filter_upwards [hb.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hy'
    have hn : y-t ≠ 0 := sub_ne_zero.mpr hy'
    have heq : slope z t y - w = (y-t)⁻¹ • (z y - (z t + (y-t) • w)) := by
      rw [slope_def_module,← sub_sub,smul_sub _ (z y-z t),inv_smul_smul₀ hn]
    change ‖slope U t y-slope V t y‖ ≤ C*‖slope z t y-w‖
    rw [heq,slope_def_module,slope_def_module,he,← smul_sub,sub_sub_sub_cancel_right,
      norm_smul,norm_smul,mul_left_comm C]
    exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  simpa only [sub_add_cancel,zero_add] using h0.add hv

end
end FLRW
