import FLRW.Periodic.Uniform

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
open Taylor
variable {d : ℕ} {A B C L t : ℝ} {W : CField d}

open Metric

theorem df_slope (hW : Bounded W) {F G H : ℂ → Der}
    (hf : Continuous F) (hg : Continuous G) (hh : Continuous H)
    (hc : 0 ≤ C) (hb : ∀ z ∈ closedBall (0:ℂ) (supNorm W), ‖F z-G z-t • H z‖ ≤ C) :
    ‖df F W-df G W-t • df H W‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro v
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [df_ae hf hW v,df_ae hg hW v,df_ae hh hW v,hW.ae_le,
    Lp.coeFn_sub (df F W v) (df G W v),Lp.coeFn_smul t (df H W v),
    Lp.coeFn_sub (df F W v-df G W v) (t • df H W v)] with x h1 h2 h3 hx h4 h5 h6
  simp only [h6,h5,h4,Pi.sub_apply,Pi.smul_apply,h1,h2,h3]
  exact (F (W x)-G (W x)-t • H (W x)).le_of_opNorm_le (hb _ (by simpa using hx)) _

theorem df_deriv (hW : Bounded W) {F G : ℝ → ℂ → Der}
    (hf : ∀ x, Continuous (F x)) (hg : Continuous (Function.uncurry G))
    (hd : ∀ x z, HasDerivAt (fun y => F y z) (G x z) x) (t : ℝ) :
    HasDerivAt (fun y => df (F y) W) (df (G t) W) t := by
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε he
  filter_upwards [uniform_deriv (isCompact_closedBall (0:ℂ) (supNorm W)) t hg hd he] with y hy
  have hh : Continuous (G t) := hg.comp (continuous_const.prodMk continuous_id)
  exact df_slope hW (hf _) (hf _) hh (by positivity) hy

end FLRW
