import FLRW.ParameterFacts
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Integrals from a moving lower limit to infinity. -/
noncomputable section
open MeasureTheory Set Filter Topology Real

namespace FLRW

theorem integrableOn_Tpow {a t : ℝ} (ha : a < -1) (ht : 0 ≤ t) :
    IntegrableOn (fun x => T x ^ a) (Ioi t) volume := by
  simpa only [T, add_comm (1:ℝ)] using
    integrableOn_add_rpow_Ioi_of_lt ha (show -(1:ℝ) < t by linarith)

theorem integral_Tpow {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) :
    (∫ x in Ioi t, T x ^ (-p-1)) = T t ^ (-p) / p := by
  let F := fun x => T x ^ (-p) / (-p)
  have hd (x : ℝ) (hx : x ∈ Ici t) : HasDerivAt F (T x ^ (-p-1)) x := by
    convert (hasDerivAt_Tpow (-p) (ht.trans hx)).div_const (-p) using 1
    field_simp
  have hl : Tendsto F atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hp).comp tendsto_T).div_const (-p)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (integrableOn_Tpow (by linarith) ht) hl]
  unfold F
  ring

theorem integrable_invT_sq {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun x => (T x)⁻¹ ^ 2) (Ioi t) volume := by
  have h := integrableOn_Tpow (by norm_num : -(2:ℝ) < -1) ht
  refine h.congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := t))] with x hx
  have hpos := T_pos (ht.trans (le_of_lt (show t < x from hx)))
  rw [Real.rpow_neg hpos.le,Real.rpow_two,inv_pow]

theorem integral_invT_sq {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in Ioi t, (T x)⁻¹ ^ 2) = (T t)⁻¹ := by
  have hh := integral_Tpow (by norm_num : (0:ℝ) < 1) ht
  rw [div_one, Real.rpow_neg (T_pos ht).le, Real.rpow_one] at hh
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi ?_) hh
  intro x hx
  have hpos := T_pos (ht.trans (le_of_lt (show t < x from hx)))
  dsimp only
  rw [show -(1:ℝ)-1 = -2 by norm_num, Real.rpow_neg hpos.le, Real.rpow_two,inv_pow]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem hasDerivWithinAt_tail {f : ℝ → E} (hc : ContinuousOn f (Ici 0))
    (hi : IntegrableOn f (Ioi 0) volume) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun y => ∫ x in Ioi y, f x) (-f t) (Ici 0) t := by
  let g := fun y : ℝ => f (max y 0)
  have hg : Continuous g :=
    hc.comp_continuous (continuous_id.max continuous_const) fun x => le_max_right x 0
  have he (y : ℝ) (hy : 0 ≤ y) :
      (∫ x in Ioi y, f x) = (∫ x in Ioi (0:ℝ), f x) - ∫ x in (0:ℝ)..y, g x := by
    have h := intervalIntegral.integral_Ioi_sub_Ioi hi hy
    have hg' : (∫ x in (0:ℝ)..y, g x) = ∫ x in (0:ℝ)..y, f x := by
      apply intervalIntegral.integral_congr
      intro z hz
      rw [uIcc_of_le hy] at hz
      simp [g, max_eq_left hz.1]
    rw [hg',← h]
    abel
  have hd := (hg.integral_hasStrictDerivAt 0 t).hasDerivAt.const_sub
    (∫ x in Ioi (0:ℝ), f x)
  rw [show g t = f t by simp [g,max_eq_left ht]] at hd
  exact hd.hasDerivWithinAt.congr he (he t ht)

end FLRW
