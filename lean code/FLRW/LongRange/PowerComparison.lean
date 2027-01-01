import FLRW.LongRange.AC
import FLRW.Rescaling

/-! Two scalar comparisons for (4.2), by integrating factors.
The derivative in each case is evaluated only almost everywhere. -/
noncomputable section
open Set Filter Topology MeasureTheory Real
namespace FLRW
variable {f g : ℝ → ℝ} {a c b x y : ℝ}

theorem timePower_decay (hb : 0 < b) :
    Tendsto (fun y => T y ^ (-b)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hb).comp tendsto_T

theorem timePower_smooth (b : ℝ) : ContDiffOn ℝ 1 (fun t => T t ^ b) forwardTime :=
  (show ContDiff ℝ 1 T by unfold T; fun_prop).contDiffOn.rpow_const_of_ne
    (fun _ ht => (T_pos ht).ne')

theorem eventually_ac_mono (hf : ACForward f)
    (hd : ∀ᵐ t : ℝ, 0 < t → HasDerivAt f (g t) t)
    (hg : ∀ᶠ t in atTop, 0 ≤ g t) :
    ∃ x : ℝ, 0 ≤ x ∧ MonotoneOn f (Ici x) := by
  obtain ⟨x,hx⟩ := eventually_atTop.1 (hg.and (eventually_ge_atTop (0:ℝ)))
  refine ⟨x,(hx x le_rfl).2,?_⟩
  intro u hu v _ huv
  have h0 := (hx u hu).2
  apply ac_le huv (hf.between h0 huv)
  filter_upwards [hd] with t ht h
  exact ⟨_,ht (h0.trans_lt h.1),(hx t (le_trans hu h.1.le)).1⟩

theorem upper_from_infinity (hb : 0 < b) (hf : ACForward f)
    (hd : ∀ᵐ t : ℝ, 0 < t → HasDerivAt f (g t) t) (h0 : Tendsto f atTop (𝓝 0))
    (h : ∀ᶠ t in atTop, -(c * T t ^ (-b)) ≤ T t * g t) :
    ∀ᶠ t in atTop, f t ≤ c / b * T t ^ (-b) := by
  let F := fun t => f t - c / b * T t ^ (-b)
  have hF : ACForward F :=
    hf.sub (ac_of_smooth (contDiffOn_const.mul (timePower_smooth (-b))))
  let G := fun t => g t - c / b * (T t ^ (-b) * (-b / T t))
  have hdF : ∀ᵐ t : ℝ, 0 < t → HasDerivAt F (G t) t := by
    filter_upwards [hd] with t ht hpos
    exact (ht hpos).sub ((hasDerivAt_weight (-b) hpos.le).const_mul _)
  have hg : ∀ᶠ t in atTop, 0 ≤ G t := by
    filter_upwards [h,eventually_ge_atTop (0:ℝ)] with t ht hpos
    have hT := T_pos hpos
    rw [show G t = (T t * g t + c * T t ^ (-b)) / T t by
      unfold G; field_simp; ring]
    exact div_nonneg (by linarith) hT.le
  obtain ⟨x,_,hm⟩ := eventually_ac_mono hF hdF hg
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hh := h0.sub ((timePower_decay hb).const_mul (c / b))
    rw [mul_zero,sub_zero] at hh
    exact hh
  filter_upwards [eventually_ge_atTop x] with t ht
  apply sub_nonpos.mp
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop t] with z hz
  exact hm ht (ht.trans hz) hz

def lowerMultiplier (a b c t : ℝ) := T t^a * exp (-(c/b)*T t^(-b))

theorem lowerMultiplier_smooth (a b c : ℝ) :
    ContDiffOn ℝ 1 (lowerMultiplier a b c) forwardTime := by
  unfold lowerMultiplier
  exact (timePower_smooth a).mul (contDiffOn_const.mul (timePower_smooth (-b))).exp

theorem lowerMultiplier_deriv (hb : 0 < b) (ht : 0 ≤ x) (a c : ℝ) :
    HasDerivAt (lowerMultiplier a b c)
      (lowerMultiplier a b c x * ((a + c * T x ^ (-b)) / T x)) x := by
  have h := (hasDerivAt_weight a ht).mul (((hasDerivAt_weight (-b) ht).const_mul (-(c/b))).exp)
  have hT := T_pos ht
  convert h using 1 <;> first | rfl | (unfold lowerMultiplier; field_simp)

theorem lower_from_rate (hb : 0 < b) (hc : 0 ≤ c) (hf : ACForward f)
    (hd : ∀ᵐ t : ℝ, 0 < t → HasDerivAt f (g t) t)
    (hpos : ∀ᶠ t in atTop, 0 < f t)
    (h : ∀ᶠ t in atTop, 0 ≤ T t * g t + (a + c * T t ^ (-b)) * f t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, C * T t ^ (-a) ≤ f t := by
  let L := lowerMultiplier a b c
  let F := fun t => L t * f t
  let G := fun t => L t * ((a + c * T t ^ (-b)) / T t) * f t + L t * g t
  have hF : ACForward F := (ac_of_smooth (lowerMultiplier_smooth a b c)).mul hf
  have hdF : ∀ᵐ t : ℝ, 0 < t → HasDerivAt F (G t) t := by
    filter_upwards [hd] with t ht hpos
    exact (lowerMultiplier_deriv hb hpos.le a c).mul (ht hpos)
  have hg : ∀ᶠ t in atTop, 0 ≤ G t := by
    filter_upwards [h,eventually_ge_atTop (0:ℝ)] with t ht ht'
    have hT := T_pos ht'
    have hL : 0 < L t := mul_pos (rpow_pos_of_pos hT _) (exp_pos _)
    have he : G t = L t / T t * (T t * g t + (a + c * T t ^ (-b)) * f t) := by
      unfold G
      field_simp
      ring
    rw [he]
    exact mul_nonneg (div_pos hL hT).le ht
  obtain ⟨x,hx,hm⟩ := eventually_ac_mono hF hdF hg
  obtain ⟨y,hy,hxy⟩ := (hpos.and (eventually_ge_atTop x)).exists
  refine ⟨F y, mul_pos (mul_pos (rpow_pos_of_pos (T_pos (hx.trans hxy)) _) (exp_pos _)) hy,?_⟩
  filter_upwards [hpos,eventually_ge_atTop y] with t ht hy'
  have hT := T_pos (hx.trans (hxy.trans hy'))
  rw [rpow_neg hT.le,← div_eq_mul_inv,div_le_iff₀' (rpow_pos_of_pos hT _)]
  refine (hm hxy (hxy.trans hy') hy').trans (mul_le_mul_of_nonneg_right ?_ ht.le)
  exact mul_le_of_le_one_right (rpow_nonneg hT.le _) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hc hb.le)) (rpow_nonneg hT.le _)))

end FLRW
