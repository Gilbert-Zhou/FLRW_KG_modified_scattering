import FLRW.LongRange.Periodic
import FLRW.LongRange.LateBound

/-! A positive mean would force at least logarithmic divergence, including
at the endpoint β = 1. There is no integrability assumption on the o(1) term. -/
noncomputable section
open Filter Topology Set Real
namespace FLRW
variable {f g P : ℝ → ℝ} {L b c : ℝ}

theorem LateBound.weighted_nonpos (hf : LateBound f) (hb : b ≤ 1)
    (hd : ∀ᶠ t in atTop, HasDerivAt f (g t) t)
    (hl : Tendsto (fun t => T t ^ b * g t) atTop (𝓝 c)) : c ≤ 0 := by
  by_contra! hc
  apply hf.no_log (g := g) (half_pos hc)
  filter_upwards [eventually_ge_atTop (0:ℝ),hd,hl.eventually (lt_mem_nhds (half_lt_self hc))]
    with t ht hdt h
  have hT := T_pos ht
  refine ⟨hdt,?_⟩
  have h1 : (T t)⁻¹ ≤ T t ^ (-b) := by
    rw [rpow_neg hT.le]
    exact (inv_le_inv₀ hT (rpow_pos_of_pos hT b)).mpr
      ((rpow_le_rpow_of_exponent_le (one_le_T ht) hb).trans_eq (rpow_one _))
  refine (mul_le_mul_of_nonneg_left h1 (half_pos hc).le).trans ?_
  have h2 := mul_le_mul_of_nonneg_right (le_of_lt h) (rpow_nonneg hT.le (-b))
  change c/2 * T t ^ (-b) ≤ T t ^ b * g t * T t ^ (-b) at h2
  rwa [mul_right_comm,← rpow_add hT,add_neg_cancel,rpow_zero,one_mul] at h2

theorem LateBound.weighted_zero (hf : LateBound f) (hb : b ≤ 1)
    (hd : ∀ᶠ t in atTop, HasDerivAt f (g t) t)
    (hl : Tendsto (fun t => T t ^ b * g t) atTop (𝓝 c)) : c = 0 := by
  apply le_antisymm (hf.weighted_nonpos hb hd hl)
  apply neg_nonpos.mp
  exact hf.neg.weighted_nonpos (g := fun t => -g t) hb
    (hd.mono fun _ h => h.neg) (by simpa only [mul_neg] using hl.neg)

theorem periodicWeightedMean (hL : 0 < L) (hP : Continuous P) (hp : Function.Periodic P L)
    (hb : 0 < b) (hb' : b ≤ 1) (hf : LateBound f)
    (hd : ∀ᶠ t in atTop, HasDerivAt f (g t) t)
    (he : Tendsto (fun t => T t ^ b * g t - P t) atTop (𝓝 0)) :
    (∫ t in (0:ℝ)..L, P t) = 0 := by
  let K := oscillatoryPrimitive L P
  let A := periodMean L P
  let W := fun t => T t ^ (-b)
  let D := fun t => g t - (W t * (-b / T t) * K t + W t * (P t - A))
  obtain ⟨C,hC⟩ := primitive_bound hL hP hp
  have hK : LateBound K := LateBound.of_le hC
  have hF := hf.sub (LateBound.of_zero (hK.zero_mul (timePower_decay hb)))
  have hd' : ∀ᶠ t in atTop, HasDerivAt (fun t => f t - W t * K t) (D t) t := by
    filter_upwards [eventually_ge_atTop (0:ℝ),hd] with t ht h
    exact h.sub ((hasDerivAt_weight (-b) ht).mul (primitive_derivative hP L t))
  have hlim : Tendsto (fun t => T t ^ b * D t) atTop (𝓝 A) := by
    have hi := (tendsto_T.inv_tendsto_atTop).const_mul b
    rw [mul_zero] at hi
    have h0 := hK.zero_mul hi
    have hl := (he.add h0).add_const A
    rw [add_zero,zero_add] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have hwt : T t ^ b * W t = 1 := by
      rw [show W t = T t ^ (-b) from rfl,← rpow_add (T_pos ht),add_neg_cancel,rpow_zero]
    unfold D
    simp only [div_eq_mul_inv, Pi.inv_apply]
    linear_combination (P t - A - b * (T t)⁻¹ * K t) * hwt
  have hA := hF.weighted_zero hb' hd' hlim
  unfold A periodMean at hA
  rw [smul_eq_mul] at hA
  exact (mul_eq_zero.mp hA).resolve_left (inv_ne_zero hL.ne')

end FLRW
