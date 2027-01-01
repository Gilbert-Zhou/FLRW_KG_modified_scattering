import FLRW.Hardy.Average

/-! The comparison uses one dilation interval, independent of a and b. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace FLRW.Hardy
variable {g : ℝ → ℝ} {a b q β K x : ℝ}

def cost (q β K : ℝ) := 2^q * (2*K)^(1+β) + K*(2*K)^β

lemma cost_pos (q β : ℝ) (hK : 0 < K) : 0 < cost q β K := by
  unfold cost
  positivity

lemma compare (hg : Continuous g) (hq : 1 ≤ q) (hβ : 0 ≤ β) (hK : 1 ≤ K)
    (hm : (∫ y in Ioo a b, g y) = 0) (hx : x ∈ Ioo a b)
    (hJ : IntegrableOn (jump g q β x) (Ioo a b))
    (hT : IntegrableOn (stretch (left g q β a b) a β x) (Ioo K (2*K))) :
    K * weight g q β a x ≤ cost q β K * (∫ y in Ioo a b, jump g q β x y) +
      2^q * tailAvg (left g q β a b) a β K x := by
  have hk := zero_lt_one.trans_le hK
  have ht := tail_nn (left_nn g q β a b) a β hk x
  have hj : 0 ≤ ∫ y in Ioo a b, jump g q β x y := integral_nonneg (jump_nn g q β x)
  unfold cost
  rcases le_total (2*K*(x-a)) (b-a) with hs | hs
  · refine (short_avg (zero_lt_one.trans_le hq) hβ hK hx.1 hs hJ hT).trans ?_
    rw [mul_add,← mul_assoc,add_mul]
    exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl
  refine (mul_le_mul_of_nonneg_left (far hg hq hβ hm hx hJ (by positivity) hs) hk.le).trans ?_
  rw [← mul_assoc,add_mul]
  exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))

lemma combined (hg : Continuous g) (hq : 1 ≤ q) (hβ : 0 ≤ β) (hb : β < 1) (hK : 1 ≤ K)
    (hab : a < b) (hm : (∫ y in Ioo a b, g y) = 0)
    (hJ : Integrable (Function.uncurry (jump g q β))
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b)))) :
    K * (∫ x, left g q β a b x) ≤
      cost q β K * (∫ x in Ioo a b, ∫ y in Ioo a b, jump g q β x y) +
      2^q * (K * (K^(β-1) * ∫ x, left g q β a b x)) := by
  have hk := zero_lt_one.trans_le hK
  have hl := left_int hg (zero_le_one.trans hq) hb hab
  obtain ⟨hT,hTi,hTc⟩ := stretch_fubini (left_meas hg.measurable q β a b) hl
    (left_nn g q β a b) a hb hk
  have hw := (integrable_indicator_iff measurableSet_Ioo).mp hl
  have hi := (hJ.integral_prod_left.const_mul (cost q β K)).add
    (hTi.integrableOn.const_mul (2^q))
  have hu := integral_mono_ae (hw.const_mul K) hi (by
    filter_upwards [hJ.prod_right_ae,ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hT]
      with x hx he ht
    exact compare hg hq hβ hK hm he hx ht)
  simp only [Pi.add_apply] at hu
  rw [integral_const_mul,integral_add (hJ.integral_prod_left.const_mul _)
    (hTi.integrableOn.const_mul _),integral_const_mul,integral_const_mul] at hu
  change K * (∫ x, (Ioo a b).indicator (weight g q β a) x) ≤ _
  rw [integral_indicator measurableSet_Ioo]
  refine hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  exact (setIntegral_le_integral hTi (.of_forall (tail_nn (left_nn g q β a b) a β hk))).trans hTc

end FLRW.Hardy
