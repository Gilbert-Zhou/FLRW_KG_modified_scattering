import FLRW.Hardy.Short

/-! Integrating the near-endpoint comparison over the dilation factor. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace FLRW.Hardy
variable {g H : ℝ → ℝ} {a b x t q β K r : ℝ}

lemma stretch_cost (hi : Integrable H) (hn : ∀ x, 0 ≤ H x) (a K : ℝ) (hr : 0 < r) :
    Integrable (fun t => r * H (a+r*t)) ∧
      (∫ t in Ioo K (2*K), r * H (a+r*t)) ≤ ∫ y, H y := by
  have h := ((integrable_comp_mul_left_iff _ hr.ne').mpr
    ((measurePreserving_add_left volume a).integrable_comp_of_integrable hi)).const_mul r
  refine ⟨h, (setIntegral_le_integral h
    (.of_forall fun t => mul_nonneg hr.le (hn _))).trans_eq ?_⟩
  change (∫ t, r * H (a+r*t)) = _
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun y => H (a+y)),
    integral_add_left_eq_self,smul_eq_mul,abs_inv,abs_of_pos hr,mul_inv_cancel_left₀ hr.ne']

lemma short_avg (hq : 0 < q) (hβ : 0 ≤ β) (hK : 1 ≤ K)
    (hx : a < x) (hs : 2*K*(x-a) ≤ b-a)
    (hJ : IntegrableOn (jump g q β x) (Ioo a b))
    (hT : IntegrableOn (stretch (left g q β a b) a β x) (Ioo K (2*K))) :
    K * weight g q β a x ≤ 2^q * ((2*K)^(1+β) * (∫ y in Ioo a b, jump g q β x y) +
      tailAvg (left g q β a b) a β K x) := by
  have hk := zero_lt_one.trans_le hK
  have hi := (integrable_indicator_iff measurableSet_Ioo).mpr hJ
  have hn (y : ℝ) : 0 ≤ (Ioo a b).indicator (jump g q β x) y := by
    exact indicator_nonneg (fun z _ => jump_nn g q β x z) _
  obtain ⟨ht,hc⟩ := stretch_cost hi hn a K (sub_pos.mpr hx)
  rw [integral_indicator measurableSet_Ioo] at hc
  have hh := setIntegral_mono_on (cint (continuous_const (y := weight g q β a x)))
    (((ht.integrableOn.const_mul ((2*K)^(1+β))).add hT).const_mul (2^q))
    measurableSet_Ioo (fun _ ht' => short_point g hq hβ hK hx hs ht')
  simp only [Pi.add_apply] at hh
  rw [setIntegral_const,volume_real_Ioo,show 2*K-K=K by ring,max_eq_left (by linarith : 0 ≤ K),
    smul_eq_mul,integral_const_mul,integral_add (ht.integrableOn.const_mul _) hT,
    integral_const_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hc (by positivity))
      le_rfl) (by positivity))

end FLRW.Hardy
