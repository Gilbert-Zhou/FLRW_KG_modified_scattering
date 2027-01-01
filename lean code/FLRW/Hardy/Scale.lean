import FLRW.Hardy.Kernel

/-! Scaling about the left endpoint on the whole real line. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace FLRW.Hardy
variable {g H : ℝ → ℝ} {a b q β x t : ℝ}

def weight (g : ℝ → ℝ) (q β a x : ℝ) : ℝ := |g x| ^ q * (x-a) ^ (-β)

def left (g : ℝ → ℝ) (q β a b : ℝ) := (Ioo a b).indicator (weight g q β a)

lemma left_meas (hg : Measurable g) (q β a b : ℝ) : Measurable (left g q β a b) := by
  apply Measurable.indicator _ measurableSet_Ioo
  unfold weight
  fun_prop

lemma left_nn (g : ℝ → ℝ) (q β a b x : ℝ) : 0 ≤ left g q β a b x := by
  by_cases hx : x ∈ Ioo a b
  · rw [left, indicator_of_mem hx, weight]
    have := sub_pos.mpr hx.1
    positivity
  rw [left, indicator_of_notMem hx]

lemma left_int (hg : Continuous g) (hq : 0 ≤ q) (hβ : β < 1) (hab : a < b) :
    Integrable (left g q β a b) := by
  have hi := (intervalIntegral.integrableOn_Ioo_rpow_iff (sub_pos.mpr hab)).mpr
    (by linarith : -1 < -β)
  have h := (measurePreserving_add_right volume (-a)).integrable_comp_of_integrable
    ((integrable_indicator_iff measurableSet_Ioo).mpr hi)
  have he : IntegrableOn (fun x : ℝ => (x-a)^(-β)) (Ioo a b) := by
    rw [← integrable_indicator_iff measurableSet_Ioo]
    convert h using 1
    ext x
    have hh : x ∈ Ioo a b ↔ x + -a ∈ Ioo 0 (b-a) := by
      simp only [mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
    simp only [indicator,Function.comp_apply,hh,sub_eq_add_neg]
  exact (integrable_indicator_iff measurableSet_Ioo).mpr (IntegrableOn.continuousOn_mul_of_subset (cpow hg hq).continuousOn he
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self)

def stretch (H : ℝ → ℝ) (a β x t : ℝ) : ℝ := t^β * H (a+(x-a)*t)

lemma stretch_int (hi : Integrable H) (a β : ℝ) (ht : 0 < t) :
    Integrable (fun x => stretch H a β x t) := by
  have h1 := (measurePreserving_add_left volume a).integrable_comp_of_integrable hi
  have h2 := (integrable_comp_mul_right_iff _ ht.ne').mpr h1
  have h3 := (measurePreserving_add_right volume (-a)).integrable_comp_of_integrable h2
  simpa only [stretch, Function.comp_def, sub_eq_add_neg] using h3.const_mul (t^β)

lemma stretch_eq (H : ℝ → ℝ) (a β : ℝ) (ht : 0 < t) :
    (∫ x, stretch H a β x t) = t^(β-1) * ∫ y, H y := by
  unfold stretch
  rw [integral_const_mul, show (fun x : ℝ => H (a+(x-a)*t)) =
    (fun x : ℝ => (fun y : ℝ => H (a+y*t)) (x + -a)) by rfl,
    integral_add_right_eq_self (fun y : ℝ => H (a+y*t)) (-a), Measure.integral_comp_mul_right (fun y => H (a+y)),
    integral_add_left_eq_self,smul_eq_mul,abs_inv,abs_of_pos ht,rpow_sub ht,rpow_one,
    div_eq_mul_inv,mul_assoc]

end FLRW.Hardy
