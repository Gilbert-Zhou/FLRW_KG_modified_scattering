import FLRW.Hardy.Extended

/-! Reflection swaps the two endpoint weights and preserves the double integral. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Hardy
variable {g : ℝ → ℝ} {a b q β : ℝ}

lemma reflect {F : ℝ → ℝ≥0∞} (hm : Measurable F) (a b : ℝ) :
    (∫⁻ x in Ioo (-b) (-a), F (-x)) = ∫⁻ x in Ioo a b, F x := by
  have he : Neg.neg ⁻¹' (Ioo a b) = Ioo (-b) (-a) := by
    ext x
    simp only [mem_preimage,mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  rw [← he]
  exact (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage measurableSet_Ioo hm

lemma energy_neg (hg : Measurable g) (q β a b : ℝ) :
    energy (fun t => g (-t)) q β (-b) (-a) = energy g q β a b := by
  have hj : Measurable (fun x => ∫⁻ y in Ioo a b, ENNReal.ofReal (jump g q β x y)) :=
    Measurable.lintegral_prod_right (f := fun x y => ENNReal.ofReal (jump g q β x y))
      (jump_meas hg q β).ennreal_ofReal
  unfold energy
  rw [← reflect hj a b]
  refine lintegral_congr fun x => ?_
  have hh : Measurable (fun y => ENNReal.ofReal (jump g q β (-x) y)) := by
    unfold jump
    fun_prop
  rw [← reflect hh a b]
  refine lintegral_congr fun y => ?_
  simp only [jump,neg_sub_neg,abs_sub_comm y x]

lemma right_extended (hg : Continuous g) (hq : 1 ≤ q) (hβ : 0 ≤ β) (hb : β < 1)
    (hab : a < b) (hm : (∫ y in Ioo a b, g y) = 0) :
    (∫⁻ x in Ioo a b, ENNReal.ofReal (|g x|^q * (b-x)^(-β))) ≤
      ENNReal.ofReal (leftCost q β) * energy g q β a b := by
  have he : (∫ y in Ioo (-b) (-a), g (-y)) = 0 := by
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (neg_le_neg hab.le),
      intervalIntegral.integral_comp_neg,neg_neg,neg_neg,
      intervalIntegral.integral_of_le hab.le,integral_Ioc_eq_integral_Ioo,hm]
  have hh : Measurable (fun x => ENNReal.ofReal (|g x|^q * (b-x)^(-β))) := by fun_prop
  have ht := left_extended (g := fun t => g (-t)) (hg.comp continuous_neg) hq hβ hb
    (neg_lt_neg hab) he
  rw [energy_neg hg.measurable] at ht
  rw [← reflect hh a b]
  simpa only [weight,sub_neg_eq_add,add_comm b] using ht

end FLRW.Hardy
