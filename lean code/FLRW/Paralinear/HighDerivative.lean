import FLRW.Paralinear.Assemble
import FLRW.Analysis.HIntegral
import FLRW.Average.Bounds

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
open Taylor
variable {d : ℕ} {C L H τ θ b γ : ℝ} {u v : CField d}

variable {S r a t : ℝ} {F G : ℝ → CField d}

lemma hBound_integral_const (hw : CoerciveWeight d S r) (h : a ≤ t)
    (hc : Continuous G) (hb : ∀ x ∈ Icc a t, HBound S r (G x) C) :
    HBound S r (∫ x in a..t, G x) ((t-a)*C) := by
  rw [intervalIntegral.integral_of_le h]
  have hi : IntegrableOn (fun _ => C) (Ioc a t) := (continuous_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have he := integral_hBound hw hc.aestronglyMeasurable hi
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => hb x (Ioc_subset_Icc_self hx))
  rw [setIntegral_const,Real.volume_real_Ioc,smul_eq_mul,max_eq_left (sub_nonneg.mpr h)] at he
  exact he

theorem hBound_of_deriv (hw : CoerciveWeight d S r) (hd : ∀ x, HasDerivAt F (G x) x)
    (hc : Continuous G) (hb : ∀ x, |x| ≤ |t| → HBound S r (G x) C) :
    HBound S r (F t-F 0) (|t| * C) := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hc.intervalIntegrable 0 t)]
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]
    simpa only [sub_zero] using hBound_integral_const hw h hc (fun x hx =>
      hb x (by rw [abs_of_nonneg h,abs_of_nonneg hx.1]; exact hx.2))
  · rw [intervalIntegral.integral_symm,abs_of_nonpos h]
    simpa only [zero_sub] using (hBound_integral_const hw h hc (fun x hx =>
      hb x (by rw [abs_of_nonpos h,abs_of_nonpos hx.2]; exact neg_le_neg hx.1))).neg

end FLRW
