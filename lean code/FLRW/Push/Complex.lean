import FLRW.Push.Density

noncomputable section
open MeasureTheory Filter Set Topology Real
open scoped FourierTransform ENNReal
namespace FLRW

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : X → ℝ}
  {f g : X → ℝ} {h : X → ℂ} {ν : Measure ℝ}

lemma integrable_unit_test {k : ℝ → ℂ} (hi : Integrable h μ)
    (hF : Measurable F) (hk : Measurable k) (hb : ∀ t, ‖k t‖ ≤ 1) :
    Integrable (fun x => k (F x)*h x) μ := by
  refine hi.norm.mono' (((hk.comp hF).aestronglyMeasurable).mul hi.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb _)

lemma HasPushDensity.sub {u v : X → ℂ} (hu : HasPushDensity μ F u) (hv : HasPushDensity μ F v)
    (hF : Measurable F) : HasPushDensity μ F (fun x => u x-v x) := by
  obtain ⟨hi,a,ha,hu⟩ := hu
  obtain ⟨hj,b,hb,hv⟩ := hv
  refine ⟨hi.sub hj,fun t => a t-b t,ha.sub hb,?_⟩
  intro k hk hc
  simp only [mul_sub]
  rw [integral_sub (integrable_unit_test hi hF hk hc) (integrable_unit_test hj hF hk hc),
    integral_sub (integrable_unit_test (F:=fun t => t) ha measurable_id hk hc)
      (integrable_unit_test (F:=fun t => t) hb measurable_id hk hc),hu k hk hc,hv k hk hc]

lemma HasPushDensity.mul_const (hh : HasPushDensity μ F h) (c : ℂ) :
    HasPushDensity μ F (fun x => h x*c) := by
  obtain ⟨hi,a,ha,hh⟩ := hh
  refine ⟨hi.mul_const c,_,ha.mul_const c,?_⟩
  intro k hk hc
  simp only [← mul_assoc,integral_mul_const,hh k hk hc]

theorem push_real (hF : Measurable F) (hf : FibreNull μ F f) (hi : Integrable f μ) :
    HasPushDensity μ F (fun x => (f x:ℂ)) := by
  have h₁ : FibreNull μ F (fun x => |f x|+f x) :=
    hf.of_support (fun x hx => by simp [hx])
  have h₂ : FibreNull μ F (fun x => |f x|) := hf.of_support (fun x hx => by simp [hx])
  have hh := (push_positive hF h₁ (hi.abs.add hi)
    (fun x => by linarith [neg_le_abs (f x)])).sub
      (push_positive hF h₂ hi.abs (fun _ => abs_nonneg _)) hF
  simpa only [Complex.ofReal_add,add_sub_cancel_left] using hh

theorem push_complex (hF : Measurable F) (hh : FibreNull μ F h) (hi : Integrable h μ) :
    HasPushDensity μ F h := by
  have h₁ : FibreNull μ F (fun x => (h x).re) := hh.of_support (fun x hx => by simp [hx])
  have h₂ : FibreNull μ F (fun x => (h x).im) := hh.of_support (fun x hx => by simp [hx])
  have hp := (push_real hF h₁ hi.re).sub
    ((push_real hF h₂ hi.im).mul_const (-Complex.I)) hF
  simpa only [mul_neg,sub_neg_eq_add,Complex.re_add_im] using hp

end FLRW
