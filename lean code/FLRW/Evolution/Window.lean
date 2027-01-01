import FLRW.Evolution.Control
import FLRW.Evolution.Continuous
import FLRW.Evolution.Primitive

/-! A single contraction criterion for finite and half-infinite intervals. -/
noncomputable section
open Real Filter Set Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} (M : Model d)

def cropped (I : Set ℝ) (a : Amplitude d) : Amplitude d :=
  I.indicator (fun y => M.rhs y (a y))

def windowCost (I : Set ℝ) (C R : ℝ) (y : ℝ) : ℝ :=
  I.indicator M.fade y * (C * R^M.k)

structure Window (s r C R : ℝ) (I : Set ℝ) : Prop where
  ctl : M.RhsControl s r C
  rad : 0 ≤ R
  sub : I ⊆ forwardTime
  meas : MeasurableSet I
  int : IntegrableOn M.fade I
  small : (∫ t in I, M.fade t) * (C * R^M.k) ≤ 1/4

namespace Window
variable {M} {s r C R : ℝ} {I : Set ℝ} {a b : Amplitude d}
  (h : M.Window s r C R I)

include h

lemma weight : CoerciveWeight d s r :=
  coerciveWeight_of_pos (zero_lt_one.trans (h.ctl.regular.one_lt M)) r

lemma nn (y : ℝ) : 0 ≤ M.windowCost I C R y := by
  have hr := h.rad
  have hc := h.ctl.pos
  have hy := M.fade_pos y
  unfold windowCost
  by_cases he : y ∈ I
  · rw [indicator_of_mem he]; positivity
  · rw [indicator_of_notMem he,zero_mul]

lemma integrable : Integrable (M.windowCost I C R) :=
  ((integrable_indicator_iff h.meas).mpr h.int).mul_const _

lemma budget (E : Set ℝ) : (∫ y in E, M.windowCost I C R y) ≤ 1/4 := by
  refine (setIntegral_le_integral h.integrable (.of_forall h.nn)).trans ?_
  unfold windowCost
  rw [integral_mul_const,integral_indicator h.meas]
  exact h.small

lemma bound (ha : ∀ y, HBound s r (a y) R) (y : ℝ) :
    HBound s r (M.cropped I a y) (M.windowCost I C R y * R) := by
  unfold cropped windowCost
  by_cases he : y ∈ I
  · rw [indicator_of_mem he,indicator_of_mem he]
    exact h.ctl.bound (h.sub he) (ha _)
  · rw [indicator_of_notMem he,indicator_of_notMem he,zero_mul,zero_mul]
    exact ⟨inH_zero _ _,(hNorm_zero _ _).le⟩

lemma strong (hc : Continuous a) (ha : ∀ y, HBound s r (a y) R) :
    HIntegrable h.weight (M.cropped I a) volume := by
  have hf := M.rhs_continuous h.ctl.regular h.sub hc.continuousOn (fun y _ => ha y)
  exact hIntegrable_of_bound _ ((aestronglyMeasurable_indicator_iff h.meas).mpr
    (hf.aestronglyMeasurable h.meas)) (h.integrable.mul_const R) (.of_forall (h.bound ha))

lemma integral (hc : Continuous a) (ha : ∀ y, HBound s r (a y) R) (E : Set ℝ) :
    HBound s r (∫ y in E, M.cropped I a y) (1/4 * R) := by
  refine (((h.strong hc ha).restrict E).bound (h.integrable.mul_const R).integrableOn
    (.of_forall (h.bound ha))).mono ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (h.budget E) h.rad

lemma diff (ha : ∀ y, HBound s r (a y) R) (hb : ∀ y, HBound s r (b y) R) (y : ℝ) :
    ‖M.cropped I a y-M.cropped I b y‖ ≤ M.windowCost I C R y * ‖a y-b y‖ := by
  unfold cropped windowCost
  by_cases he : y ∈ I
  · simp only [indicator_of_mem he]
    exact h.ctl.lip (h.sub he) (ha _) (hb _)
  · simp only [indicator_of_notMem he,sub_zero,norm_zero,zero_mul,le_refl]

end Window
end FLRW.Model
