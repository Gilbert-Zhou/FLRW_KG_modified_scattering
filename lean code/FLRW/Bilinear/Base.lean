import FLRW.Taylor.Orders

/-! The directional second term in the manuscript (eq:second). All derivatives
of the coefficient and both slots of the bilinear operator are real. -/
noncomputable section
open Real MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace FLRW.Bilinear
open Taylor
variable {d : ℕ} {i : Fin d} {f g b : Space d → ℂ} {u : CField d}
  {x : Space d} {z S ρ e K A B D I L a p : ℝ} {v w j k : ℂ}
  {T : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℂ}

def DerivativeBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℂ → E) (e K : ℝ) : Prop :=
  ∀ v, 0 < ‖v‖ → ‖v‖ ≤ 1 → ‖fderiv ℝ T v‖ ≤ K*‖v‖^(e-2)

structure Bounds (T : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (e K : ℝ) : Prop where
  nonneg : 0 ≤ K
  exponent : e ∈ Icc (0:ℝ) 1
  zero : T 0 = 0
  val_bound : ∀ v, 0 < ‖v‖ → ‖v‖ ≤ 1 → ‖T v‖ ≤ K*‖v‖^(e-1)
  smooth : ∀ v, 0 < ‖v‖ → ‖v‖ ≤ 1 → DifferentiableAt ℝ T v
  derivative : DerivativeBound T e K

def term (T : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (f g : Space d → ℂ) (x : Space d) :=
  T (f x) (g x) (g x)

def size (e A B : ℝ) := A^(e-1)*B^2
def speed (A B D : ℝ) := max (B/A) (D/B)
def budget (e A B D z : ℝ) := size e A B * min 1 (|z| * speed A B D)

lemma size_nn (e : ℝ) (ha : 0 ≤ A) (B : ℝ) : 0 ≤ size e A B := by unfold size; positivity
lemma speed_nn (ha : 0 ≤ A) (hb : 0 ≤ B) (D : ℝ) : 0 ≤ speed A B D :=
  (div_nonneg hb ha).trans (le_max_left _ _)

lemma budget_nn (e : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) (D z : ℝ) : 0 ≤ budget e A B D z :=
  mul_nonneg (size_nn _ ha _) (le_min zero_le_one (mul_nonneg (abs_nonneg _) (speed_nn ha hb D)))

lemma le_apply (P : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (j k : ℂ) :
    ‖P j k‖ ≤ ‖P‖*‖j‖*‖k‖ :=
  ((P j).le_opNorm k).trans (mul_le_mul_of_nonneg_right (P.le_opNorm j) (norm_nonneg _))

lemma Bounds.smaller (h : Bounds T e K) (ha : 0 < A) (hv : A ≤ ‖v‖) (h₁ : ‖v‖ ≤ 1) :
    ‖T v‖ ≤ K*A^(e-1) :=
  (h.val_bound v (ha.trans_le hv) h₁).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos ha hv (sub_nonpos.mpr h.exponent.2)) h.nonneg)

lemma Bounds.diagonal (h : Bounds T e K) (hw : ‖w‖ ≤ 1) (j : ℂ) :
    ‖T w j j‖ ≤ K*size e ‖w‖ ‖j‖ := by
  by_cases hz : w = 0
  · rw [hz,h.zero,zero_apply,zero_apply,norm_zero]
    exact mul_nonneg h.nonneg (size_nn _ le_rfl _)
  refine (le_apply _ _ _).trans ?_
  rw [size,sq,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (h.val_bound _ (norm_pos_iff.mpr hz) hw) (norm_nonneg _)) (norm_nonneg _)

end FLRW.Bilinear
