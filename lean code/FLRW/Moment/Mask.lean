import FLRW.Moment.Pair
import FLRW.Partition.Window

noncomputable section
open Real MeasureTheory Filter Set Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ} {u v W : CField d} {G H : Fin d → CField d}
  {w : Space d → ℂ} {x z : Space d} {a b y t : ℝ}

namespace Model
variable {s r b η δ μ r' : ℝ} {M : Model d} {U : LowConstants} {g : Amplitude d}
variable {C D K L : ℝ} {V : Space d → Space d}
open scoped FourierTransform ContDiff
variable {φ : Space d → ℂ} {A B : Amplitude d}
variable {R ε : ℝ} {ξ : Space d}

def ringMask (R : ℝ) (x : Space d) :=
  Cutoff.low (R⁻¹ • x) ^ 2 * (1 - Cutoff.low ((2*R) • x) ^ 2)

lemma ringMask_even (R : ℝ) (x : Space d) : ringMask R (-x) = ringMask R x := by
  simp only [ringMask,smul_neg,Cutoff.low_even]

lemma low_sq_le (x : Space d) : Cutoff.low x ^ 2 ≤ 1 := by
  unfold Cutoff.low
  linarith [Real.sin_sq_add_cos_sq (Cutoff.phaseAngle x),sq_nonneg (cos (Cutoff.phaseAngle x))]

lemma ringMask_unit (R : ℝ) (x : Space d) : ringMask R x ∈ Icc (0:ℝ) 1 := by
  exact ⟨mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (low_sq_le _)),
    (mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (sq_nonneg _))).trans (low_sq_le _)⟩

lemma ringMask_smooth (R : ℝ) : ContDiff ℝ ∞ (@ringMask d R) := by
  have h₁ : ContDiff ℝ ∞ (fun x : Space d => R⁻¹ • x) := by fun_prop
  have h₂ : ContDiff ℝ ∞ (fun x : Space d => (2*R) • x) := by fun_prop
  exact ((Cutoff.low_smooth.comp h₁).pow 2).mul
    (contDiff_const.sub ((Cutoff.low_smooth.comp h₂).pow 2))

lemma ringMask_inner (hR : 0 < R) (hx : ‖x‖ ≤ 1/(2*R)) : ringMask R x = 0 := by
  have hh : ‖(2*R) • x‖ ≤ 5/4 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*R)]
    linarith [(le_div_iff₀ (by positivity : 0 < 2*R)).mp hx]
  simp [ringMask,Cutoff.low_one hh]

lemma ringMask_outer (hR : 0 < R) (hx : 2*R ≤ ‖x‖) : ringMask R x = 0 := by
  have hh : 7/4 ≤ ‖R⁻¹ • x‖ := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le),← div_eq_inv_mul,
      le_div_iff₀ hR]
    linarith
  simp [ringMask,Cutoff.low_zero hh]

lemma ringMask_one (hR : 0 < R) (hx : 1/R ≤ ‖x‖) (hy : ‖x‖ ≤ R) : ringMask R x = 1 := by
  have h₁ : ‖R⁻¹ • x‖ ≤ 5/4 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le),← div_eq_inv_mul,div_le_iff₀ hR]
    linarith
  have h₂ : 7/4 ≤ ‖(2*R) • x‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*R)]
    linarith [(div_le_iff₀ hR).mp hx]
  simp [ringMask,Cutoff.low_one h₁,Cutoff.low_zero h₂]

end Model
end FLRW
