import FLRW.Linear.FrequencyDeriv
import FLRW.Linear.Phase

/-! Frequency-uniform remainder in the real normal form. -/
noncomputable section
open Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} (M : Model d) {t : ℝ}

def rem (t : ℝ) (ξ : Space d) : ℝ :=
  (M.shiftD t ξ - M.shift t ξ ^ 2 - M.q * (T t)⁻¹ ^ 2) / M.omega t ξ

def remConstant : ℝ :=
  (M.α / 2 + M.α^2 + (M.α / 2)^2 + |M.q|) / M.m

theorem remConstant_pos : 0 < M.remConstant := by
  have hm := M.mass
  have ha := M.α_pos
  unfold remConstant
  positivity

theorem rem_eq (ht : 0 ≤ t) (ξ : Space d) :
    M.rem t ξ = M.omegaDD t ξ / (2*M.omega t ξ^2) -
      3*M.omegaD t ξ^2 / (4*M.omega t ξ^3) - M.q / (T t^2 * M.omega t ξ) := by
  have ht' := T_pos ht
  have hw := M.omega_pos ht ξ
  rw [rem,omegaDD,omegaD]
  field_simp
  ring

theorem omegaD_bound (ht : 0 ≤ t) (ξ : Space d) :
    |M.omegaD t ξ| ≤ M.α * (T t)⁻¹ * M.omega t ξ := by
  rw [omegaD, abs_mul,abs_mul,abs_of_pos (M.omega_pos ht ξ),
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_right _ (M.omega_nonneg _ _)
  linarith [M.shift_bound ht ξ]

theorem omegaDD_bound (ht : 0 ≤ t) (ξ : Space d) :
    |M.omegaDD t ξ| ≤ (M.α + 3*M.α^2) * (T t)⁻¹ ^ 2 * M.omega t ξ := by
  rw [omegaDD,abs_mul,abs_of_pos (M.omega_pos ht ξ)]
  apply mul_le_mul_of_nonneg_right _ (M.omega_nonneg _ _)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_nonneg (by positivity : 0 ≤ 4 * M.shift t ξ ^ 2)]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (M.shift_bound ht ξ) 2
  rw [sq_abs] at hsq
  linarith [M.shiftD_bound ht ξ]

theorem rem_bound (ht : 0 ≤ t) (ξ : Space d) :
    |M.rem t ξ| ≤ M.remConstant * (T t)⁻¹ ^ 2 := by
  have hw := M.omega_pos ht ξ
  rw [rem,abs_div,abs_of_pos hw, remConstant, div_mul_eq_mul_div]
  have ha := M.α_pos
  apply div_le_div₀ (by positivity) _ M.mass (M.mass_le_omega ht ξ)
  refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  rw [abs_mul,abs_of_nonneg (sq_nonneg ((T t)⁻¹)),abs_of_nonneg (sq_nonneg (M.shift t ξ))]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (M.shift_bound ht ξ) 2
  rw [sq_abs] at hsq
  linarith [M.shiftD_bound ht ξ]

@[simp] theorem frac_neg (t : ℝ) (ξ : Space d) : M.frac t (-ξ) = M.frac t ξ := by
  simp [frac]

@[simp] theorem shift_neg (t : ℝ) (ξ : Space d) : M.shift t (-ξ) = M.shift t ξ := by
  simp [shift]

@[simp] theorem rem_neg (t : ℝ) (ξ : Space d) : M.rem t (-ξ) = M.rem t ξ := by
  simp [rem,shiftD]

theorem shift_continuousAt (ht : 0 ≤ t) (ξ : Space d) :
    ContinuousAt (fun z : ℝ × Space d => M.shift z.1 z.2) (t,ξ) := by
  have hw := M.omega_continuousAt ht ξ
  have h0 := M.omega_pos ht ξ
  have hT : ContinuousAt (fun z : ℝ × Space d => T z.1) (t,ξ) :=
    continuousAt_const.add continuousAt_fst
  exact (continuousAt_const.mul (hT.inv₀ (T_pos ht).ne')).mul
    (continuousAt_const.sub (continuousAt_const.div (hw.pow 2) (pow_ne_zero 2 h0.ne')))

theorem rem_continuousAt (ht : 0 ≤ t) (ξ : Space d) :
    ContinuousAt (fun z : ℝ × Space d => M.rem z.1 z.2) (t,ξ) := by
  have hw := M.omega_continuousAt ht ξ
  have h0 := M.omega_pos ht ξ
  have hT : ContinuousAt (fun z : ℝ × Space d => T z.1) (t,ξ) :=
    continuousAt_const.add continuousAt_fst
  have hf : ContinuousAt (fun z : ℝ × Space d => M.frac z.1 z.2) (t,ξ) :=
    continuousAt_const.sub (continuousAt_const.div (hw.pow 2) (pow_ne_zero 2 h0.ne'))
  have hi := (hT.inv₀ (T_pos ht).ne').pow 2
  have hd : ContinuousAt (fun z : ℝ × Space d => M.shiftD z.1 z.2) (t,ξ) :=
    ((continuousAt_const.mul hf).add ((continuousAt_const.mul hf).mul
      (continuousAt_const.sub hf))).mul hi
  exact ((hd.sub ((M.shift_continuousAt ht ξ).pow 2)).sub
    (continuousAt_const.mul hi)).div hw h0.ne'

end FLRW.Model
