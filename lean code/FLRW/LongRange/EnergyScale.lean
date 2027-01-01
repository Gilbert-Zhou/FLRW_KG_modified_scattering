import FLRW.LongRange.EnergySize

/-! Exact cancellation of the time weight. No sign condition on λ. -/
noncomputable section
open Real Set MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {t : ℝ} {D : Data d} {G : Fin d → CField d}

def scaleFactor (M : Model d) := sobolevFactor d 1 (M.p+1) * ((M.m⁻¹+1)*√2)

theorem scaleFactor_nonneg (hp : M.p ≤ M.pc) : 0 ≤ M.scaleFactor := by
  have h := M.mass
  exact mul_nonneg (sobolevFactor_nonneg (long_sobolev hp)) (by positivity)

theorem scaled_position (hp : M.p ≤ M.pc) (ht : 0 ≤ t)
    (hg : WeakGradient (complexify D.1) G) :
    QBound (M.p+1) D.1
      ((T t ^ M.α)^dimensionLoss d (M.p+1) *
       (M.scaleFactor * √(M.E₀ t D (gradNorm G)))) := by
  have hs := long_sobolev hp
  have h := (hg.sobolev (by linarith [M.power] : 2 ≤ M.p+1)
    hs (Real.rpow_pos_of_pos (T_pos ht) M.α)).real
  rw [M.speed_inv ht,norm_complexify] at h
  have hB := sobolevFactor_nonneg hs
  have hT := T_pos ht
  refine h.mono ((mul_le_mul_of_nonneg_left (M.energy_gradient_bound ht D (gradNorm G))
    (by positivity : 0 ≤ sobolevFactor d 1 (M.p+1) * (T t^M.α)^dimensionLoss d (M.p+1))).trans_eq ?_)
  unfold scaleFactor
  ring

theorem energyScale (hp : M.p ≤ M.pc) (ht : 0 ≤ t)
    (hg : WeakGradient (complexify D.1) G) :
    Integrable (fun x => |D.1 x| ^ (M.p+1)) ∧
    M.potentialIntegral D.1 / T t ^ M.β ≤
      M.scaleFactor ^ (M.p+1) * M.E₀ t D (gradNorm G) ^ (M.k/2) * M.E₀ t D (gradNorm G) := by
  have h := (scaled_position hp ht hg).integral (by linarith [M.power])
  simp only [Real.norm_eq_abs] at h
  have ht' := T_pos ht
  have hE := M.E₀_nonneg ht D (gradNorm G)
  have he : (√(M.E₀ t D (gradNorm G))) ^ (M.p+1) =
      M.E₀ t D (gradNorm G) ^ (M.k/2) * M.E₀ t D (gradNorm G) := by
    rw [sqrt_eq_rpow,← rpow_mul hE,show 1/2*(M.p+1) = M.k/2+1 by unfold k; ring,
      Real.rpow_add_of_nonneg hE (by linarith [M.k_pos]) zero_le_one,rpow_one]
  refine ⟨h.1,(div_le_iff₀' (rpow_pos_of_pos ht' _)).mpr (h.2.trans_eq ?_)⟩
  rw [Real.mul_rpow (rpow_nonneg (rpow_nonneg ht'.le _) _) (by
    have hC := scaleFactor_nonneg hp
    positivity),M.time_scale_cancel ht,
    Real.mul_rpow (scaleFactor_nonneg hp) (sqrt_nonneg _),he,mul_assoc (M.scaleFactor ^ _)]

def energyPotential (M : Model d) (t : ℝ) (D : Data d) :=
  M.lam / ((M.p+1) * T t ^ M.β) * M.potentialIntegral D.1

def energyCorrection (M : Model d) (t : ℝ) (D : Data d) :=
  M.q / (2 * T t ^ 2) * ‖D.1‖ ^ 2

def potentialFactor (M : Model d) :=
  |M.lam| / (M.p+1) * M.scaleFactor ^ (M.p+1)

def correctionFactor (M : Model d) := |M.q| / M.m^2

theorem potentialFactor_nonneg (hp : M.p ≤ M.pc) : 0 ≤ M.potentialFactor :=
  mul_nonneg (div_nonneg (abs_nonneg _) (by linarith [M.power])) (rpow_nonneg (scaleFactor_nonneg hp) _)

theorem correctionFactor_nonneg (M : Model d) : 0 ≤ M.correctionFactor :=
  div_nonneg (abs_nonneg _) (sq_nonneg _)

theorem energyPotential_bound (hp : M.p ≤ M.pc) (ht : 0 ≤ t)
    (hg : WeakGradient (complexify D.1) G) :
    |M.energyPotential t D| ≤
      M.potentialFactor * M.E₀ t D (gradNorm G) ^ (M.k/2) * M.E₀ t D (gradNorm G) := by
  have h := energyScale hp ht hg
  have hp' : 0 < M.p+1 := by linarith [M.power]
  have hN : 0 ≤ M.potentialIntegral D.1 := integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _
  have ht' := rpow_pos_of_pos (T_pos ht) M.β
  rw [energyPotential,abs_mul,abs_div,abs_of_nonneg hN,abs_of_pos (mul_pos hp' ht'),
    ← div_div,div_mul_eq_mul_div,mul_div_assoc,potentialFactor,
    mul_assoc (|M.lam| / _),mul_assoc (|M.lam| / _)]
  exact mul_le_mul_of_nonneg_left h.2 (div_nonneg (abs_nonneg _) hp'.le)

theorem energyCorrection_bound (M : Model d) (ht : 0 ≤ t) (D : Data d) (g : ℝ) :
    |M.energyCorrection t D| ≤ M.correctionFactor * (T t)⁻¹ ^ 2 * M.E₀ t D g := by
  have ht' := T_pos ht
  rw [energyCorrection,abs_mul,abs_div,abs_of_pos (by positivity : 0 < 2*T t^2),
    abs_of_nonneg (sq_nonneg ‖D.1‖)]
  refine (mul_le_mul_of_nonneg_left (M.position_energy ht D g)
    (by positivity : 0 ≤ |M.q| / (2*T t^2))).trans_eq ?_
  unfold correctionFactor
  simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow]
  ring

end FLRW.Model
