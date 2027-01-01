import FLRW.LongRange.EnergyTrace
import FLRW.LongRange.PowerComparison

/-! Simultaneous control of the energy and the scaled derivative. -/
noncomputable section
open Real MeasureTheory Filter Set Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {t : ℝ} {D : Data d} {G : Fin d → CField d}

def relativeError (M : Model d) (t e : ℝ) :=
  M.correctionFactor * (T t)⁻¹ ^ 2 + M.potentialRatio e

theorem relative_nonneg (hp : M.p ≤ M.pc) (t : ℝ) {e : ℝ} (he : 0 ≤ e) :
    0 ≤ M.relativeError t e :=
  add_nonneg (mul_nonneg M.correctionFactor_nonneg (sq_nonneg _))
    (mul_nonneg (potentialFactor_nonneg hp) (rpow_nonneg he _))

theorem perturbations (hp : M.p ≤ M.pc) (ht : 0 ≤ t) (hg : WeakGradient (complexify D.1) G) :
    |M.energyCorrection t D| + |M.energyPotential t D| ≤
      M.relativeError t (M.E₀ t D (gradNorm G)) * M.E₀ t D (gradNorm G) := by
  rw [relativeError,add_mul]
  exact add_le_add (M.energyCorrection_bound ht D _) (energyPotential_bound hp ht hg)

theorem energy_relative (hp : M.p ≤ M.pc) (ht : 0 ≤ t) (hg : WeakGradient (complexify D.1) G) :
    |M.energy t D (gradNorm G) - M.E₀ t D (gradNorm G)| ≤
      M.relativeError t (M.E₀ t D (gradNorm G)) * M.E₀ t D (gradNorm G) := by
  refine le_trans ?_ (perturbations hp ht hg)
  change |M.E₀ _ _ _ + M.energyCorrection _ _ - M.energyPotential _ _ - _| ≤ _
  rw [sub_right_comm,add_sub_cancel_left]
  exact abs_sub _ _

theorem rate_lower (hp : M.p ≤ M.pc) (ht : 0 ≤ t) (hg : WeakGradient (complexify D.1) G) :
    -M.α * (M.speedSq t * gradNorm G^2) - (2+M.β) *
      (M.relativeError t (M.E₀ t D (gradNorm G)) * M.E₀ t D (gradNorm G)) ≤
      T t * M.energyRate t D (gradNorm G) := by
  have h := mul_le_mul_of_nonneg_left (perturbations hp ht hg)
    (by linarith [M.β_pos] : 0 ≤ 2+M.β)
  have h1 := le_abs_self (M.energyCorrection t D)
  have h2 := mul_le_mul_of_nonneg_left (neg_le_abs (M.energyPotential t D)) M.β_pos.le
  rw [M.energyRate_scaled ht]
  linarith only [h,h1,h2,abs_nonneg (M.energyPotential t D),
    mul_nonneg M.β_pos.le (abs_nonneg (M.energyCorrection t D))]

theorem rate_sharp (hp : M.p ≤ M.pc) (ht : 0 ≤ t) (hg : WeakGradient (complexify D.1) G) :
    let e := M.E₀ t D (gradNorm G)
    0 ≤ T t * M.energyRate t D (gradNorm G) + 2*M.α * M.energy t D (gradNorm G) +
      (2 + M.β + 2*M.α) * (M.relativeError t e * e) := by
  have h1 := mul_le_mul_of_nonneg_left (M.gradient_energy ht D (gradNorm G)) M.α_pos.le
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp (energy_relative hp ht hg)).1 M.α_pos.le
  dsimp only
  linarith only [h1,h2,rate_lower hp ht hg]

theorem relative_zero (M : Model d) {e : ℝ → ℝ} (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun t => M.relativeError t (e t)) atTop (𝓝 0) := by
  have h := ((tendsto_T.inv_tendsto_atTop.pow 2).const_mul M.correctionFactor).add
    ((M.potentialRatio_cont.tendsto 0).comp he)
  simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,potentialRatio_zero,add_zero,
    Function.comp_apply,Pi.inv_apply,relativeError] using h

end FLRW.Model
