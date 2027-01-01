import FLRW.Flow.PhaseBounds
import FLRW.ScatteringDefinitions

/-! The Core rotation on L² with the model parameters. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} (M : Model d) {L : ℝ} {u v : CField d}

theorem R_ae (t : ℝ) (u : CField d) :
    (M.R t u : Space d → ℂ) =ᵐ[volume] fun x => phase M.κ M.k t (u x) :=
  rotate_ae _ _ M.k_pos _ _

@[simp] theorem R_zero (u : CField d) : M.R 0 u = u := by
  apply Lp.ext
  filter_upwards [M.R_ae 0 u] with x hx
  rw [hx,phase_zero]

@[simp] theorem R_zero_field (t : ℝ) : M.R t 0 = 0 := by
  apply Lp.ext
  filter_upwards [M.R_ae t 0] with x hx
  simp [hx,phase]

theorem R_add (t r : ℝ) (u : CField d) : M.R t (M.R r u) = M.R (t+r) u :=
  rotate_add _ _ M.k_pos _ _ _

theorem R_norm_ae (t : ℝ) (u : CField d) :
    ∀ᵐ x ∂volume, ‖M.R t u x‖ = ‖u x‖ := by
  filter_upwards [M.R_ae t u] with x hx
  rw [hx,norm_phase]

@[simp] theorem R_norm (t : ℝ) (u : CField d) : ‖M.R t u‖ = ‖u‖ :=
  le_antisymm (Lp.norm_le_norm_of_ae_le ((M.R_norm_ae t u).mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le ((M.R_norm_ae t u).mono fun _ h => h.ge))

@[simp] theorem R_supNorm (t : ℝ) (u : CField d) : supNorm (M.R t u) = supNorm u := by
  unfold supNorm
  rw [eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    (M.R_norm_ae t u)]

@[simp] theorem R_bounded (t : ℝ) (u : CField d) : Bounded (M.R t u) ↔ Bounded u := by
  unfold Bounded
  rw [memLp_iff,memLp_iff,eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
    (Lp.aestronglyMeasurable _) (M.R_norm_ae t u)]

theorem R_lipschitz (t : ℝ) (hu : Bounded u) (hu' : supNorm u ≤ L)
    (hv : Bounded v) (hv' : supNorm v ≤ L) :
    ‖M.R t u - M.R t v‖ ≤ (1 + |M.κ| * M.k * |t| * L ^ M.k) * ‖u-v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hu.ae_le,hv.ae_le,M.R_ae t u,M.R_ae t v,
    Lp.coeFn_sub (M.R t u) (M.R t v),Lp.coeFn_sub u v] with x h₁ h₂ h₃ h₄ h₅ h₆
  simp only [h₅,h₆,Pi.sub_apply,h₃,h₄]
  exact M.phase_lipschitz t (h₁.trans hu') (h₂.trans hv')

theorem R_step (t r : ℝ) (hu : Bounded u) (hu' : supNorm u ≤ L) :
    ‖M.R t u - M.R r u‖ ≤ |M.κ| * |t-r| * L ^ M.k * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hu.ae_le,M.R_ae t u,M.R_ae r u,
    Lp.coeFn_sub (M.R t u) (M.R r u)] with x h₁ h₂ h₃ h₄
  simp only [h₄,Pi.sub_apply,h₂,h₃]
  exact (M.phase_step _ _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (norm_nonneg _) (h₁.trans hu') M.k_pos.le)
      (by positivity)) (norm_nonneg _))

theorem R_continuous (hu : Bounded u) : Continuous (fun t => M.R t u) := by
  refine continuous_iff_continuousAt.mpr fun t => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h : Continuous (fun r => |M.κ| * |r-t| * supNorm u ^ M.k * ‖u‖) := by fun_prop
  have hl := h.tendsto t
  rw [sub_self,abs_zero,mul_zero,zero_mul,zero_mul] at hl
  exact squeeze_zero (fun _ => norm_nonneg _) (fun r => M.R_step r t hu le_rfl) hl

end FLRW.Model
