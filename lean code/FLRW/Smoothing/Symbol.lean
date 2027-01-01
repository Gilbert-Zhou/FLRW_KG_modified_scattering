import FLRW.Smoothing.Mean
import FLRW.Analysis.HBound

/-! A nonnegative contraction multiplier, with the angular-frequency normalization. -/
noncomputable section
open Real MeasureTheory Filter Set Topology
namespace FLRW.Smoothing
variable {d : ℕ} {s r : ℝ} {u : CField d}

def symbol (ε : ℝ) (ξ : Space d) : ℂ := ↑(exp (-(ε^2*‖ξ‖^2)/2))

theorem symbol_cont (ε : ℝ) : Continuous (symbol (d := d) ε) := by unfold symbol; fun_prop

theorem symbol_le (ε : ℝ) (ξ : Space d) : ‖symbol ε ξ‖ ≤ 1 := by
  rw [symbol,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)

theorem symbol_bound (d : ℕ) (ε : ℝ) : MultBound (symbol (d := d) ε) 1 :=
  ⟨(symbol_cont ε).aestronglyMeasurable,.of_forall (symbol_le ε)⟩

def heat (ε : ℝ) (u : CField d) := FT.symm ((symbol_bound d ε).act (FT u))

theorem heat_ft (ε : ℝ) (u : CField d) :
    (FT (heat ε u) : Space d → ℂ) =ᵐ[volume] fun ξ => symbol ε ξ * FT u ξ := by
  rw [heat,FT.apply_symm_apply]
  exact (symbol_bound d ε).ae _

theorem heat_le (ε : ℝ) (u : CField d) :
    ∀ᵐ ξ ∂volume, ‖FT (heat ε u) ξ‖ ≤ ‖FT u ξ‖ := by
  filter_upwards [heat_ft ε u] with ξ hx
  rw [hx,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (symbol_le _ _)

theorem heat_norm (ε : ℝ) (u : CField d) : ‖heat ε u‖ ≤ ‖u‖ := by
  rw [← FT.norm_map (heat ε u),← FT.norm_map u]
  exact Lp.norm_le_norm_of_ae_le (heat_le ε u)

theorem heat_zero (u : CField d) : heat 0 u = u := by
  apply FT.injective
  apply Lp.ext
  filter_upwards [heat_ft 0 u] with ξ hx
  simp [hx,symbol]

theorem heat_cont (u : CField d) : Continuous (fun ε => heat ε u) := by
  apply continuous_iff_continuousAt.mpr
  intro ε
  have ht : ∀ᵐ ξ : Space d ∂volume, Tendsto (fun r : ℝ => symbol r ξ) (𝓝 ε) (𝓝 (symbol ε ξ)) := by
    refine .of_forall fun ξ => ?_
    have hc : Continuous (fun r : ℝ => symbol r ξ) := by unfold symbol; fun_prop
    exact hc.tendsto _
  exact (FT.symm.continuous.tendsto _).comp
    (MultBound.tendsto (symbol_bound d ε) (symbol_bound d) ht
      (tendsto_const_nhds (x := FT u)))

end FLRW.Smoothing
