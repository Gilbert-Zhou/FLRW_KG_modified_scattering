import FLRW.Linear.Graph

/-! Integrability equivalence and quantitative two-sided action estimates. -/
noncomputable section
open Real MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {t s r : ℝ} {w : CField d} {u : Data d}

theorem action_sq (_h : M.InAction s r t u) :
    M.action s r t u ^ 2 = ∫ ξ, M.actionDensity s r t u ξ :=
  Real.sq_sqrt (integral_nonneg (M.actionDensity_nonneg _ _ _ _))

theorem Spectral.inAction (h : M.Spectral t w u) (ht : 0 ≤ t) (hw : InH s r w) :
    M.InAction s r t u := by
  apply (hw.pair_integrable.const_mul M.energyBound).mono' (M.actionDensity_meas s r t u)
  filter_upwards [h.density_le ht s r] with ξ hξ
  rw [Real.norm_eq_abs,abs_of_nonneg (M.actionDensity_nonneg _ _ _ _ _)]
  exact hξ

theorem Spectral.inH (h : M.Spectral t w u) (ht : 0 ≤ t) (hu : M.InAction s r t u) :
    InH s r w := by
  apply inH_of_pair_integrable
  unfold InAction at hu
  apply (hu.const_mul M.energyBound).mono' (pairDensity_meas _ _ _)
  filter_upwards [h.pair_le ht s r] with ξ hξ
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ pairDensity s r (unpack w) ξ from
    mul_nonneg (sq_nonneg _) (quad_nonneg _))]
  exact hξ

theorem Spectral.iff_inAction (h : M.Spectral t w u) (ht : 0 ≤ t) :
    M.InAction s r t u ↔ InH s r w := ⟨h.inH ht,h.inAction ht⟩

theorem Spectral.action_le (h : M.Spectral t w u) (ht : 0 ≤ t) (hw : InH s r w) :
    M.action s r t u ≤ √M.energyBound * hNorm s r w := by
  have hu := h.inAction ht hw
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (hNorm_nonneg _ _ _))
  rw [action_sq hu,mul_pow,sq_sqrt M.energyBound_pos.le,← hw.pair_energy,← integral_const_mul]
  exact integral_mono_ae hu (hw.pair_integrable.const_mul M.energyBound) (h.density_le ht s r)

theorem Spectral.hNorm_le (h : M.Spectral t w u) (ht : 0 ≤ t) (hu : M.InAction s r t u) :
    hNorm s r w ≤ √M.energyBound * M.action s r t u := by
  have hw := h.inH ht hu
  have ha : 0 ≤ M.action s r t u := sqrt_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) ha)
  rw [mul_pow,sq_sqrt M.energyBound_pos.le,action_sq hu,← hw.pair_energy,← integral_const_mul]
  unfold InAction at hu
  exact integral_mono_ae hw.pair_integrable (hu.const_mul M.energyBound) (h.pair_le ht s r)

end FLRW.Model
