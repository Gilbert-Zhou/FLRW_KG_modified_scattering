import FLRW.Linear.ErrorTransfer

/-! Lemma 2.1, the linear error estimates with the original endpoints (and log weights). -/
noncomputable section
open Real MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {t b r a : ℝ} {w : CField d} {u : Data d}

theorem Spectral.position_estimate (h : M.Spectral t w u) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (ha' : a ≤ 2) (hw : InH (b+a) r w) :
    HBound b r (complexify (u.1 - M.C₀ t w))
      (√2 * M.posConstant * T t ^ (-M.ν * a) * hNorm (b+a) r w) := by
  apply hBound_of_symbol (M := M) ht hw M.posConstant_nonneg (M.posError t)
    (fun ξ => M.posError_bound ht ξ ha ha') (ampPair w) (Filter.Eventually.of_forall fun _ => rfl)
  filter_upwards [quad_amp_complexify (u.1 - M.C₀ t w),h.position_error ht] with ξ h1 h2
  rw [h1,h2]
  exact sq_fst_le_quad _

theorem Spectral.velocity_estimate (h : M.Spectral t w u) (ht : 0 ≤ t)
    (ha : 1/2 ≤ a) (ha' : a ≤ 2) (hw : InH (b+a) r w) :
    HBound b r (complexify (u.2 - M.D₀ t w))
      (√2 * M.velConstant * T t ^ (-M.ν * a) * hNorm (b+a) r w) := by
  apply hBound_of_symbol (M := M) ht hw M.velConstant_nonneg (M.velError t)
    (fun ξ => M.velError_bound ht ξ ha ha') (ampPair w) (Filter.Eventually.of_forall fun _ => rfl)
  filter_upwards [quad_amp_complexify (u.2 - M.D₀ t w),h.velocity_error ht] with ξ h1 h2
  rw [h1,h2]
  exact sq_snd_le_quad _

theorem Spectral.force_estimate {F : RField d} (h : M.Spectral t w (0,F)) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (ha' : a ≤ 2) (hF : InH (b+a) r (complexify F)) :
    HBound b r (w - M.G₀ t F)
      (√2 * M.forceConstant * T t ^ (-M.ν * a) * hNorm (b+a) r (complexify F)) := by
  apply hBound_of_symbol (M := M) ht hF M.forceConstant_nonneg (M.forceError t)
    (fun ξ => M.forceError_bound ht ξ ha ha') (freqPair (0,F)) (quad_force F)
  filter_upwards [h.force_error ht] with ξ h1
  exact le_of_eq (congrArg quad h1)

end FLRW.Model
