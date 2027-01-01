import FLRW.Flow.Uniform

noncomputable section
open Real Set MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s r t : ℝ} {D : Data d} {x : CField d}

def velocityConst (M : Model d) := √((1+M.velocityBound)*M.energyBound)

theorem Spectral.velocity (he : M.Spectral t x D) (ht : 0 ≤ t) (hx : InH s r x) :
    HBound (s-1/2) r (complexify D.2) (M.velocityConst * hNorm s r x) := by
  have hp := M.velocityBound_pos
  have hq := M.energyBound_pos
  apply hBound_of_pairDensity hx (show 0 ≤ M.velocityConst from sqrt_nonneg _)
  filter_upwards [he.density_le ht s r,quad_amp_complexify D.2] with ξ hξ hD
  change weight (s-1/2) r ξ ^ 2 * quad (ampPair (complexify D.2) ξ) ≤ _
  rw [hD,weight_sub_half,velocityConst,sq_sqrt (by positivity),mul_assoc (1+M.velocityBound)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hξ (by positivity))
  rw [M.actionDensity_eq]
  have hi := (sq_snd_le_quad (freqPair D ξ)).trans (M.quad_cost ht ξ _)
  refine (mul_le_mul_of_nonneg_left hi (div_nonneg (sq_nonneg _) (bracket_pos ξ).le)).trans_eq ?_
  have := bracket_pos ξ
  field_simp

theorem Spectral.L2_both (he : M.Spectral t x D) (ht : 0 ≤ t) (hs : 1/2 ≤ s)
    (hx : InH s 0 x) :
    ‖D.1‖ + ‖D.2‖ ≤ (√M.energyBound+M.velocityConst) * hNorm s 0 x := by
  have hv := he.velocity ht hx
  have hp := he.position ht hx
  rw [add_mul]
  have h := add_le_add ((norm_le_hNorm hp.1 (by linarith)).trans hp.2)
    ((norm_le_hNorm hv.1 (sub_nonneg.mpr hs)).trans hv.2)
  simpa only [norm_complexify] using h

end FLRW.Model
