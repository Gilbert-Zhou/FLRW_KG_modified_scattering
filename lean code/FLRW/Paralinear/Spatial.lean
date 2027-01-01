import FLRW.Paralinear.Disc

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
open Taylor
variable {d : ℕ} {C L H τ θ b γ : ℝ} {u v : CField d}


namespace DiscJet
variable {F : ℂ → ℂ} {D : ℂ → Der} {Z : ℝ} (h : DiscJet F D θ L C H)
include h
theorem spatial (hb : (d:ℝ)/2 < b-τ) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hu : u ∈ Smoothing.ball d L) (hz : HBound b 0 u Z) (y : Space d) :
    ∀ᵐ x ∂volume, ‖D (u (x+y))-D (u x)‖ ≤
      H * (2 * embeddingConst d (b-τ) * Z)^θ * ‖y‖^(τ*θ) := by
  have hp := h.pos
  have hZ := (hNorm_nonneg _ _ _).trans hz.2
  have he := embeddingConst_nonneg d (b-τ)
  have hr := hz.1.rep (by linarith)
  have hg := (measurePreserving_add_right volume y).quasiMeasurePreserving.ae_eq_comp hr.2
  have he' : ∀ᵐ x ∂volume, ‖u x‖ ≤ L := hu
  obtain ⟨x,hx⟩ := he'.exists
  have hu' := bounded_of_ae he' ((norm_nonneg _).trans hx)
  have hn (x : Space d) : ‖representative u x‖ ≤ L := (hr.norm_le hu'.1 x).trans hu'.2
  filter_upwards [hr.2,hg] with x h1 h2
  change representative u (x+y) = u (x+y) at h2
  rw [← h2,← h1,mul_assoc,Real.rpow_mul (norm_nonneg _),
    ← Real.mul_rpow (by positivity) (by positivity)]
  have h3 := hz.1.holder ht ht' hb (x+y) x
  rw [add_sub_cancel_left] at h3
  exact (h.holder _ _ (hn _) (hn _)).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (norm_nonneg _) (h3.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hz.2 (by positivity)) (by positivity))) hp.le) h.cost)

end DiscJet
end FLRW
