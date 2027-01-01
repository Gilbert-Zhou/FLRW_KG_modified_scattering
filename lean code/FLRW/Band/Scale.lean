import FLRW.Band.ODE

noncomputable section
open Real Filter Topology Set MeasureTheory
open scoped ComplexConjugate
namespace FLRW
variable {d : ℕ} {C D H : ℝ} {f g : Space d → ℂ} {u v : CField d}


theorem l2_of_quad (hc : 0 ≤ C)
    (h : ∀ᵐ ξ ∂volume, quad (ampPair u ξ) ≤ C*quad (ampPair v ξ)) :
    ‖u‖ ≤ √C * ‖v‖ := by
  have he : HBound 0 0 u (√C * hNorm 0 0 v) := by
    apply hBound_of_pairDensity (inH_basic _) (sqrt_nonneg C)
    rw [Real.sq_sqrt hc]
    filter_upwards [h] with ξ hx
    simp only [pairDensity,weight_noLog,rpow_zero,one_pow,one_mul]
    exact hx
  simpa only [hNorm_basic] using he.2

def PairBand (j : ℕ) (u : CField d) : Prop :=
  ∀ᵐ ξ ∂volume, ξ ∉ bandSet d j → ampPair u ξ = 0

lemma SquarePartition.pairBand (P : SquarePartition d) {j : ℕ} (hj : 1 ≤ j)
    (v : CField d) : PairBand j (P.project j v) := by
  filter_upwards [P.ampProj_ae j v] with ξ hx hξ
  have he : ξ ∉ tsupport (P.symbol j) := by
    intro h
    obtain ⟨h1,h2⟩ := P.annulus j hj h
    exact hξ ⟨by linarith [freq_pos j],by linarith [freq_pos j]⟩
  rw [hx,image_eq_zero_of_notMem_tsupport he,zero_smul]

namespace Model
variable (M : Model d) {j : ℕ} {ξ : Space d} {y : ℝ}

def earlyFactor (j : ℕ) (y : ℝ) := exp (M.α*y) / freq j

lemma earlyFactor_pos (j : ℕ) (y : ℝ) : 0 < M.earlyFactor j y :=
  div_pos (exp_pos _) (freq_pos _)

lemma speed_time (y : ℝ) : M.speed (time y) = exp (-(M.α*y)) := by
  rw [speed,T_time,Real.rpow_def_of_pos (exp_pos _),Real.log_exp]
  congr 1
  ring

lemma early_frequency (hξ : ξ ∈ bandSet d j) (hy : 0 ≤ y) :
    1 ≤ 4 * M.earlyFactor j y * M.omega (time y) ξ := by
  have hp := M.earlyFactor_pos j y
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (M.spatial_le_omega (time_nonneg hy) ξ)
    (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hξ.1
    (M.speed_pos (time_nonneg hy)).le) (by positivity))
  rw [M.speed_time,exp_neg,earlyFactor]
  have h := freq_pos j
  exact le_of_eq (by field_simp)

end Model
end FLRW
