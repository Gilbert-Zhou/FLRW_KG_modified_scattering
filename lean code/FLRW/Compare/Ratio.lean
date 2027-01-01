import FLRW.Compare.TwistedL2

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {x t D : ℝ} {ξ : Space d}
open Plane
variable {O : ROp d} {θ : Space d → ℝ} {F : RField d} {X₀ : Data d}

def ratioCost (M : Model d) := M.omegaHi/M.m
def phaseCost (M : Model d) := 16/(2*M.m*M.σ)

lemma ratioCost_pos (M : Model d) : 0 < M.ratioCost := div_pos M.omegaHi_pos M.mass
lemma phaseCost_pos (M : Model d) : 0 < M.phaseCost :=
  div_pos (by norm_num) (mul_pos (mul_pos (by norm_num) M.mass) M.σ_pos)

lemma freq_band_error (M : Model d) (hy : 0 ≤ y) (hξ : ξ ∈ bandSet d j) :
    M.omega (time y) ξ - M.m ≤ M.omegaHi*M.speedScale j y := by
  rw [← M.speed_osc, mul_comm M.omegaHi, mul_assoc, mul_comm (M.oscScale j y)]
  have he := M.normOmega_eq hy hξ
  have hh := mul_le_mul_of_nonneg_left (M.normOmega_hi j y (clippedRad_range j ξ))
    (M.oscScale_pos j y).le
  rw [he,mul_comm (M.oscScale j y)] at hh
  rw [exp_neg,← div_eq_inv_mul,le_div_iff₀ (exp_pos y),mul_comm]
  exact hh

lemma ratio_band_error (M : Model d) (hy : 0 ≤ y) (hξ : ξ ∈ bandSet d j) :
    |(M.rootRatio (time y) ξ)⁻¹-1| ≤ M.ratioCost*M.speedScale j y := by
  have ht := time_nonneg hy
  have hp := M.rootProduct_pos ht ξ
  have hm := M.mass
  have h1 := M.rootProduct_ge_mass ht ξ
  have he : (M.rootRatio (time y) ξ)⁻¹ = M.m/M.rootProduct (time y) ξ := by
    rw [rootProduct,← div_div,div_self hm.ne',one_div]
  rw [he,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ((div_le_one hp).mpr h1)),
    show 1-M.m/M.rootProduct (time y) ξ =
      (M.rootProduct (time y) ξ-M.m)/M.rootProduct (time y) ξ by
        rw [sub_div,div_self hp.ne'],ratioCost,div_mul_eq_mul_div]
  exact div_le_div₀ (mul_pos M.omegaHi_pos (M.speedScale_pos j y)).le
    ((sub_le_sub (M.rootProduct_le_omega ht ξ) le_rfl).trans (M.freq_band_error hy hξ))
    hm h1

lemma force_band_error (M : Model d) (hy : 0 ≤ y) (hξ : ξ ∈ bandSet d j) :
    |(M.rootProduct (time y) ξ)⁻¹-M.m⁻¹| ≤ M.m⁻¹*M.ratioCost*M.speedScale j y := by
  rw [rootProduct,mul_inv,← mul_sub_one,abs_mul,abs_of_pos (inv_pos.mpr M.mass),mul_assoc]
  exact mul_le_mul_of_nonneg_left (M.ratio_band_error hy hξ) (inv_pos.mpr M.mass).le

lemma phase_band_error (M : Model d) (hy : 0 ≤ y) (hξ : ξ ∈ bandSet d j) :
    |M.linearPhase (time y) ξ-M.fastAngle y| ≤ M.phaseCost*M.oscScale j y := by
  have hm := M.mass
  have hs := M.σ_pos
  refine (M.phase_error (time_nonneg hy) ξ).trans ?_
  rw [T_time,Real.rpow_def_of_pos (exp_pos _),Real.log_exp]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hξ.2 2) (exp_pos _).le)
      (by positivity)).trans_eq ?_
  rw [phaseCost,oscScale,mul_comm y (-M.σ)]
  ring

end FLRW.Model
