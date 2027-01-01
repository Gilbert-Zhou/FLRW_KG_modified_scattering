import FLRW.Band.First

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}


def bandGain (M : Model d) (j : ℕ) (y : ℝ) := min 1 (M.earlyFactor j y)
def obsFactor (M : Model d) := max (√M.energyBound) (√M.earlyDisp)
def srcFactor (M : Model d) := max (√M.energyBound / M.m) (√M.earlySource)

lemma bandGain_pos (M : Model d) (j : ℕ) (y : ℝ) : 0 < M.bandGain j y :=
  lt_min zero_lt_one (M.earlyFactor_pos j y)
lemma obsFactor_pos (M : Model d) : 0 < M.obsFactor :=
  lt_of_lt_of_le (Real.sqrt_pos.mpr M.energyBound_pos) (le_max_left _ _)
lemma srcFactor_pos (M : Model d) : 0 < M.srcFactor :=
  lt_of_lt_of_le (Real.sqrt_pos.mpr M.earlySource_pos) (le_max_right _ _)

lemma damped_min {f D : ℝ} (_hf : 0 < f) (_hc : 0 ≤ C) (hd : 0 ≤ D) (hb : 0 ≤ B)
    (h1 : A ≤ C*B) (h2 : A ≤ √(D*f)*B) :
    A ≤ max C (√D)*√(min 1 f)*B := by
  rcases le_total 1 f with h|h
  · rw [min_eq_left h,sqrt_one,mul_one]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hb)
  · rw [min_eq_right h]
    rw [sqrt_mul hd] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _)) hb)

lemma Spectral.damped_position {X : Data d} (h : M.Spectral (time y) u X)
    (hy : 0 ≤ y) (hu : PairBand j u) :
    ‖X.1‖ ≤ M.obsFactor * √(M.bandGain j y) * ‖u‖ :=
  damped_min (M.earlyFactor_pos _ _) (sqrt_nonneg _) M.earlyDisp_pos.le (norm_nonneg _)
    (h.position_L2 (time_nonneg hy)) (h.first_position hy hu)

lemma Spectral.damped_force {F : RField d} (h : M.Spectral (time y) u (0,F))
    (hy : 0 ≤ y) (hf : OnBand j (complexify F)) :
    ‖u‖ ≤ M.srcFactor * √(M.bandGain j y) * ‖F‖ :=
  damped_min (M.earlyFactor_pos _ _) (div_nonneg (sqrt_nonneg _) M.mass.le)
    M.earlySource_pos.le (norm_nonneg _) (h.force_L2 (time_nonneg hy)) (h.first_force hy hf)

lemma LowBounds.z_mem (h : M.LowBounds b U δ a W) (P : SquarePartition d)
    (j : ℕ) (hy : 0 ≤ y) : InH (1/2) 0 (zPath P a j y) :=
  (P.project_hBound j ((h.traj.mem hy).half (h.traj.regular.half M))).1

lemma LowBounds.z_observe (h : M.LowBounds b U δ a W) (P : SquarePartition d)
    (hj : 1 ≤ j) (hy : 0 ≤ y) :
    ‖M.disp y (zPath P a j y)‖ ≤ M.obsFactor * √(M.bandGain j y) * ‖zPath P a j y‖ :=
  (M.linearData_spec (time_nonneg hy) (h.z_mem P j hy)).damped_position hy (P.pairBand hj _)

end FLRW.Model
