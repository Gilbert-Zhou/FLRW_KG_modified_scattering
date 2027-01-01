import FLRW.LongRange.Exponents
import FLRW.Flow.Power

/-! Local power estimates with q = max(2,p). Normalization by an upper
bound for the difference avoids division by the function or its norm. -/
noncomputable section
open Real MeasureTheory Filter Set Topology
namespace FLRW.Model
variable {d : ℕ} (M : Model d) {x y z ε q : ℝ}

def testExponent := max 2 M.p

theorem testExponent_two : 2 ≤ M.testExponent := le_max_left _ _
theorem testExponent_p : M.p ≤ M.testExponent := le_max_right _ _
theorem testExponent_pos : 0 < M.testExponent := M.p_pos.trans_le M.testExponent_p

theorem testExponent_loss (hp : M.p ≤ M.pc) : dimensionLoss d M.testExponent < 1/2 := by
  unfold testExponent
  rcases le_or_gt M.p 2 with h|h
  · rw [max_eq_left h]
    norm_num [dimensionLoss]
  rw [max_eq_right h.le]
  exact long_half hp h

def testFactor := M.p * (2:ℝ)^M.k

theorem testFactor_pos : 0 < M.testFactor :=
  mul_pos M.p_pos (rpow_pos_of_pos (by norm_num) _)

theorem N_growth (x : ℝ) (hq : M.p ≤ q) : |M.N x| ≤ 1 + |x| ^ q := by
  rw [M.abs_N]
  rcases le_total |x| 1 with h|h
  · exact (rpow_le_one (abs_nonneg x) h M.p_pos.le).trans
      (le_add_of_nonneg_right (rpow_nonneg (abs_nonneg x) _))
  exact (rpow_le_rpow_of_exponent_le h hq).trans (le_add_of_nonneg_left zero_le_one)

theorem N_difference (hq : M.p ≤ q) (he : 0 < ε) (he' : ε ≤ 1) (x y : ℝ) :
    |M.N x - M.N y| ≤ M.testFactor * ε *
      (1 + |y|^q + |x-y|^q / ε^q) := by
  let L := max 1 (max |y| (|x-y| / ε))
  have h1 : 1 ≤ L := le_max_left _ _
  have hL := zero_lt_one.trans_le h1
  have hy : |y| ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hd : |x-y| ≤ ε*L :=
    (div_le_iff₀' he).mp ((le_max_right _ _).trans (le_max_right _ _))
  have hx : |x| ≤ 2*L := by
    linarith [hd.trans (mul_le_of_le_one_left hL.le he'),abs_sub_abs_le_abs_sub x y]
  have hb : L^M.p ≤ 1 + |y|^q + |x-y|^q / ε^q := by
    apply (rpow_le_rpow_of_exponent_le h1 hq).trans
    rw [← Real.div_rpow (abs_nonneg _) he.le]
    have hv := rpow_nonneg (abs_nonneg y) q
    have hw := rpow_nonneg (div_nonneg (abs_nonneg (x-y)) he.le) q
    unfold L
    rcases le_total (max |y| (|x-y|/ε)) 1 with h|h
    · rw [max_eq_left h,Real.one_rpow]; linarith
    rw [max_eq_right h]
    rcases le_total (|x-y|/ε) |y| with h'|h'
    · rw [max_eq_left h']; linarith
    rw [max_eq_right h']; linarith
  refine (M.N_lipschitz hx (by linarith : |y| ≤ 2*L)).trans
    ((mul_le_mul_of_nonneg_left hd (mul_nonneg M.p_pos.le (rpow_nonneg (by positivity) _))).trans ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb
    (mul_pos M.testFactor_pos he).le)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hL.le,
    show L^M.p = L^M.k * L by
      conv_lhs => rw [show M.p = M.k + 1 by unfold k; ring]
      rw [Real.rpow_add hL,Real.rpow_one]]
  unfold testFactor
  ring

end FLRW.Model
