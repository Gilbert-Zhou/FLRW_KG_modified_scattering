import FLRW.Compare.Ratio

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {x t D : ℝ} {ξ : Space d}
open Plane
variable {O : ROp d} {θ : Space d → ℝ} {F : RField d} {X₀ : Data d}

lemma scale_shift {x X A a b c : ℝ} {P : Mat₂} (hx : |x-X| ≤ A)
    (hp : ‖P‖ ≤ B) (he : ‖P-rot a‖ ≤ C) (hab : |a-b| ≤ c) :
    ‖x • P-X • rot b‖ ≤ A*B+|X| *(C+2*c) := by
  have hh : x • P-X • rot b =
      (x-X) • P + X • ((P-rot a)+(rot a-rot b)) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [smul_apply,sub_apply,add_apply]
    module
  rw [hh]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul hx hp (norm_nonneg _) ((abs_nonneg _).trans hx))
    (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add he ((rot_diff _ _).trans
      (mul_le_mul_of_nonneg_left hab (by norm_num))))) (abs_nonneg _))

def posBandCost (M : Model d) :=
  M.ratioCost*M.actionBound + (M.actionError+2*M.phaseCost)
def forceBandCost (M : Model d) :=
  M.m⁻¹*M.ratioCost*M.normalBound + M.m⁻¹*(M.terminalError+2*M.phaseCost)

lemma posBandCost_pos (M : Model d) : 0 < M.posBandCost := by
  have := M.ratioCost_pos
  have := M.actionBound_pos
  have := M.actionError_pos
  have := M.phaseCost_pos
  unfold posBandCost
  positivity

lemma forceBandCost_pos (M : Model d) : 0 < M.forceBandCost := by
  have := M.ratioCost_pos
  have := M.normalBound_pos
  have := M.terminalError_nonneg
  have := M.phaseCost_pos
  have := M.mass
  unfold forceBandCost
  positivity

structure WindowControl (M : Model d) (j : ℕ) (y B : ℝ) (O : ROp d)
    (θ : Space d → ℝ) : Prop where
  nn : 0 ≤ y
  rot : PairRot O θ
  expBound : exp (-y) ≤ B
  speed : M.speedScale j y ≤ B
  phase : ∀ ξ ∈ bandSet d j,
    |M.linearPhase (FLRW.time y) ξ-(M.m*FLRW.time y+θ ξ)| ≤ M.phaseCost*B

lemma WindowControl.nonneg (h : M.WindowControl j y B O θ) : 0 ≤ B :=
  (exp_pos _).le.trans h.expBound

lemma WindowControl.position (h : M.WindowControl j y B O θ)
    (hξ : ξ ∈ bandSet d j) : ‖M.twistPos (time y) (θ ξ) ξ‖ ≤ M.posBandCost*B := by
  have ht := time_nonneg h.nn
  have hu := M.actionForward_error ht ξ
  rw [T_time,← exp_neg] at hu
  have h1 := (M.ratio_band_error h.nn hξ).trans (mul_le_mul_of_nonneg_left h.speed M.ratioCost_pos.le)
  have h2 := hu.trans (mul_le_mul_of_nonneg_left h.expBound M.actionError_pos.le)
  have he := scale_shift h1 (M.actionForward_bound ht ξ) h2 (h.phase ξ hξ)
  rw [one_smul,abs_one] at he
  exact he.trans_eq (by unfold posBandCost;ring)

lemma WindowControl.force (h : M.WindowControl j y B O θ)
    (hξ : ξ ∈ bandSet d j) : ‖M.twistForce (time y) (θ ξ) ξ‖ ≤ M.forceBandCost*B := by
  have ht := time_nonneg h.nn
  have hu := M.terminal_error ht ξ
  rw [T_time,← exp_neg] at hu
  have h1 := (M.force_band_error h.nn hξ).trans (mul_le_mul_of_nonneg_left h.speed
    (mul_pos (inv_pos.mpr M.mass) M.ratioCost_pos).le)
  have h2 := hu.trans (mul_le_mul_of_nonneg_left h.expBound M.terminalError_nonneg)
  have h3 : |-M.linearPhase (time y) ξ - -(M.m*time y+θ ξ)| ≤ M.phaseCost*B := by
    rw [neg_sub_neg,abs_sub_comm]
    exact h.phase ξ hξ
  have he := scale_shift h1 (M.terminal_bound ht ξ) h2 h3
  rw [abs_of_pos (inv_pos.mpr M.mass)] at he
  exact he.trans_eq (by unfold forceBandCost;ring)

end FLRW.Model
