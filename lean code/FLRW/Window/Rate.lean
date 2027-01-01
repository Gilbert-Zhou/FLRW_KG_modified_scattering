import FLRW.Window.Positive

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {x t D : ℝ} {ξ : Space d}

def omegaRate (M : Model d) (j : ℕ) (y r : ℝ) :=
  M.α * M.speedScale j y * r^2 / M.bandOmega j y r

def normRate (M : Model d) (j : ℕ) (y r : ℝ) :=
  M.normOmega j y r * (M.omegaRate j y r / (M.bandOmega j y r + M.m))

lemma bandOmega_deriv (M : Model d) (j : ℕ) (y r : ℝ) :
    HasDerivAt (fun t => M.bandOmega j t r) (-M.omegaRate j y r) y := by
  have := M.mass
  have := M.speedScale_pos j y
  have hp := M.bandOmega_pos j y r
  have h := (((M.speedScale_deriv j y).mul_const (r^2)).const_add (M.m^2)).sqrt
    (by positivity : M.m^2+M.speedScale j y * r^2 ≠ 0)
  convert h using 1
  · rfl
  change -M.omegaRate j y r = _ / (2*M.bandOmega j y r)
  unfold omegaRate
  field_simp

lemma normOmega_deriv (M : Model d) (j : ℕ) (y r : ℝ) :
    HasDerivAt (fun t => M.normOmega j t r) (M.normRate j y r) y := by
  have hp := add_pos (M.bandOmega_pos j y r) M.mass
  have h := (hasDerivAt_const y (r^2)).div ((M.bandOmega_deriv j y r).add_const M.m) hp.ne'
  convert h using 1
  · rfl
  unfold normRate normOmega
  simp only [zero_mul,zero_sub,mul_neg,neg_neg]
  rw [div_mul_div_comm,← sq]

lemma normRate_nn (M : Model d) (j : ℕ) (y r : ℝ) : 0 ≤ M.normRate j y r := by
  have := M.normOmega_nn j y r
  have := M.bandOmega_pos j y r
  have := M.speedScale_pos j y
  have := M.mass
  have := M.α_pos
  unfold normRate omegaRate
  positivity

lemma normRate_le (M : Model d) (j : ℕ) (y : ℝ) (hr : r ∈ Icc (1/4:ℝ) 4) :
    M.normRate j y r ≤ M.omegaHi * M.α := by
  have hp := M.bandOmega_pos j y r
  have := M.speedScale_pos j y
  have := M.mass
  have := M.α_pos
  refine mul_le_mul (M.normOmega_hi j y hr) ?_ (by unfold omegaRate; positivity) M.omegaHi_pos.le
  rw [div_le_iff₀ (by positivity),omegaRate,div_le_iff₀ hp]
  have hs : M.speedScale j y*r^2 ≤ (M.bandOmega j y r + M.m)*M.bandOmega j y r := by
    nlinarith [M.bandOmega_sq j y r]
  rw [mul_assoc M.α,mul_assoc M.α]
  exact mul_le_mul_of_nonneg_left hs M.α_pos.le

end FLRW.Model
