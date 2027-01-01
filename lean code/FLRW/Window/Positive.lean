import FLRW.Window.Radius

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {x t D : ℝ} {ξ : Space d}

def omegaLo (M : Model d) := (1/16) / (2*M.m+4)
def omegaHi (M : Model d) := 16 / M.m

lemma omegaLo_pos (M : Model d) : 0 < M.omegaLo := by
  have := M.mass
  unfold omegaLo
  positivity

lemma omegaHi_pos (M : Model d) : 0 < M.omegaHi := div_pos (by norm_num) M.mass

lemma normOmega_nn (M : Model d) (j : ℕ) (y r : ℝ) : 0 ≤ M.normOmega j y r :=
  div_nonneg (sq_nonneg _) (add_pos (M.bandOmega_pos j y r) M.mass).le

lemma normOmega_hi (M : Model d) (j : ℕ) (y : ℝ) (hr : r ∈ Icc (1/4:ℝ) 4) :
    M.normOmega j y r ≤ M.omegaHi := by
  obtain ⟨hl,hu⟩ := hr
  exact div_le_div₀ (by norm_num) (by nlinarith : r^2 ≤ (16:ℝ)) M.mass
    (le_add_of_nonneg_left (M.bandOmega_pos j y r).le)

lemma bandOmega_le (hy : M.firstTime j ≤ y) (hr : r ∈ Icc (1/4:ℝ) 4) :
    M.bandOmega j y r ≤ M.m + 4 := by
  have := M.mass
  obtain ⟨hl,hu⟩ := hr
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [M.bandOmega_sq]
  nlinarith [mul_le_of_le_one_left (sq_nonneg r) (M.speedScale_le hy)]

lemma normOmega_lo (hy : M.firstTime j ≤ y) (hr : r ∈ Icc (1/4:ℝ) 4) :
    M.omegaLo ≤ M.normOmega j y r := by
  have h := bandOmega_le hy hr
  have h0 := hr.1
  exact div_le_div₀ (sq_nonneg _) (by nlinarith : (1:ℝ)/16 ≤ r^2)
    (add_pos (M.bandOmega_pos j y r) M.mass) (by linarith)

lemma omegaLo_le (M : Model d) : M.omegaLo ≤ M.omegaHi :=
  have h : (1:ℝ) ∈ Icc (1/4:ℝ) 4 := by constructor <;> norm_num
  (normOmega_lo (le_refl (M.firstTime 0)) h).trans (M.normOmega_hi _ _ h)

end FLRW.Model
