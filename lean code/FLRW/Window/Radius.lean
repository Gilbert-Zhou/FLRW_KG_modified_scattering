import FLRW.Window.Scales

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {x t D : ℝ} {ξ : Space d}

/-- Outside Q_j extend the dimensionless radius by the nearest endpoint.
This allows a strictly positive multiplier on all of L². -/
def clippedRad (j : ℕ) (ξ : Space d) := min 4 (max (1/4) (‖ξ‖/freq j))

lemma clippedRad_range (j : ℕ) (ξ : Space d) : clippedRad j ξ ∈ Icc (1/4:ℝ) 4 :=
  ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

lemma clippedRad_cont (d j : ℕ) : Continuous (clippedRad (d:=d) j) := by
  unfold clippedRad
  fun_prop

lemma clippedRad_eq (hξ : ξ ∈ bandSet d j) : clippedRad j ξ = ‖ξ‖/freq j := by
  have h1 := (le_div_iff₀ (freq_pos j)).mpr (by linarith [hξ.1] : 1/4 * freq j ≤ ‖ξ‖)
  rw [clippedRad,max_eq_right h1,min_eq_right ((div_le_iff₀ (freq_pos j)).mpr hξ.2)]

def bandOmega (M : Model d) (j : ℕ) (y r : ℝ) := √(M.m^2 + M.speedScale j y * r^2)
def normOmega (M : Model d) (j : ℕ) (y r : ℝ) := r^2 / (M.bandOmega j y r + M.m)

lemma bandOmega_sq (M : Model d) (j : ℕ) (y r : ℝ) :
    M.bandOmega j y r ^ 2 = M.m^2 + M.speedScale j y * r^2 := by
  have := M.speedScale_pos j y
  exact Real.sq_sqrt (by positivity)

lemma bandOmega_ge (M : Model d) (j : ℕ) (y r : ℝ) : M.m ≤ M.bandOmega j y r := by
  refine le_of_sq_le_sq ?_ (sqrt_nonneg _)
  rw [M.bandOmega_sq]
  exact le_add_of_nonneg_right (mul_nonneg (M.speedScale_pos j y).le (sq_nonneg _))

lemma bandOmega_pos (M : Model d) (j : ℕ) (y r : ℝ) : 0 < M.bandOmega j y r :=
  M.mass.trans_le (M.bandOmega_ge j y r)

lemma bandOmega_eq (M : Model d) (hy : 0 ≤ y) (hξ : ξ ∈ bandSet d j) :
    M.bandOmega j y (clippedRad j ξ) = M.omega (time y) ξ := by
  have hp := freq_pos j
  apply (sq_eq_sq₀ (M.bandOmega_pos _ _ _).le (M.omega_pos (time_nonneg hy) _).le).mp
  rw [M.bandOmega_sq,M.omega_sq' (time_nonneg hy),clippedRad_eq hξ,M.speedScale_eq,← mul_pow,
    mul_assoc,mul_div_cancel₀ _ hp.ne']

lemma normOmega_eq (M : Model d) (hy : 0 ≤ y) (hξ : ξ ∈ bandSet d j) :
    M.oscScale j y * M.normOmega j y (clippedRad j ξ) =
      exp y * (M.omega (time y) ξ - M.m) := by
  rw [← M.bandOmega_eq hy hξ,normOmega,← mul_div_assoc,div_eq_iff (add_pos
    (M.bandOmega_pos j y _) M.mass).ne',mul_assoc (exp _),mul_comm (_-_) (_+_),← sq_sub_sq,M.bandOmega_sq,
    add_sub_cancel_left,← M.speed_osc,← mul_assoc (exp y),← mul_assoc (exp y),← exp_add,add_neg_cancel,
    exp_zero,one_mul]

end FLRW.Model
