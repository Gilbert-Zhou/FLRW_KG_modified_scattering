import FLRW.Moment.Cut

noncomputable section
open Real MeasureTheory Filter Set Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ} {u v W : CField d} {G H : Fin d → CField d}
  {w : Space d → ℂ} {x z : Space d} {a b y t : ℝ}

namespace Model
variable {s r b η δ μ r' : ℝ} {M : Model d} {U : LowConstants} {g : Amplitude d}
variable {C D K L : ℝ} {V : Space d → Space d}
open scoped FourierTransform ContDiff
variable {φ : Space d → ℂ} {A B : Amplitude d}
variable {R ε : ℝ} {ξ : Space d}

def perturb (y : ℝ) : ℝ × ℝ := (y⁻¹,(1+log y)⁻¹)
def radialRoot (p : ℝ × ℝ) (t : ℝ) := sqrt (p.1 ^ 2 + t ^ 2)
def radialRatio (μ r : ℝ) (p : ℝ × ℝ) (t : ℝ) :=
  radialRoot p t ^ μ * (1+p.2*log (radialRoot p t)) ^ r

lemma perturb_limit : Tendsto perturb atTop (𝓝 (0,0)) := by
  exact tendsto_inv_atTop_zero.prodMk_nhds
    ((tendsto_atTop_mono (f:=log) (fun y => le_add_of_nonneg_left zero_le_one)
      Real.tendsto_log_atTop).inv_tendsto_atTop)

lemma rescaled_norm (hy : 0 < y) (ξ : Space d) :
    ‖rescaled y ξ‖ = ‖ξ‖/y := by
  rw [rescaled,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hy.le),div_eq_inv_mul]

lemma radialRoot_eq (hy : 0 < y) (ξ : Space d) :
    radialRoot (perturb y) ‖rescaled y ξ‖ = bracket ξ/y := by
  rw [rescaled_norm hy,radialRoot,perturb]
  change sqrt (y⁻¹^2 + (‖ξ‖/y)^2) = _
  conv_rhs => rw [← Real.sqrt_sq (div_pos (bracket_pos ξ) hy).le]
  congr 1
  rw [div_pow,div_pow,bracket_sq,inv_pow,add_div,one_div]

lemma weight_ratio (hy : 1 ≤ y) (μ r : ℝ) (ξ : Space d) :
    bWeight μ r y ξ = radialRatio μ r (perturb y) ‖rescaled y ξ‖ := by
  have hp := zero_lt_one.trans_le hy
  have hL : 0 < 1+log y := add_pos_of_pos_of_nonneg one_pos (log_nonneg hy)
  have he : 1+(perturb y).2*log (bracket ξ/y) = (1+log (bracket ξ))/(1+log y) := by
    rw [log_div (bracket_pos ξ).ne' hp.ne']
    change 1+(1+log y)⁻¹*_ = _
    field_simp
    ring
  rw [radialRatio,radialRoot_eq hp,he,div_rpow (bracket_pos ξ).le hp.le,
    div_rpow (logWeight_pos ξ).le hL.le,bWeight,weight,growthFactor,div_mul_div_comm]

end Model
end FLRW
