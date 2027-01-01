import FLRW.Compare.Coefficient

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {x t D : ℝ} {ξ : Space d}
open Plane
variable {O : ROp d} {θ : Space d → ℝ} {F : RField d} {X₀ : Data d}

def approxDisp (M : Model d) (y : ℝ) (W : CField d) :=
  M.C₀ (time y) (M.R y W)

lemma approx_peak (M : Model d) (y : ℝ) (hW : Bounded W) :
    Bounded (M.approxDisp y W) ∧ supNorm (M.approxDisp y W) ≤ supNorm W := by
  simpa only [M.R_supNorm,approxDisp] using M.free_sup (time y) ((M.R_bounded y W).mpr hW)

lemma free_L2 (M : Model d) (t : ℝ) (u : CField d) : ‖M.C₀ t u‖ ≤ ‖u‖ :=
  (norm_realPart_le _).trans_eq (by rw [norm_smul,M.carrier_norm,one_mul])

lemma free_force_eq (M : Model d) (t : ℝ) (F : RField d) :
    M.G₀ t F = (-(M.carrierWave t)⁻¹ * (Complex.I/M.m)) • complexify F := by
  simp only [G₀,Z,map_zero,zero_sub,neg_mul,neg_smul,smul_neg,mul_smul]

lemma free_force_diff (M : Model d) (t : ℝ) (F G : RField d) :
    ‖M.G₀ t F-M.G₀ t G‖ = M.m⁻¹*‖F-G‖ := by
  rw [free_force_eq,free_force_eq,← smul_sub,← map_sub,norm_smul,norm_mul,norm_neg,
    norm_inv,M.carrier_norm,inv_one,one_mul,norm_div,Complex.norm_I,Complex.norm_real,
    Real.norm_of_nonneg M.mass.le,one_div,norm_complexify]

lemma DN_sub_arg (M : Model d) (v u w : RField d) :
    M.DN v u - M.DN v w = M.DN v (u-w) := by
  simp only [DN,map_sub]

theorem totalOp_eq (M : Model d) (hW : Bounded W) (y : ℝ) (u : CField d) :
    M.totalOp W y u = M.lam • M.G₀ (time y)
      (M.DN (M.approxDisp y W) (M.C₀ (time y) u)) := by
  let f := M.DN (M.approxDisp y W) (M.C₀ (time y) u)
  let c := (M.lam:ℂ)*(-(M.carrierWave (time y))⁻¹ * (Complex.I/M.m))
  rw [M.free_force_eq,← real_smul_field,smul_smul]
  apply Lp.ext
  filter_upwards [M.totalOp_ae hW y u,M.free_ae (time y) u,
    M.free_ae (time y) (M.R y W),M.R_ae y W,
    M.DN_ae (M.approx_peak y hW).1 (M.C₀ (time y) u),complexify_ae f,
    Lp.coeFn_smul c (complexify f)] with x h1 h2 h3 h4 h5 h6 h7
  change f x = _ at h5
  change _ = (c • complexify f : CField d) x
  rw [h1,h7,Pi.smul_apply,smul_eq_mul,h6,h5,approxDisp,h2,h3,h4]
  simp only [forcingD,smul_apply,smul_eq_mul,Complex.ofRealCLM_apply,ContinuousLinearMap.comp_apply,
    massObservation_apply,fastAngle,phasor_neg,c]
  unfold carrierWave phasor
  ring

end FLRW.Model
