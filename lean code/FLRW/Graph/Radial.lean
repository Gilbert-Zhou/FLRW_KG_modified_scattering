import FLRW.Graph.Comparison

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t : ℝ}
  {U V W : CField d} {P Q : SquarePartition d} {j : ℕ}
  {X : Type*} {l : Filter X} {F : X → CField d}
open FLRW.Taylor FLRW.Periodic
open Complex (I)

lemma magnitudeD_apply (M : Model d) (z w : ℂ) :
    M.magnitudeD z w = ↑(M.p * ‖z‖^(M.p-2)*inner ℝ z w) := rfl

lemma orthogonal_I (z : ℂ) : inner ℝ z (I*z) = 0 := by
  change ((I*z)*star z).re = 0
  simp [Complex.mul_re,Complex.mul_im]
  ring

lemma magnitudeD_kills (M : Model d) (z w : ℂ) :
    M.magnitudeD z (M.linearShear z w) = 0 := by
  have he : M.linearShear z w = (-M.κ*M.radial z w) • (I*z) := by
    rw [linearShear,smul_apply,shear_apply,radial_apply,Complex.real_smul,
      Complex.real_smul,smul_eq_mul]
    push_cast
    ring
  rw [he,magnitudeD_apply,real_inner_smul_right,orthogonal_I]
  simp

lemma phaseD_size (M : Model d) (t : ℝ) (z w : ℂ) :
    ‖M.phaseD t z w‖ = ‖w + t • M.linearShear z w‖ := by
  rw [M.phaseD_spin,ContinuousLinearMap.comp_apply,spin_apply,norm_mul,phasor_norm,one_mul]
  rfl

lemma magnitudeD_phase (M : Model d) (t : ℝ) (z w : ℂ) :
    ‖M.magnitudeD z w‖ ≤ M.p * ‖z‖^M.k * ‖M.phaseD t z w‖ := by
  have hh := (M.magnitudeD z).le_of_opNorm_le (M.magnitudeD_norm z)
    (w+t • M.linearShear z w)
  rw [map_add,map_smul,M.magnitudeD_kills,smul_zero,add_zero,← M.phaseD_size] at hh
  exact hh

def shearRatio (M : Model d) := |M.κ| * M.k / M.p
lemma shearRatio_pos (M : Model d) : 0 < M.shearRatio :=
  div_pos (mul_pos (abs_pos.mpr M.κ_ne_zero) M.k_pos) M.p_pos

lemma linearShear_size (M : Model d) (z w : ℂ) :
    ‖M.linearShear z w‖ = M.shearRatio*‖M.magnitudeD z w‖ := by
  by_cases hz : z = 0
  · simp [hz,linearShear,magnitudeD_apply]
  have hk := M.k_pos
  have hp := M.p_pos
  have h1 := norm_pos_iff.mpr hz
  have he : ‖z‖^(M.k-2)*‖z‖ = ‖z‖^(M.p-2) := by
    rw [← Real.rpow_add_one h1.ne',show M.k-2+1 = M.p-2 by unfold k;ring]
  rw [linearShear,smul_apply,norm_smul,norm_mul,norm_neg,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,shear_apply,norm_smul,Real.norm_eq_abs,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ M.k*‖z‖^(M.k-2)),
    magnitudeD_apply,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ M.p*‖z‖^(M.p-2)),shearRatio]
  rw [← he]
  field_simp

end FLRW.Model
