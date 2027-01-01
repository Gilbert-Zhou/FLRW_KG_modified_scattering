import FLRW.Line.Cauchy

/-! The directional Gagliardo square function controls Taylor remainders. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace FLRW
variable {d : ℕ} {i : Fin d} {ρ z : ℝ} {g f : Space d → ℂ} {x : Space d}

theorem line_square_bound (hg : Continuous g) (hp : 0 ≤ ρ) (hz : 0 < z)
    (hi : Integrable (squareStep ρ i g x)) :
    (∫ t in Ioc 0 z, ‖g (x+t • axis i) - g x‖^2) ≤
      z^(1+2*ρ) * squareTotal ρ i g x := by
  have hc : Continuous (fun t : ℝ => ‖g (x+t • axis i) - g x‖^2) := by fun_prop
  have he : ∀ᵐ t ∂volume.restrict (Ioc 0 z), ‖g (x+t • axis i) - g x‖^2 ≤
      z^(1+2*ρ) * squareStep ρ i g x t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow ht.1.le ht.2 (by positivity : 0 ≤ 1+2*ρ))
      (squareStep_nonneg _ _ _ _ _))
    rw [squareStep,diffWeight_eq,abs_of_pos ht.1,mul_inv_cancel_left₀
      (rpow_pos_of_pos ht.1 _).ne']
  refine (integral_mono_ae (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (hi.integrableOn.const_mul _) he).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hi
    (.of_forall fun _ => squareStep_nonneg _ _ _ _ _)) (by positivity)

theorem line_remainder (hg : Continuous g) (hp : 0 ≤ ρ) (hz : 0 < z)
    (hi : Integrable (squareStep ρ i g x)) :
    ‖∫ t in (0:ℝ)..z, g (x+t • axis i) - g x‖ ≤
      z^(1+ρ) * √(squareTotal ρ i g x) := by
  have hc : Continuous (fun t : ℝ => g (x+t • axis i) - g x) := by fun_prop
  rw [intervalIntegral.integral_of_le hz.le]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  refine (integral_norm_segment hc hz.le).trans
    ((mul_le_mul_of_nonneg_left (line_square_bound hg hp hz hi) hz.le).trans_eq ?_)
  rw [mul_pow,sq_sqrt (squareTotal_nonneg _ _ _ _),← mul_assoc,
    ← Real.rpow_mul_natCast hz.le,show (1+ρ)*((2:ℕ):ℝ) = 1+(1+2*ρ) by push_cast; ring,
    Real.rpow_add hz 1 (1+2*ρ),rpow_one]

theorem LineDeriv.first_bound (h : LineDeriv i f g) (hg : Continuous g)
    {M : ℝ} (hf : ∀ y, ‖f y‖ ≤ M) (hp : 0 ≤ ρ)
    (hi : Integrable (squareStep ρ i g x)) (hz : 0 < z) :
    z * ‖g x‖ ≤ 2*M + z^(1+ρ)*√(squareTotal ρ i g x) :=
  (h.norm_bound hg hf x hz).trans (add_le_add (le_refl _) (line_remainder hg hp hz hi))

end FLRW
