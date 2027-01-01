import FLRW.Average.Lift
import FLRW.Flow.Rotation

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} (M : Model d) {u v : CField d} {L : ℝ}

lemma mean_lipschitz (hu : Bounded u) (hl : supNorm u ≤ L)
    (hv : Bounded v) (hl' : supNorm v ≤ L) :
    ‖M.meanField u-M.meanField v‖ ≤ |M.κ| * M.p * L^M.k * ‖u-v‖ := by
  have h : DiscLip M.resonantField L (|M.κ| * M.p * L^M.k) := by
    intro z w hz hw
    rw [resonantField,resonantField,← mul_sub,norm_mul,norm_mul,norm_neg,Complex.norm_I,
      one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (M.polarPower_lipschitz hz hw)
      (abs_nonneg M.κ)).trans_eq (by ring)
  exact h.norm (hu.in_ball hl) (hv.in_ball hl') (M.meanField_ae hu) (M.meanField_ae hv)

lemma prim_lipschitz (t : ℝ) (hu : Bounded u) (hl : supNorm u ≤ L)
    (hv : Bounded v) (hl' : supNorm v ≤ L) :
    ‖M.primitiveField t u-M.primitiveField t v‖ ≤ M.primitiveConst*M.p*L^M.k*‖u-v‖ := by
  have h : DiscLip (fun z => M.K z t) L (M.primitiveConst*M.p*L^M.k) :=
    fun _ _ hz hw => M.K_lipschitz t hz hw
  exact h.norm (hu.in_ball hl) (hv.in_ball hl') (M.primitiveField_ae t hu)
    (M.primitiveField_ae t hv)

lemma prim_norm (t : ℝ) (hu : Bounded u) (hl : supNorm u ≤ L) :
    ‖M.primitiveField t u‖ ≤ M.primitiveConst * L^M.k * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [M.primitiveField_ae t hu,hu.ae_le] with x hx he
  rw [hx]
  exact (M.K_norm _ _).trans (M.scaled_p (he.trans hl) M.primitiveConst_pos.le)

lemma primD_norm (t : ℝ) (hu : Bounded u) (hl : supNorm u ≤ L) (v : CField d) :
    ‖M.derivativeField t u v‖ ≤ M.primitiveConst * M.p * L^M.k * ‖v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [M.derivativeField_ae t hu v,hu.ae_le] with x hx he
  rw [hx]
  exact M.KD_apply_bound t (he.trans hl) _

theorem R_deriv (hu : Bounded u) (t : ℝ) :
    HasDerivAt (fun y => M.R y u) (M.meanField (M.R t u)) t := by
  refine lp_deriv (f := fun y x => phase M.κ M.k y (u x)) (fun y => M.R_ae y u) ?_
    ((Lp.memLp u).norm.const_mul (|M.κ| * supNorm u^M.k)) ?_
  · filter_upwards [M.meanField_ae ((M.R_bounded t u).mpr hu),M.R_ae t u] with x hx he
    rw [hx,he]
    exact M.phase_deriv _ _
  · filter_upwards with y
    filter_upwards [hu.ae_le] with x hx
    refine (M.phase_step _ _ _).trans ?_
    have h := Real.rpow_le_rpow (norm_nonneg _) hx M.k_pos.le
    change _ ≤ |y-t| * (|M.κ| * supNorm u^M.k * ‖u x‖)
    rw [show |y-t| * (|M.κ| * supNorm u^M.k * ‖u x‖) =
      |M.κ| * |y-t| * supNorm u^M.k * ‖u x‖ by ring]
    gcongr

end FLRW.Model
