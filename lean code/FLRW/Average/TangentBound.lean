import FLRW.Average.Joint
import FLRW.Average.Lift
import FLRW.Analysis.SupNorm

noncomputable section
open Real MeasureTheory Filter Set Topology
namespace FLRW

lemma slope_bound_near {p : ℝ → ℝ} {t q : ℝ} (hp : HasDerivAt p q t) :
    ∀ᶠ y in 𝓝[≠] t, |p y-p t| ≤ (|q|+1)*|y-t| := by
  have hh := (hasDerivAt_iff_tendsto_slope.mp hp).abs
  filter_upwards [hh.eventually (gt_mem_nhds (lt_add_one |q|)),self_mem_nhdsWithin] with y hy hn
  rw [slope_def_field,abs_div] at hy
  exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hn))).mp (le_of_lt hy)

lemma Bounded.affine {d : ℕ} {u w : CField d} {t y : ℝ}
    (hu : Bounded u) (hw : Bounded w) (hy : |y-t| ≤ 1) :
    Bounded (u + (y-t) • w) ∧ supNorm (u + (y-t) • w) ≤ supNorm u+supNorm w := by
  obtain ⟨h,h'⟩ := hu.add (hw.smul (y-t))
  rw [supNorm_smul] at h'
  exact ⟨h,h'.trans (add_le_add le_rfl (mul_le_of_le_one_left (supNorm_nonneg _) hy))⟩

lemma near_abs_sub (t : ℝ) : ∀ᶠ y in 𝓝 t, |y-t| ≤ 1 := by
  have hc : Continuous (fun y => |y-t|) := by fun_prop
  exact ((hc.tendsto t).eventually (gt_mem_nhds (show |t-t| < 1 by simp))).mono
    (fun _ h => le_of_lt h)

namespace Model
variable {d : ℕ} (M : Model d) {A B p q t y D : ℝ} {z w : ℂ}

lemma K_affine_bound (hz : ‖z‖ ≤ A) (hw : ‖w‖ ≤ B) (hy : |y-t| ≤ 1)
    (hp : |p-q| ≤ D*|y-t|) :
    ‖M.K (z + (y-t) • w) p - M.K z q‖ ≤ |y-t| *
      (M.primitiveConst*M.p*(A+B)^M.k*‖w‖ + M.oscillatoryConst*A^M.k*D*‖z‖) := by
  have hv : ‖z+(y-t) • w‖ ≤ A+B := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs]
    exact add_le_add hz ((mul_le_of_le_one_left (norm_nonneg _) hy).trans hw)
  have h1 := M.K_lipschitz p hv (hz.trans (le_add_of_nonneg_right ((norm_nonneg _).trans hw)))
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at h1
  have h2 := (M.K_time_bound z q p).trans (mul_le_mul (M.scaled_p hz M.oscillatoryConst_pos.le)
    hp (abs_nonneg _) (by have := M.oscillatoryConst_pos; have := (norm_nonneg _).trans hz; positivity))
  exact ((norm_sub_le_norm_sub_add_norm_sub _ (M.K z p) _).trans
    (add_le_add h1 h2)).trans_eq (by ring)

end Model
end FLRW
