import FLRW.Fractional.Identity

/-! Control of the isotropic weight by finitely many pure directional weights. -/
noncomputable section
open Real MeasureTheory Filter Topology
namespace FLRW
variable {d : ℕ} {s : ℝ}

theorem dirDensity_nonneg (s : ℝ) (i : Fin d) (u : CField d) (ξ : Space d) :
    0 ≤ dirDensity s i u ξ := mul_nonneg (rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)

theorem dirDensity_meas (s : ℝ) (i : Fin d) (u : CField d) :
    AEStronglyMeasurable (dirDensity s i u) volume := by
  have hm : Measurable (fun ξ : Space d => |ξ i|^(2*s)) := by
    have hc := (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable
    fun_prop
  exact hm.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable _).norm.pow 2)

theorem dirDensity_le (hs : 0 ≤ s) (i : Fin d) (u : CField d) (ξ : Space d) :
    dirDensity s i u ξ ≤ hDensity s 0 u ξ := by
  rw [dirDensity,hDensity,weight_noLog,← Real.rpow_mul_natCast (bracket_pos ξ).le]
  norm_num
  rw [mul_comm s]
  exact mul_le_mul_of_nonneg_right
    (rpow_le_rpow (abs_nonneg _) ((PiLp.norm_apply_le ξ i).trans (norm_le_bracket _))
      (by positivity)) (sq_nonneg _)

theorem dirWeight_sum (hs : 0 < s) (ξ : Space d) :
    weight s 0 ξ ^ 2 ≤ ((d:ℝ)+1)^s * (1 + ∑ i, |ξ i|^(2*s)) := by
  let A := 1 + ∑ i, |ξ i|^(2*s)
  have ha : 1 ≤ A := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => by positivity)
  let B := A ^ s⁻¹
  have hb : 1 ≤ B := Real.one_le_rpow ha (by positivity)
  have hb0 := zero_le_one.trans hb
  have he : B ^ s = A := by rw [show B = A ^ s⁻¹ from rfl,
    ← Real.rpow_mul (zero_le_one.trans ha),inv_mul_cancel₀ hs.ne',rpow_one]
  have hξ (i : Fin d) : ‖ξ i‖^2 ≤ B := by
    apply (rpow_le_rpow_iff (sq_nonneg _) hb0 hs).mp
    rw [he,Real.norm_eq_abs,← Real.rpow_natCast_mul (abs_nonneg _)]
    norm_num
    exact (Finset.single_le_sum (f := fun j => |ξ j| ^ (2*s))
      (fun j _ => by positivity) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have hx : bracket ξ ^ 2 ≤ ((d:ℝ)+1)*B := by
    rw [bracket_sq,EuclideanSpace.norm_sq_eq,add_mul,one_mul,add_comm _ B]
    refine add_le_add hb ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hξ i)
  have h := Real.rpow_le_rpow (sq_nonneg _) hx hs.le
  rw [Real.mul_rpow (by positivity) hb0,he,← Real.rpow_natCast_mul (bracket_pos _).le,
    mul_comm _ s,Real.rpow_mul_natCast (bracket_pos _).le] at h
  rw [weight_noLog]
  exact h

theorem dirDensity_sum (hs : 0 < s) (u : CField d) (ξ : Space d) :
    hDensity s 0 u ξ ≤ ((d:ℝ)+1)^s * (‖FT u ξ‖^2 + ∑ i, dirDensity s i u ξ) := by
  have h := mul_le_mul_of_nonneg_right (dirWeight_sum hs ξ) (sq_nonneg ‖FT u ξ‖)
  rw [mul_assoc,add_mul,one_mul,Finset.sum_mul] at h
  exact h

end FLRW
