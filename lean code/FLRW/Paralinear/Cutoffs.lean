import FLRW.Partition.Project
import FLRW.Composition.Raise

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW

variable {d : ℕ} {C L H τ θ b γ : ℝ} {u v : CField d}


variable {R S Z : ℝ}

theorem HBound.lowPass (hu : HBound b 0 u Z) (R : ℝ) : HBound b 0 (FLRW.lowPass R u) Z := by
  have h1 : HBound b 0 (FLRW.lowPass R u) (1 * hNorm b 0 u) := by
    refine hBound_of_fourier hu.1 zero_le_one ?_
    filter_upwards [lowPass_ae R u] with ξ h
    rw [h,one_mul]
    split
    · exact le_rfl
    rw [norm_zero,mul_zero]
    exact mul_nonneg (weight_pos _ _ _).le (norm_nonneg _)
  exact h1.mono (by rw [one_mul]; exact hu.2)

theorem HBound.cutHigh (hu : HBound b 0 u Z) (ht : 0 ≤ τ) (hr : 0 < R) :
    HBound (b-τ) 0 (u-FLRW.lowPass R u) (R^(-τ)*Z) := by
  have h1 : HBound (b-τ) 0 (u-FLRW.lowPass R u) (R^(-τ)*hNorm b 0 u) := by
    refine hBound_of_fourier hu.1 (by positivity) ?_
    rw [map_sub]
    filter_upwards [lowPass_ae R u,Lp.coeFn_sub (FT u) (FT (FLRW.lowPass R u))] with ξ h he
    rw [he,Pi.sub_apply,h]
    split
    · rw [sub_self,norm_zero,mul_zero]
      have hp := weight_pos b 0 ξ
      positivity
    next h' =>
      rw [sub_zero,← mul_assoc,weight_noLog,weight_noLog,
        show b-τ = -τ + b by ring,rpow_add (bracket_pos _)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (rpow_le_rpow_of_nonpos hr ((not_le.mp h').le.trans (norm_le_bracket _)) (neg_nonpos.mpr ht))
        (rpow_nonneg (bracket_pos _).le _)) (norm_nonneg _)
  exact h1.mono (mul_le_mul_of_nonneg_left hu.2 (by positivity))

theorem HBound.raiseLow (hu : HBound b 0 u Z) (hb : b ≤ S) (hr : 1 ≤ R) :
    HBound S 0 (FLRW.lowPass R u) (2^(S-b) * R^(S-b) * Z) := by
  have hp := zero_le_one.trans hr
  apply ((lowPass_inBall R u).raise hp hb (hu.lowPass R).1).mono
  rw [← mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp]
  exact mul_le_mul (rpow_le_rpow (by positivity) (by linarith) (sub_nonneg.mpr hb))
    (hu.lowPass R).2 (hNorm_nonneg _ _ _) (by positivity)

namespace SquarePartition
variable (P : SquarePartition d) {j : ℕ}

lemma project_low_eq_zero (hj : 1 ≤ j) (u : CField d) :
    P.project j (lowPass (freq j / 2) u) = 0 := by
  apply FT.injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [P.project_ae j (lowPass (freq j / 2) u),lowPass_ae (freq j / 2) u,
    Lp.coeFn_zero ℂ 2 (volume : Measure (Space d))] with ξ h h' h0
  rw [h,h0,Pi.zero_apply,h']
  split
  · next hξ =>
    have he : ξ ∉ tsupport (P.symbol j) := fun hx => (P.annulus j hj hx).1.not_ge hξ
    rw [image_eq_zero_of_notMem_tsupport he,zero_smul]
  rw [smul_zero]

lemma project_decay (hj : 1 ≤ j) (hb : 0 ≤ b) (hu : HBound b 0 u Z) :
    ‖P.project j u‖ ≤ 2^b * freq j^(-b) * Z := by
  have hp := freq_pos j
  have h := P.project_lip j u (lowPass (freq j / 2) u)
  rw [P.project_low_eq_zero hj,sub_zero] at h
  apply (h.trans (hu.1.highPass hb (by positivity : 0 < freq j / 2))).trans
  rw [Real.div_rpow hp.le (by norm_num : (0:ℝ) ≤ 2),div_eq_mul_inv,← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    neg_neg,mul_comm (freq j^(-b))]
  exact mul_le_mul_of_nonneg_left hu.2 (by positivity)

end SquarePartition
end FLRW
