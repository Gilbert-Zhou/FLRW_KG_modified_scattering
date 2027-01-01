import FLRW.Analysis.ScaledEmbedding

/-! Lemma 2.1 of the extended manuscript, and the arbitrary scale version
needed for the nonlinear energy in the long-range regime. -/
noncomputable section
open Real Set MeasureTheory
namespace FLRW
variable {d : ℕ} {s q R : ℝ} {f : CField d} {G : Fin d → CField d}

theorem InH.sobolev (hf : InH s 0 f) (hq : 2 ≤ q) (hs : dimensionLoss d q < s) :
    QBound q f (sobolevFactor d s q * hNorm s 0 f) := by
  have hp := (dimensionLoss_nonneg d hq).trans hs.le
  have h := scaled_embedding hq hs zero_lt_one (norm_le_hNorm hf hp) (fun n => by
    rw [one_mul]
    exact hf.highPass hp (freq_pos _))
  rwa [one_rpow,mul_one] at h

theorem WeakGradient.sobolev (hg : WeakGradient f G) (hq : 2 ≤ q)
    (hs : dimensionLoss d q < 1) (hR : 0 < R) :
    QBound q f (sobolevFactor d 1 q * R ^ dimensionLoss d q * (‖f‖ + R⁻¹ * gradNorm G)) := by
  have hG : 0 ≤ gradNorm G := sqrt_nonneg _
  refine scaled_embedding hq hs hR (le_add_of_nonneg_right (by positivity)) ?_
  intro n
  have hn := freq_pos n
  refine (hg.highPass (mul_pos hR hn)).trans ?_
  rw [Real.rpow_neg hn.le,Real.rpow_one,mul_inv_rev, mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (inv_pos.mpr hn).le

namespace SquarePartition
variable (P : SquarePartition d)

theorem project_ae (j : ℕ) (f : CField d) :
    FT (P.project j f) =ᵐ[volume] fun ξ => P.symbol j ξ • FT f ξ := by
  rw [project,FT.apply_symm_apply]
  exact (P.band_mem _ _).coeFn_toLp

theorem project_norm_le (j : ℕ) (f : CField d) : ‖P.project j f‖ ≤ ‖f‖ := by
  rw [← FT.norm_map (P.project j f),← FT.norm_map f]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [P.project_ae j f] with ξ h
  rw [h,norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (P.abs_symbol_le _ _)

theorem project_support :
    ∃ R : ℝ, 0 < R ∧ ∀ j f, InBall (R*freq j) (P.project j f) := by
  obtain ⟨r,hr⟩ := P.low.isCompact.exists_bound_of_continuousOn (continuousOn_id : ContinuousOn (fun ξ : Space d => ξ) _)
  refine ⟨max r 2,lt_of_lt_of_le (by norm_num) (le_max_right _ _),?_⟩
  intro j f
  filter_upwards [P.project_ae j f] with ξ hξ hx
  have h : ξ ∉ tsupport (P.symbol j) := by
    intro h
    cases j with
    | zero =>
      rw [freq_zero,mul_one] at hx
      exact hx.not_ge ((hr ξ h).trans (le_max_left _ _))
    | succ j =>
      exact hx.not_ge ((P.annulus _ (Nat.succ_pos j) h).2.le.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (freq_pos _).le))
  rw [hξ,image_eq_zero_of_notMem_tsupport h,zero_smul]

theorem bernstein (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ j f, QBound q (P.project j f)
      (C * freq j ^ dimensionLoss d q * ‖P.project j f‖) := by
  obtain ⟨R,hR,h⟩ := P.project_support
  let A := bernsteinFactor d q * R ^ dimensionLoss d q
  have hb := bernsteinFactor_nonneg d q
  refine ⟨A+1, by unfold A; positivity,?_⟩
  intro j f
  have e := (h j f).bernstein (mul_pos hR (freq_pos j)).le hq
  rw [Real.mul_rpow hR.le (freq_pos j).le,← mul_assoc] at e
  exact e.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (rpow_nonneg (freq_pos j).le _)) (norm_nonneg _))

theorem bernstein_top :
    ∃ C : ℝ, 0 < C ∧ ∀ j f, Bounded (P.project j f) ∧ supNorm (P.project j f) ≤
      C * freq j ^ ((d:ℝ)/2) * ‖P.project j f‖ := by
  obtain ⟨R,hR,h⟩ := P.project_support
  let A := bernsteinConst d * R ^ ((d:ℝ)/2)
  have hb := bernsteinConst_nonneg d
  refine ⟨A+1, by unfold A; positivity,?_⟩
  intro j f
  have e := (h j f).bernstein_top (mul_pos hR (freq_pos j)).le
  rw [Real.mul_rpow hR.le (freq_pos j).le,← mul_assoc] at e
  exact ⟨e.1,e.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (rpow_nonneg (freq_pos j).le _)) (norm_nonneg _))⟩

end SquarePartition
end FLRW
