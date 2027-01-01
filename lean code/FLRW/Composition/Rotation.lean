import FLRW.Composition.Power

noncomputable section
open Real MeasureTheory Filter Set Topology
namespace FLRW.Model
open Taylor Radial Smoothing
variable {d : ℕ} {S A t : ℝ} {u : CField d} (M : Model d)

lemma phase_stretch (ha : 0 < A) (t : ℝ) (z : ℂ) :
    phase M.κ M.k t (A • z) = A • phase M.κ M.k (t*A^M.k) z := by
  change Radial.rotate M.k (-M.κ*t) (A • z) = A • Radial.rotate M.k (-M.κ*(t*A^M.k)) z
  rw [rotate_scale _ _ ha,mul_assoc]

theorem rotation_exact (hs : M.CompOrder S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (u : CField d) (A : ℝ), 0 ≤ A →
      InH S 0 u → u ∈ ball d A →
      HBound S 0 (M.R t u) (C * amp (-M.κ*(t*A^M.k))^S * hNorm S 0 u) := by
  obtain ⟨γ,ho,hk⟩ := hs.orders M
  obtain ⟨K,hK⟩ := phase_jet M ho.pos ho.small.le hk.le
  refine ⟨unitCost d S γ K,unitCost_nn _ _ _ _,?_⟩
  intro t u A ha hu hf
  rcases ha.eq_or_lt with rfl | hp
  · rw [ball_zero hf,R_zero_field,hNorm_zero,mul_zero]
    exact ⟨inH_zero _ _,le_of_eq (hNorm_zero _ _)⟩
  have he : ∀ z : ℂ, phase M.κ M.k t (A • z) = (A*1) • phase M.κ M.k (t*A^M.k) z := by
    intro z
    rw [mul_one,phase_stretch M hp]
  obtain ⟨v,hv,hb⟩ := (hK _).dilate ho hp zero_le_one he hu hf
  rw [hv.unique (show Acts _ u (M.R t u) from M.R_ae t u),mul_one] at hb
  exact hb

lemma amp_bound (ha : 0 ≤ A) (t : ℝ) :
    amp (-M.κ*(t*A^M.k)) ≤ (1+|M.κ|)*(1+|t| * A^M.k) := by
  rw [amp,abs_mul,abs_neg,abs_mul,abs_of_nonneg (rpow_nonneg ha _)]
  linarith [abs_nonneg M.κ,mul_nonneg (abs_nonneg t) (rpow_nonneg ha M.k)]

theorem rotation_tame (hs : M.CompOrder S) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (u : CField d) (A : ℝ), Bounded u → supNorm u ≤ A →
      InH S 0 u → HBound S 0 (M.R t u) (C * (1+|t| * A^M.k)^3 * hNorm S 0 u) := by
  obtain ⟨C,hc,hC⟩ := M.rotation_exact hs
  refine ⟨(1+C) * (1+|M.κ|)^3,by positivity,?_⟩
  intro t u A hu ha hi
  have hp := (supNorm_nonneg _).trans ha
  apply (hC _ _ _ hp hi (hu.in_ball ha)).mono
  apply mul_le_mul_of_nonneg_right _ (hNorm_nonneg _ _ _)
  have ha' := amp_one (-M.κ*(t*A^M.k))
  have he : amp (-M.κ*(t*A^M.k))^S ≤ amp (-M.κ*(t*A^M.k))^3 := by
    rw [← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le ha'
    norm_num
    linarith [(lt_min_iff.mp hs.2).1]
  rw [mul_assoc (1+C),← mul_pow]
  exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
    (he.trans (pow_le_pow_left₀ (amp_pos _).le (M.amp_bound hp t) 3))
    (rpow_nonneg (amp_pos _).le _) (by positivity)

end FLRW.Model
