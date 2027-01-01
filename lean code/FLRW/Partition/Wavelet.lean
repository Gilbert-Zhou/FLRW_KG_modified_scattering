import FLRW.Partition.Decay

noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped ContDiff FourierTransform
namespace FLRW.SquarePartition
variable {d : ℕ} (P : SquarePartition d) {s b r C : ℝ} {j : ℕ} {f g : CField d} {ξ : Space d}

lemma wavelet_decay (n : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ j x,
    (1+‖x‖)^n * ‖P.wavelet j x‖ ≤ A := by
  obtain ⟨A,hA,ha⟩ := P.wavelet_power 0
  obtain ⟨B,hB,hb⟩ := P.wavelet_power n
  refine ⟨2^(n-1)*(A+B+1),by positivity,?_⟩
  intro j x
  have h := ha j x
  rw [pow_zero,one_mul] at h
  refine (mul_le_mul_of_nonneg_right (add_pow_le zero_le_one (norm_nonneg x) n)
    (norm_nonneg _)).trans ?_
  rw [mul_assoc,one_pow,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (by linarith [hb j x]) (by positivity)

lemma wavelet_point {τ : ℝ} (ht : 0 ≤ τ) (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ j x, ‖P.wavelet j x‖ * (1+‖x‖^τ) ≤
      A*(1+‖x‖)^(-((n:ℝ)-τ)) := by
  obtain ⟨A,hA,h⟩ := P.wavelet_decay n
  refine ⟨2*A,by positivity,?_⟩
  intro j x
  have hp : 0 < 1+‖x‖ := by positivity
  have h1 := Real.one_le_rpow (le_add_of_nonneg_right (norm_nonneg x) : 1 ≤ 1+‖x‖) ht
  have h2 := Real.rpow_le_rpow (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) ht
  rw [neg_sub,Real.rpow_sub hp,Real.rpow_natCast,← mul_div_assoc,le_div_iff₀ (pow_pos hp _)]
  calc
    _ = ((1+‖x‖)^n * ‖P.wavelet j x‖) * (1+‖x‖^τ) := by ring
    _ ≤ A * (2*(1+‖x‖)^τ) :=
      mul_le_mul (h j x) (by linarith) (by positivity) hA.le
    _ = _ := by ring

theorem wavelet_moment {τ : ℝ} (ht : 0 ≤ τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j, Integrable (fun x => ‖P.wavelet j x‖ * (1+‖x‖^τ)) ∧
      (∫ x, ‖P.wavelet j x‖ * (1+‖x‖^τ)) ≤ C := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((d:ℝ)+τ)
  have hf : (Module.finrank ℝ (Space d) : ℝ) < (n:ℝ)-τ := by
    simpa [Space] using (show (d:ℝ) < (n:ℝ)-τ by linarith)
  obtain ⟨A,hA,h⟩ := P.wavelet_point ht n
  let g := fun x : Space d => A*(1+‖x‖)^(-((n:ℝ)-τ))
  have hg : Integrable g := (integrable_one_add_norm (μ := volume) hf).const_mul A
  refine ⟨|∫ x, g x|+1,by positivity,?_⟩
  intro j
  have hh : Continuous (fun x => ‖P.wavelet j x‖ * (1+‖x‖^τ)) :=
    (P.wavelet_cont j).norm.mul (continuous_const.add
      (continuous_norm.rpow_const (fun _ => Or.inr ht)))
  have hi := hg.mono' hh.aestronglyMeasurable (.of_forall fun x => by
    rw [Real.norm_of_nonneg (by positivity)]
    exact h j x)
  exact ⟨hi,(integral_mono hi hg (h j)).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))⟩

lemma wavelet_integrable (j : ℕ) : Integrable (P.wavelet j) := by
  obtain ⟨_,_,h⟩ := P.wavelet_moment (τ := 0) le_rfl
  exact (h j).1.mono' (P.wavelet_cont j).aestronglyMeasurable (.of_forall fun x =>
    le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_right (by positivity)))

end FLRW.SquarePartition
