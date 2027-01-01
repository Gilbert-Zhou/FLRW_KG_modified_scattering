import FLRW.Partition.Kernel

noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped ContDiff FourierTransform
namespace FLRW.SquarePartition
variable {d : ℕ} (P : SquarePartition d) {s b r C : ℝ} {j : ℕ} {f g : CField d} {ξ : Space d}

variable {τ : ℝ}

lemma wavelet_moment' (ht : 0 ≤ τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j, Integrable (fun x => ‖P.wavelet j x‖ * ‖x‖^τ) ∧
      (∫ x, ‖P.wavelet j x‖ * ‖x‖^τ) ≤ C := by
  obtain ⟨C,hc,h⟩ := P.wavelet_moment ht
  refine ⟨C,hc,?_⟩
  intro j
  have he : (fun x => ‖P.wavelet j x‖ * ‖x‖^τ) =
      (fun x => ‖P.wavelet j x‖ * (1+‖x‖^τ)) - fun x => ‖P.wavelet j x‖ := by
    funext x
    simp only [Pi.sub_apply]
    ring
  have hi : Integrable (fun x => ‖P.wavelet j x‖ * ‖x‖^τ) := by
    rw [he]; exact (h j).1.sub (P.wavelet_integrable j).norm
  exact ⟨hi,(integral_mono hi (h j).1 (fun x => mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))).trans (h j).2⟩

lemma kernel_moment_eq (j : ℕ) (τ : ℝ) :
    (fun x => |P.kernel j x| * ‖x‖^τ) = fun x =>
      ((2*π)^τ * freq j^(-τ)) * (dilation j^d •
        (‖P.wavelet j (dilation j • x)‖ * ‖dilation j • x‖^τ)) := by
  funext x
  have hp := dilation_pos j
  have hf := freq_pos j
  rw [P.kernel_abs,norm_smul,Real.norm_of_nonneg hp.le,Real.mul_rpow hp.le (norm_nonneg _),
    smul_eq_mul,dilation,Real.div_rpow hf.le (by positivity),Real.rpow_neg hf.le]
  have h1 := Real.rpow_pos_of_pos hf τ
  have h2 : 0 < (2*π)^τ := by positivity
  field_simp

theorem kernel_moment (ht : 0 ≤ τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j, Integrable (fun x => |P.kernel j x| * ‖x‖^τ) ∧
      (∫ x, |P.kernel j x| * ‖x‖^τ) ≤ C * freq j^(-τ) := by
  obtain ⟨A,ha,h⟩ := P.wavelet_moment' ht
  refine ⟨(2*π)^τ * A,by positivity,?_⟩
  intro j
  let g := fun x => ‖P.wavelet j x‖ * ‖x‖^τ
  have hp := dilation_pos j
  have hf := freq_pos j
  have hi := (integrable_comp_smul_iff volume g hp.ne').mpr (h j).1
  rw [P.kernel_moment_eq]
  refine ⟨(hi.const_mul (dilation j^d)).const_mul _,?_⟩
  rw [integral_const_mul,integral_scaled g hp]
  exact (mul_le_mul_of_nonneg_left (h j).2 (show 0 ≤ (2*π)^τ * freq j^(-τ)
    by positivity)).trans_eq (by ring)

theorem kernel_L1 : ∃ C : ℝ, 0 < C ∧ ∀ j, (∫ x, |P.kernel j x|) ≤ C := by
  obtain ⟨C,hc,h⟩ := P.kernel_moment (τ := 0) le_rfl
  exact ⟨C,hc,fun j => by simpa using (h j).2⟩

end FLRW.SquarePartition
