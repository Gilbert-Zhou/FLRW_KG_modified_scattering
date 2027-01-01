import FLRW.Partition.Wavelet
import FLRW.Analysis.Translation

noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped ContDiff FourierTransform
namespace FLRW.SquarePartition
variable {d : ℕ} (P : SquarePartition d) {s b r C : ℝ} {j : ℕ} {f g : CField d} {ξ : Space d}

open scoped ComplexConjugate

lemma wavelet_inv (j : ℕ) : 𝓕⁻ (P.complexSymbol j) = P.wavelet j := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  simp only [P.complex_even,wavelet]

lemma wavelet_real (j : ℕ) (x : Space d) : ((P.wavelet j x).re : ℂ) = P.wavelet j x := by
  apply Complex.conj_eq_iff_re.mp
  calc
    _ = 𝓕⁻ (P.complexSymbol j) x := by
      rw [wavelet,Real.fourier_eq,Real.fourierInv_eq,← integral_conj]
      apply integral_congr_ae
      filter_upwards with ξ
      rw [Circle.smul_def,Circle.smul_def,smul_eq_mul,smul_eq_mul,map_mul,
        Circle.starRingEnd_addChar,neg_neg,P.complex_eq,Complex.conj_ofReal]
    _ = _ := by rw [P.wavelet_inv]

def dilation (j : ℕ) := freq j/(2*π)

lemma dilation_pos (j : ℕ) : 0 < dilation j := div_pos (freq_pos _) (by positivity)

lemma integral_scaled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Space d → E) {R : ℝ} (h : 0 < R) :
    (∫ x : Space d, R^d • g (R • x)) = ∫ x, g x := by
  rw [integral_smul,Measure.integral_comp_smul volume g R]
  have he : Module.finrank ℝ (Space d) = d := by simp [Space]
  rw [he,abs_of_pos (by positivity),smul_smul,mul_inv_cancel₀ (by positivity),one_smul]

def kernel (j : ℕ) (x : Space d) : ℝ :=
  dilation j ^ d * (P.wavelet j (dilation j • x)).re

theorem kernel_cont (j : ℕ) : Continuous (P.kernel j) :=
  by
    have h : Continuous (fun x : Space d => dilation j • x) := by fun_prop
    exact continuous_const.mul (Complex.continuous_re.comp ((P.wavelet_cont j).comp h))

lemma kernel_eq (j : ℕ) (x : Space d) :
    (P.kernel j x : ℂ) = dilation j ^ d • P.wavelet j (dilation j • x) := by
  rw [kernel,Complex.ofReal_mul,P.wavelet_real,Complex.real_smul]

lemma kernel_abs (j : ℕ) (x : Space d) :
    |P.kernel j x| = dilation j ^ d * ‖P.wavelet j (dilation j • x)‖ := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,P.kernel_eq,norm_smul,
    Real.norm_of_nonneg (pow_pos (dilation_pos j) _).le]

lemma kernel_integrable (j : ℕ) : Integrable (P.kernel j) := by
  have h := (integrable_comp_smul_iff volume (P.wavelet j) (dilation_pos j).ne').mpr
    (P.wavelet_integrable j)
  exact h.re.const_mul _

lemma kernel_invert (j : ℕ) (ξ : Space d) :
    (∫ x, phasor (inner ℝ ξ ((dilation j)⁻¹ • x)) * P.wavelet j x) = ↑(P.symbol j ξ) := by
  have h := (P.complex_smooth j).continuous.fourierInv_fourier_eq
    (P.complex_integrable j) (P.wavelet_integrable j)
  have hi := congrFun h ((freq j)⁻¹ • ξ)
  rw [Real.fourierInv_eq',P.complex_eq,normalized,smul_inv_smul₀ (freq_pos j).ne'] at hi
  refine Eq.trans ?_ hi
  apply integral_congr_ae
  filter_upwards with x
  rw [real_inner_smul_right,real_inner_smul_right,real_inner_comm ξ x,dilation,inv_div,
    div_eq_mul_inv,← mul_assoc,phasor,smul_eq_mul]
  rfl

theorem kernel_char (j : ℕ) (ξ : Space d) :
    (∫ x, phasor (inner ℝ ξ x) * ↑(P.kernel j x)) = ↑(P.symbol j ξ) := by
  rw [← P.kernel_invert j ξ,← integral_scaled
    (fun x => phasor (inner ℝ ξ ((dilation j)⁻¹ • x)) * P.wavelet j x) (dilation_pos j)]
  apply integral_congr_ae
  filter_upwards with x
  rw [inv_smul_smul₀ (dilation_pos j).ne',P.kernel_eq,mul_smul_comm]

end FLRW.SquarePartition
