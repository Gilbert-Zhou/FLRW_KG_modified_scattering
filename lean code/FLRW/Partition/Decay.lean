import FLRW.Partition.Normalized

noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped ContDiff FourierTransform
namespace FLRW.SquarePartition
variable {d : ℕ} (P : SquarePartition d) {s b r C : ℝ} {j : ℕ} {f g : CField d} {ξ : Space d}

lemma complex_integrable (j : ℕ) : Integrable (P.complexSymbol j) :=
  (P.complex_smooth j).continuous.integrable_of_hasCompactSupport (P.complex_compact j)

lemma derivative_integrable (k j : ℕ) :
    Integrable (fun x => ‖iteratedFDeriv ℝ k (P.complexSymbol j) x‖) := by
  have hc := (P.complex_smooth j).continuous_iteratedFDeriv (m := k) (by exact_mod_cast (le_top : (k:ℕ∞) ≤ ⊤))
  exact (hc.integrable_of_hasCompactSupport ((P.complex_compact j).iteratedFDeriv k)).norm

lemma derivative_integrals (k : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ j,
    (∫ x, ‖iteratedFDeriv ℝ k (P.complexSymbol j) x‖) ≤ A := by
  obtain ⟨R,_,hR⟩ := P.uniform_support
  obtain ⟨C,hc,hC⟩ := P.complex_uniform k
  let B := Metric.closedBall (0 : Space d) R
  let g := B.indicator (fun _ => C)
  have hi : Integrable g :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  refine ⟨∫ x, g x,integral_nonneg (indicator_nonneg fun _ _ => hc),?_⟩
  intro j
  apply integral_mono (P.derivative_integrable k j) hi
  intro x
  by_cases hx : x ∈ B
  · rw [show g x = C from indicator_of_mem hx _]
    exact hC _ _
  have hn : x ∉ tsupport (iteratedFDeriv ℝ k (P.complexSymbol j)) :=
    fun h => hx (hR j (tsupport_iteratedFDeriv_subset k h))
  change ‖iteratedFDeriv ℝ k (P.complexSymbol j) x‖ ≤ g x
  rw [show g x = 0 from indicator_of_notMem hx _,image_eq_zero_of_notMem_tsupport hn,norm_zero]

def wavelet (j : ℕ) : Space d → ℂ := 𝓕 (P.complexSymbol j)

lemma wavelet_cont (j : ℕ) : Continuous (P.wavelet j) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ (P.complex_integrable j)

theorem wavelet_power (n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ j x, ‖x‖ ^ n * ‖P.wavelet j x‖ ≤ A := by
  choose A hA ha using P.derivative_integrals
  let t := Finset.range (0+1) ×ˢ Finset.range (n+1)
  refine ⟨2^n * ∑ p ∈ t, A p.2,mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => hA _),?_⟩
  intro j x
  have hf (k i : ℕ) (hk : (k:ℕ∞) ≤ 0) (_ : (i:ℕ∞) ≤ ⊤) :
      Integrable (fun v => ‖v‖ ^ k * ‖iteratedFDeriv ℝ i (P.complexSymbol j) v‖) := by
    have he : k = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hk)
    simpa only [he,pow_zero,one_mul] using P.derivative_integrable i j
  have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := 0) (N := ⊤)
    (P.complex_smooth j) hf (k := 0) (n := n) (by simp) le_top x
  simp only [norm_iteratedFDeriv_zero,pow_zero,Nat.cast_zero,mul_zero,zero_add,one_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by positivity))
  intro p hp
  have he : p.1 = 0 := by simpa using (Finset.mem_product.mp hp).1
  simpa only [he,pow_zero,one_mul] using ha p.2 j

end FLRW.SquarePartition
