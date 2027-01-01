import FLRW.Taylor.Error

/-! The converse estimate is proved from the extended-real identity.
Neither side is assumed finite in advance. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Taylor
variable {d : ℕ} {f : Space d → ℂ} {u : CField d} {S C : ℝ}

lemma third_lower (hf : Rep u f) (i : Fin d) (hs : 0 < S) (ht : S < 3)
    (hc : 0 ≤ C) (h : energy S (triple i f) ≤ ENNReal.ofReal C) :
    Integrable (dirDensity S i u) ∧ dirEnergy S i u ≤ (moment third S)⁻¹ * C := by
  rw [(triple_realizes hf i).identity (triple_cont i hf.1) hs third_cont third_zero
    (third_int hs ht)] at h
  have hp := third_pos hs ht
  have he := mul_le_mul_right h (ENNReal.ofReal ((moment third S)⁻¹))
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hp.ne',
    ENNReal.ofReal_one,one_mul,← ENNReal.ofReal_mul (by positivity)] at he
  have hn : 0 ≤ᵐ[volume] dirDensity S i u := .of_forall (dirDensity_nonneg _ _ _)
  have hi : Integrable (dirDensity S i u) :=
    ⟨dirDensity_meas _ _ _, (hasFiniteIntegral_iff_ofReal hn).mpr
      (he.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at he
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he⟩

lemma triple_lower (hf : Rep u f) (hs : 0 < S) (ht : S < 3) (hc : 0 ≤ C)
    (h : ∀ i, energy S (triple i f) ≤ ENNReal.ofReal C) :
    InH S 0 u ∧ hNorm S 0 u ^ 2 ≤
      ((d:ℝ)+1)^S * (‖u‖^2 + (d:ℝ) * ((moment third S)⁻¹ * C)) := by
  have hv (i : Fin d) := third_lower hf i hs ht hc (h i)
  obtain ⟨hu,hh⟩ := inH_of_directions hs (fun i => (hv i).1)
  refine ⟨hu,hh.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))⟩
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hv i).2)

end FLRW.Taylor
