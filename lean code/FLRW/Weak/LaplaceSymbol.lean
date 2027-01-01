import FLRW.GradientNorm
import Mathlib.Analysis.Distribution.FourierMultiplier

/-! Laplacian of an L² distribution. We account for the frequency dilation
before using the polynomial symbol on a bounded band. -/
noncomputable section
open MeasureTheory Real FourierTransform TemperedDistribution
open PDE.Analysis.Fourier
open scoped SchwartzMap Laplacian
namespace FLRW
variable {d : ℕ}

def stdLapSymbol (ξ : Space d) := (↑(-(2*π)^2 : ℝ) : ℂ) * (↑(‖ξ‖ ^ 2) : ℂ)

theorem stdLap_temperate : (stdLapSymbol (d := d)).HasTemperateGrowth := by
  unfold stdLapSymbol
  fun_prop

theorem lap_fourier (v : 𝓢'(Space d, ℂ)) :
    𝓕 (Δ v) = smulLeftCLM ℂ stdLapSymbol (𝓕 v) := by
  let g : Space d → ℂ := fun ξ => ↑(‖ξ‖ ^ 2)
  have hg : g.HasTemperateGrowth := by unfold g; fun_prop
  have he : stdLapSymbol = (↑(-(2*π)^2 : ℝ) : ℂ) • g := rfl
  rw [he,smulLeftCLM_smul hg,smul_apply,Complex.coe_smul,
    laplacian_eq_fourierMultiplierCLM,← fourierCLM_apply (R := ℂ),
    (fourierCLM ℂ 𝓢'(Space d, ℂ)).map_smul_of_tower,fourierCLM_apply,
    fourierMultiplierCLM_apply,fourier_fourierInv_eq]

theorem lap_iff_std (u v : CField d) :
    Δ (u : 𝓢'(Space d, ℂ)) = (v : 𝓢'(Space d, ℂ)) ↔
      (fun ξ => stdLapSymbol ξ • (𝓕 u : CField d) ξ) =ᵐ[volume] (𝓕 v : CField d) := by
  rw [← (fourierCLE ℂ 𝓢'(Space d, ℂ)).injective.eq_iff,fourierCLE_apply,
    fourierCLE_apply,lap_fourier,Lp.fourier_toTemperedDistribution_eq,
    Lp.fourier_toTemperedDistribution_eq]
  exact Lp.smulLeft_toTemperedDistribution_eq_iff stdLap_temperate

theorem lap_symbol_scale (ξ : Space d) :
    stdLapSymbol ((2 * π)⁻¹ • ξ) = (↑(-‖ξ‖ ^ 2) : ℂ) := by
  have hp : 0 < 2 * π := by positivity
  rw [stdLapSymbol,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
    ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  field_simp

theorem FT_dilated (u : CField d) : FT u =ᵐ[volume] fun ξ =>
    unitaryFourierFactor (Space d) • (𝓕 u : CField d) ((2*π)⁻¹ • ξ) :=
  coe_unitaryFourier u

theorem lap_iff_FT (u v : CField d) :
    Δ (u : 𝓢'(Space d, ℂ)) = (v : 𝓢'(Space d, ℂ)) ↔
      (fun ξ => (-‖ξ‖ ^ 2) • FT u ξ) =ᵐ[volume] FT v := by
  rw [lap_iff_std]
  have hc : 2 * π ≠ 0 := by positivity
  have hp : unitaryFourierFactor (Space d) ≠ 0 := unitaryFourierFactor_pos.ne'
  constructor
  · intro h
    have h' := (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hc)).ae_eq_comp h
    filter_upwards [FT_dilated u,FT_dilated v,h'] with ξ hu hv hξ
    simp only [Function.comp_apply,lap_symbol_scale,Complex.coe_smul] at hξ
    rw [hu,hv,smul_comm,hξ]
  · intro h
    have h' : (fun ξ => stdLapSymbol ((2*π)⁻¹ • ξ) • (𝓕 u : CField d) ((2*π)⁻¹ • ξ))
        =ᵐ[volume] fun ξ => (𝓕 v : CField d) ((2*π)⁻¹ • ξ) := by
      filter_upwards [h,FT_dilated u,FT_dilated v] with ξ hξ hu hv
      rw [hu,hv,smul_comm] at hξ
      rw [lap_symbol_scale,Complex.coe_smul]
      exact (smul_right_injective _ hp) hξ
    have h'' := (Measure.quasiMeasurePreserving_smul volume hc).ae_eq_comp h'
    filter_upwards [h''] with ξ hξ
    simpa only [Function.comp_apply,smul_smul,inv_mul_cancel₀ hc,one_smul] using hξ

end FLRW
