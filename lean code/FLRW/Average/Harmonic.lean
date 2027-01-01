import FLRW.Average.Bounds
import FLRW.Analysis.SupNorm

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} (M : Model d) {u : CField d}

def fastField (t : ℝ) (u : CField d) := fieldOf (fun x => M.forcingPhase t (u x))

lemma fastField_ae (t : ℝ) (hu : Bounded u) : Acts (M.forcingPhase t) u (M.fastField t u) := by
  have hc : Continuous (M.forcingPhase t) := continuous_iff_continuousAt.mpr
    fun z => (M.forcing_deriv z t).continuousAt
  apply fieldOf_ae (u := u) (C := |M.lam| / M.m * supNorm u ^ M.k)
    (hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
  filter_upwards [hu.ae_le] with x hx
  exact (M.forcing_norm _ _).trans
    (M.scaled_p hx (div_nonneg (abs_nonneg _) M.mass.le))

lemma primitive_time_ae (t : ℝ) (hu : Bounded u) :
    (M.fastField t u - M.meanField u : CField d) =ᵐ[volume]
      fun x => M.oscillatory (u x) t := by
  filter_upwards [M.fastField_ae t hu,M.meanField_ae hu,
    Lp.coeFn_sub (M.fastField t u) (M.meanField u)] with x hf hm hs
  simp only [hs,Pi.sub_apply,hf,hm,oscillatory]

lemma free_ae (t : ℝ) (u : CField d) :
    ∀ᵐ x ∂volume, M.C₀ t u x = (phasor (M.m*t)*u x).re := by
  filter_upwards [realPart_ae (M.carrierWave t • u),Lp.coeFn_smul (M.carrierWave t) u]
    with x hx he
  rw [C₀,hx,he]
  rfl

lemma free_sup (t : ℝ) (hu : Bounded u) :
    Bounded (M.C₀ t u) ∧ supNorm (M.C₀ t u) ≤ supNorm u := by
  apply bounded_of_ae _ (supNorm_nonneg _)
  filter_upwards [hu.ae_le,M.free_ae t u] with x hx he
  rw [he,Real.norm_eq_abs]
  exact (massObservation_le _ _).trans hx

theorem fastField_eq (t : ℝ) (hu : Bounded u) :
    M.fastField (M.m*t) u = M.lam • M.G₀ t (M.powerField (M.C₀ t u)) := by
  let f := M.powerField (M.C₀ t u)
  have he : M.G₀ t f = (-(M.carrierWave t)⁻¹ * (Complex.I/M.m)) • complexify f := by
    simp only [G₀,Z,map_zero,zero_sub,neg_mul,neg_smul,smul_neg,mul_smul]
  change M.fastField _ _ = M.lam • M.G₀ t f
  rw [he,← real_smul_field,smul_smul]
  apply Lp.ext
  filter_upwards [M.fastField_ae (M.m*t) hu, M.free_ae t u,
    M.powerField_ae (M.free_sup t hu).1,complexify_ae f,
    Lp.coeFn_smul ((M.lam:ℂ)*(-(M.carrierWave t)⁻¹ * (Complex.I/M.m))) (complexify f)]
    with x hx hy hf hz hh
  change f x = _ at hf
  simp only [hx,hh,Pi.smul_apply,smul_eq_mul,hz,hf,hy,forcingPhase,firstHarmonic,phasor_neg]
  change _ = _ * (M.N (phasor (M.m*t)*u x).re : ℂ)
  unfold carrierWave phasor
  ring

end FLRW.Model
