import FLRW.EdS.PhaseSlope
import FLRW.Flow.Rotation

/-! Distributional differentiation of W exp(i c |W|) without dividing by |W|. -/
noncomputable section
open Real MeasureTheory Filter Topology
namespace FLRW
variable {d : ℕ} {W Z : CField d} {w : Space d → ℂ} {U G : Fin d → CField d}

theorem rotate_increment (c h : ℝ) (z v : ℂ) :
    phasor (‖v‖*c) * (h⁻¹ • (v-z)) +
    phasor (‖z‖*c) * z * phaseSecant c (‖v‖ - ‖z‖) *
      (h⁻¹ • ((‖v‖:ℂ)-(‖z‖:ℂ))) =
    h⁻¹ • (phasor (‖v‖*c) * v - phasor (‖z‖*c) * z) := by
  have he := phaseSecant_diff c ‖z‖ ‖v‖
  simp only [Complex.real_smul]
  linear_combination -((↑(h⁻¹):ℂ) * z) * he

theorem WeakGradient.rotated (hw : Rep W w) (hb : Bounded W)
    (hu : WeakGradient W U) (hg : WeakGradient (modulus W) G) (c : ℝ)
    (hz : (fun x => phasor (‖w x‖*c) * w x) =ᵐ[volume] Z) :
    ∃ V, WeakGradient Z V ∧ ∀ i, ∀ᵐ x ∂volume, V i x =
      phasor (‖W x‖*c) * (U i x + Complex.I * (c:ℂ) * W x * G i x) := by
  suffices hs : ∀ i, ∃ v : CField d, Tendsto (fun h => dq i h Z) (𝓝[≠] 0) (𝓝 v) ∧
      ∀ᵐ x ∂volume, v x = phasor (‖W x‖*c) *
        (U i x + Complex.I * (c:ℂ) * W x * G i x) by
    choose V hV hV' using hs
    exact ⟨V,weakGradient_iff_dq.mpr hV,hV'⟩
  intro i
  let a := fun (h : ℝ) x => phasor (‖w (x + h • axis i)‖ * c)
  let b := fun (h : ℝ) x => phasor (‖w x‖*c) * w x *
    phaseSecant c (‖w (x + h • axis i)‖ - ‖w x‖)
  have ha (h : ℝ) : MultBound (a h) 1 := by
    refine ⟨(phasor_cont.comp (((hw.1.comp (continuous_id.add continuous_const)).norm).mul
      continuous_const)).aestronglyMeasurable,?_⟩
    exact .of_forall fun x => (phasor_norm _).le
  have hB (h : ℝ) : MultBound (b h) (supNorm W * |c|) := by
    have hc : Continuous (b h) := ((phasor_cont.comp (hw.1.norm.mul continuous_const)).mul
      hw.1).mul ((phaseSecant_cont c).comp
        ((hw.1.comp (continuous_id.add continuous_const)).norm.sub hw.1.norm))
    refine ⟨hc.aestronglyMeasurable,.of_forall fun x => ?_⟩
    dsimp only [b]
    rw [norm_mul,norm_mul,phasor_norm,one_mul]
    exact mul_le_mul (hw.norm_le hb x) (phaseSecant_bound _ _) (norm_nonneg _) (supNorm_nonneg _)
  have h₁ (x : Space d) : ContinuousAt (fun h => a h x) 0 :=
    (phasor_cont.comp ((hw.1.comp
      (continuous_const.add (continuous_id.smul continuous_const))).norm.mul continuous_const)).continuousAt
  have h₂ (x : Space d) : ContinuousAt (fun h => b h x) 0 :=
    (continuous_const.mul ((phaseSecant_cont c).comp
      ((hw.1.comp (continuous_const.add (continuous_id.smul continuous_const))).norm.sub
        continuous_const))).continuousAt
  refine ⟨(ha 0).act (U i) + (hB 0).act (G i),?_,?_⟩
  · refine ((hu.mult_limit i ha h₁).add (hg.mult_limit i hB h₂)).congr' (.of_forall fun h => ?_)
    apply Lp.ext
    filter_upwards [Lp.coeFn_add ((ha h).act (dq i h W)) ((hB h).act (dq i h (modulus W))),
      (ha h).ae (dq i h W),(hB h).ae (dq i h (modulus W)),dq_rep i h hw.2,
      dq_rep i h hw.modulus_rep.2,dq_rep i h hz] with x h₀ ha' hb' hw' hr' hz'
    rw [h₀,Pi.add_apply,ha',hb',hw',hr',hz']
    exact rotate_increment c h _ _
  filter_upwards [Lp.coeFn_add ((ha 0).act (U i)) ((hB 0).act (G i)),
    (ha 0).ae (U i),(hB 0).ae (G i),hw.2] with x h₀ ha' hb' hw'
  rw [h₀,Pi.add_apply,ha',hb']
  simp only [a,b,zero_smul,add_zero,sub_self,phaseSecant_zero,hw']
  ring

theorem Model.R_gradient (M : Model d) (hk : M.k = 1) (hw : Rep W w) (hb : Bounded W)
    (hu : WeakGradient W U) (hg : WeakGradient (modulus W) G) (y : ℝ) :
    ∃ V, WeakGradient (M.R y W) V ∧ ∀ i, ∀ᵐ x ∂volume, V i x =
      phasor (‖W x‖*(-M.κ*y)) * (U i x + Complex.I * (↑(-M.κ*y):ℂ) * W x * G i x) := by
  refine hu.rotated hw hb hg _ ?_
  filter_upwards [hw.2,M.R_ae y W] with x hx hz
  rw [hz,hx,phase,hk,rpow_one,mul_comm ‖W x‖,mul_comm (phasor _)]
  rfl

end FLRW
