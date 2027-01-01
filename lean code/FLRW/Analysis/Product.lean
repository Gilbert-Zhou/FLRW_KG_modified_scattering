import FLRW.Analysis.Modulus
import FLRW.Analysis.Multiplier

/-! The product rule for bounded continuous representatives. -/
noncomputable section
open Real MeasureTheory Filter Topology
namespace FLRW
variable {d : ℕ} {u v z : CField d} {f g : Space d → ℂ} {C D : ℝ}
  {U V : Fin d → CField d}

theorem Rep.multBound (hf : Rep u f) (hb : Bounded u) : MultBound f (supNorm u) :=
  ⟨hf.1.aestronglyMeasurable,.of_forall (hf.norm_le hb)⟩

theorem WeakGradient.mult_limit (hu : WeakGradient u U) (i : Fin d)
    {a : ℝ → Space d → ℂ} (ha : ∀ t, MultBound (a t) C)
    (hc : ∀ x, ContinuousAt (fun t => a t x) 0) :
    Tendsto (fun h => (ha h).act (dq i h u)) (𝓝[≠] 0) (𝓝 ((ha 0).act (U i))) :=
  (ha 0).tendsto ha (.of_forall fun x => (hc x).continuousWithinAt) (hu.dq_tendsto i)

theorem WeakGradient.product (hu : WeakGradient u U) (hv : WeakGradient v V)
    (hf : Rep u f) (hg : Rep v g) (hbf : Bounded u) (hbg : Bounded v)
    (hz : (fun x => f x * g x) =ᵐ[volume] z) :
    WeakGradient z (fun i => (hf.multBound hbf).act (V i) + (hg.multBound hbg).act (U i)) := by
  apply weakGradient_iff_dq.mpr
  intro i
  let a := fun (h : ℝ) (x : Space d) => f (x + h • axis i)
  have ha (h : ℝ) : MultBound (a h) (supNorm u) :=
    ⟨(hf.1.comp (continuous_id.add continuous_const)).aestronglyMeasurable,
      .of_forall fun _ => hf.norm_le hbf _⟩
  have hc (x : Space d) : ContinuousAt (fun t => a t x) 0 :=
    (hf.1.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousAt
  have he : (ha 0).act (V i) = (hf.multBound hbf).act (V i) := by
    apply Lp.ext
    filter_upwards [(ha 0).ae (V i),(hf.multBound hbf).ae (V i)] with x h₁ h₂
    simp [h₁,h₂,a]
  have ht := (hv.mult_limit i ha hc).add
    (hu.mult_limit i (a := fun _ => g) (fun _ => hg.multBound hbg)
      (fun _ => continuousAt_const))
  rw [he] at ht
  refine ht.congr' (.of_forall fun h => ?_)
  apply Lp.ext
  filter_upwards [Lp.coeFn_add ((ha h).act (dq i h v))
      ((hg.multBound hbg).act (dq i h u)),(ha h).ae (dq i h v),
    (hg.multBound hbg).ae (dq i h u),dq_rep i h hf.2,dq_rep i h hg.2,dq_rep i h hz]
    with x h₀ h₁ h₂ h₃ h₄ h₅
  rw [h₀,Pi.add_apply,h₁,h₂,h₃,h₄,h₅]
  simp only [a,Complex.real_smul]
  ring

end FLRW
