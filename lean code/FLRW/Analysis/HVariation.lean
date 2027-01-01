import FLRW.Analysis.HIntegral

noncomputable section
open Real Filter Set Topology MeasureTheory
namespace FLRW
variable {d : ℕ} {s r : ℝ} {E : Type*} [MeasurableSpace E] {μ : Measure E}
  {f g : E → CField d} {hw : CoerciveWeight d s r}

lemma HIntegrable.norm (hf : HIntegrable hw f μ) :
    Integrable (fun t => hNorm s r (f t)) μ := by
  refine hf.strong.norm.congr ?_
  filter_upwards [hf.mem] with t ht
  exact hCoord_norm hw ht

lemma HIntegrable.sub (hf : HIntegrable hw f μ) (hg : HIntegrable hw g μ) :
    HIntegrable hw (fun t => f t-g t) μ := by
  apply hIntegrable_of_bound hw (hf.low.sub hg.low).aestronglyMeasurable
    (hf.norm.add hg.norm)
  filter_upwards [hf.mem,hg.mem] with t ht ht'
  exact ht.bound.sub ht'.bound

lemma HIntegrable.intervalBound (hf : HIntegrable hw f μ) (S : Set E) :
    HBound s r (∫ t in S, f t ∂μ) (∫ t, hNorm s r (f t) ∂μ) := by
  refine (integral_hBound hw hf.low.integrableOn.aestronglyMeasurable
    hf.norm.integrableOn ?_).mono
      (setIntegral_le_integral hf.norm (.of_forall fun _ => hNorm_nonneg _ _ _))
  filter_upwards [ae_restrict_of_ae hf.mem] with t ht
  exact ht.bound

lemma HIntegrable.diffBound (hf : HIntegrable hw f μ) (hg : HIntegrable hw g μ) (S : Set E) :
    HBound s r ((∫ t in S, f t ∂μ)-(∫ t in S, g t ∂μ))
      (∫ t, hNorm s r (f t-g t) ∂μ) := by
  rw [← integral_sub hf.low.integrableOn hg.low.integrableOn]
  exact (hf.sub hg).intervalBound S

end FLRW
