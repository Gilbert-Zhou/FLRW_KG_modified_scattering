import FLRW.Analysis.HBound
import FLRW.Weak.WeightedIntegral

/-! Strong Bochner integral estimates under an integrable high-norm majorant.
Only ambient L² measurability of the original function is needed. -/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
variable {d : ℕ} {s r : ℝ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {f : X → CField d} {g : X → ℝ}

structure HIntegrable (hw : CoerciveWeight d s r) (f : X → CField d) (μ : Measure X) : Prop where
  mem : ∀ᵐ t ∂μ, InH s r (f t)
  strong : Integrable (fun t => hCoord hw (f t)) μ

variable {hw : CoerciveWeight d s r}

theorem hIntegrable_of_bound (hw : CoerciveWeight d s r) (hf : AEStronglyMeasurable f μ)
    (hg : Integrable g μ) (hb : ∀ᵐ t ∂μ, HBound s r (f t) (g t)) : HIntegrable hw f μ := by
  refine ⟨hb.mono fun _ ht => ht.1,hg.mono' (hCoord_meas hw hf) ?_⟩
  filter_upwards [hb] with t ht
  rw [hCoord_norm hw ht.1]
  exact ht.2

lemma HIntegrable.low (h : HIntegrable hw f μ) : Integrable f μ := by
  refine ((synthesis hw).integrable_comp h.strong).congr ?_
  filter_upwards [h.mem] with t ht
  rw [hCoord_eq hw ht,synthesis_apply,synthesise_coord]

lemma HIntegrable.integral (h : HIntegrable hw f μ) :
    (∫ t, f t ∂μ) = synthesise hw (∫ t, hCoord hw (f t) ∂μ) := by
  rw [← synthesis_apply,← (synthesis hw).integral_comp_comm h.strong]
  refine integral_congr_ae ?_
  filter_upwards [h.mem] with t ht
  rw [hCoord_eq hw ht,synthesis_apply,synthesise_coord]

lemma HIntegrable.bound (h : HIntegrable hw f μ) (hg : Integrable g μ)
    (hb : ∀ᵐ t ∂μ, HBound s r (f t) (g t)) :
    HBound s r (∫ t, f t ∂μ) (∫ t, g t ∂μ) := by
  rw [h.integral]
  refine ⟨synthesise_mem _ _,?_⟩
  rw [← norm_coord (synthesise_mem hw _),coord_synthesise]
  apply norm_integral_le_of_norm_le hg
  filter_upwards [hb] with t ht
  rw [hCoord_norm hw ht.1]
  exact ht.2

theorem integral_hBound (hw : CoerciveWeight d s r) (hf : AEStronglyMeasurable f μ)
    (hg : Integrable g μ) (hb : ∀ᵐ t ∂μ, HBound s r (f t) (g t)) :
    HBound s r (∫ t, f t ∂μ) (∫ t, g t ∂μ) :=
  (hIntegrable_of_bound hw hf hg hb).bound hg hb

end FLRW
