import FLRW.Taylor.Constants

/-! Plancherel at each fixed translation. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Taylor
variable {d : ℕ} {i : Fin d} {u : CField d} {m : ℝ → ℂ}
  {H : Space d → ℝ → ℂ} {S : ℝ}

def energy (S : ℝ) (H : Space d → ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ z, ENNReal.ofReal (diffWeight S z * ‖H x z‖^2)

def symbolEnergy (i : Fin d) (u : CField d) (m : ℝ → ℂ) (S z : ℝ) (ξ : Space d) :=
  kernel m S (ξ i) z * ‖FT u ξ‖^2

def Realizes (i : Fin d) (u : CField d) (m : ℝ → ℂ) (H : Space d → ℝ → ℂ) : Prop :=
  ∀ z : ℝ, ∃ v : CField d, (fun x => H x z) =ᵐ[volume] v ∧
    (FT v : Space d → ℂ) =ᵐ[volume] fun ξ => m (z*ξ i) * FT u ξ

lemma symbol_meas (hm : Continuous m) (i : Fin d) (u : CField d) (S : ℝ) :
    AEStronglyMeasurable (Function.uncurry (symbolEnergy i u m S)) (volume.prod volume) := by
  have hc : Continuous (fun p : ℝ × Space d => m (p.1*p.2 i)) :=
    hm.comp (continuous_fst.mul ((PiLp.continuous_apply _ _ i).comp continuous_snd))
  have ha : AEStronglyMeasurable (fun p : ℝ × Space d => FT u p.2) (volume.prod volume) :=
    (Lp.aestronglyMeasurable _).comp_snd
  exact (((diffWeight_meas S).comp measurable_fst).aestronglyMeasurable.mul
    ((hc.norm.pow 2).aestronglyMeasurable)).mul (ha.norm.pow 2)

lemma Realizes.section_eq (h : Realizes i u m H) (S z : ℝ) :
    (∫⁻ x, ENNReal.ofReal (diffWeight S z * ‖H x z‖^2)) =
      ∫⁻ ξ, ENNReal.ofReal (symbolEnergy i u m S z ξ) := by
  obtain ⟨v,hv,hf⟩ := h z
  have he (w : CField d) :
      (∫⁻ x, ENNReal.ofReal (diffWeight S z * ‖w x‖^2)) =
        ENNReal.ofReal (diffWeight S z * ‖w‖^2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((lp_sq_integrable w).const_mul (diffWeight S z))
      (.of_forall fun _ => mul_nonneg (diffWeight_nonneg _ _) (sq_nonneg _)),
      integral_const_mul,← lp_two_sq]
  calc
    _ = ∫⁻ x, ENNReal.ofReal (diffWeight S z * ‖v x‖^2) := by
      apply lintegral_congr_ae
      filter_upwards [hv] with x hx
      simp only [hx]
    _ = ∫⁻ ξ, ENNReal.ofReal (diffWeight S z * ‖FT v ξ‖^2) := by rw [he,he,FT.norm_map]
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hf] with ξ hξ
      simp only [symbolEnergy,kernel,hξ,norm_mul,mul_pow,mul_assoc]

end FLRW.Taylor
