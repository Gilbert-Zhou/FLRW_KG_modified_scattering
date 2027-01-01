import FLRW.LongRange.Corrected
import FLRW.LongRange.ZeroSet

/-! Extract the witnesses of the paper's conditional energy identity.
The only input from the differential equation here is the velocity relation. -/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {u : Path d} {G : ℝ → Fin d → CField d}

def quadraticAlong (M : Model d) (u : Path d) (G : ℝ → Fin d → CField d) (t : ℝ) :=
  M.E₀ t (u t) (gradNorm (G t))
def energyAlong (M : Model d) (u : Path d) (G : ℝ → Fin d → CField d) (t : ℝ) :=
  M.energy t (u t) (gradNorm (G t))
def rateAlong (M : Model d) (u : Path d) (G : ℝ → Fin d → CField d) (t : ℝ) :=
  M.energyRate t (u t) (gradNorm (G t))

structure EnergyTrace (M : Model d) (u : Path d) (G : ℝ → Fin d → CField d) : Prop where
  grad : ∀ t ≥ (0:ℝ), WeakGradient (complexify (u t).1) (G t)
  integrable : ∀ t ≥ (0:ℝ), Integrable (fun x => |(u t).1 x| ^ (M.p+1))
  ac : ACForward (M.energyAlong u G)
  deriv : ∀ᵐ t : ℝ, 0 < t → HasDerivAt (M.energyAlong u G) (M.rateAlong u G t) t

theorem energyIdentity_iff : M.EnergyIdentity u ↔ ∃ G, M.EnergyTrace u G := by
  constructor
  · rintro ⟨G,h,hac,hd⟩
    exact ⟨G,fun _ ht => (h _ ht).1,fun _ ht => (h _ ht).2,hac,
      (ae_restrict_iff' measurableSet_Ioi).mp hd⟩
  · rintro ⟨G,h⟩
    exact ⟨G,fun _ ht => ⟨h.grad _ ht,h.integrable _ ht⟩,h.ac,
      (ae_restrict_iff' measurableSet_Ioi).mpr h.deriv⟩

theorem EnergyTrace.corrected_deriv (h : M.EnergyTrace u G) (hu : M.EnergySolution u) :
    ∀ᵐ t : ℝ, 0 < t → HasDerivAt (fun y => M.corrected y (u y) (gradNorm (G y)))
      (M.correctedRate t (u t) (gradNorm (G t))) t := by
  filter_upwards [h.deriv] with t hd ht
  have hc := (hd ht).sub (hu.correction_deriv ht)
  rw [rateAlong,M.energyRate_eq ht.le] at hc
  convert hc using 1 <;> first | rfl | (unfold correctedRate; ring)

theorem EnergyTrace.zero_at (h : M.EnergyTrace u G) (hp : M.p ≤ M.pc)
    (hu : M.EnergySolution u) {x : ℝ} (hx : 0 ≤ x) (hz : M.quadraticAlong u G x = 0) :
    EqOn u 0 forwardTime := by
  have he : ContinuousOn (M.quadraticAlong u G) forwardTime := hu.E₀_cont h.grad
  have hc : ACForward (fun t => M.corrected t (u t) (gradNorm (G t))) := h.ac.sub hu.correction_ac
  have hd : ∀ᵐ t : ℝ, 0 < t → M.potentialRatio (M.quadraticAlong u G t) ≤ 1/2 →
      HasDerivAt (fun t => M.corrected t (u t) (gradNorm (G t)))
        (M.correctedRate t (u t) (gradNorm (G t))) t ∧
      |M.correctedRate t (u t) (gradNorm (G t))| ≤ M.localRateFactor *
        M.corrected t (u t) (gradNorm (G t)) := by
    filter_upwards [h.corrected_deriv hu] with t ht ht' hs
    exact ⟨ht ht',correctedRate_bound hp ht'.le (h.grad _ ht'.le) hs⟩
  have hall := energy_zero_propagation (e := M.quadraticAlong u G)
    (p := fun t => M.potentialRatio (M.quadraticAlong u G t))
    (fun _ ht => M.E₀_nonneg ht _ _) he (M.potentialRatio_cont.comp_continuousOn he)
    (fun _ _ hz => by rw [hz,potentialRatio_zero]) hc
    (fun t ht => corrected_compare hp ht (h.grad _ ht)) hd hx hz
  exact fun t ht => M.energy_zero_data ht (hall t ht)

end FLRW.Model
