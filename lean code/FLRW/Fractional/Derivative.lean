import FLRW.Fractional.Pure

/-! Combining a whole number of weak derivatives with a positive fractional increment. -/
noncomputable section
open Real MeasureTheory Filter Topology
namespace FLRW
variable {d n : ℕ} {ρ : ℝ} {u : CField d} {V : Fin d → CField d}

theorem PureDerivs.shift_density (h : PureDerivs n u V) (hp : 0 ≤ ρ) (i : Fin d) :
    dirDensity ρ i (V i) =ᵐ[volume] dirDensity (n+ρ) i u := by
  filter_upwards [h.density i] with ξ hx
  rw [dirDensity,hx,dirDensity,dirDensity,← mul_assoc,← Real.rpow_add_of_nonneg
    (abs_nonneg _) (by positivity) (by positivity),
    show 2*ρ+2*(n:ℝ) = 2*(n+ρ) by ring]

theorem PureDerivs.diff_iff (h : PureDerivs n u V) (hp : 0 < ρ) (hq : ρ < 1) (i : Fin d) :
    Integrable (diffForm ρ i (V i)) ↔ Integrable (dirDensity (n+ρ) i u) := by
  rw [diff_integrable_iff hp hq]
  exact ⟨fun hi => hi.congr (h.shift_density hp.le i),
    fun hi => hi.congr (h.shift_density hp.le i).symm⟩

theorem PureDerivs.diff_integral (h : PureDerivs n u V) (hp : 0 < ρ) (hq : ρ < 1)
    {i : Fin d} (hi : Integrable (diffForm ρ i (V i))) :
    (∫ z, diffForm ρ i (V i) z) = diffConst ρ * dirEnergy (n+ρ) i u := by
  rw [FLRW.diff_integral hp hq hi,integral_congr_ae (h.shift_density hp.le i)]
  rfl

theorem PureDerivs.diff_sum (h : PureDerivs n u V) (hp : 0 < ρ) (hq : ρ < 1)
    (hi : ∀ i, Integrable (diffForm ρ i (V i))) :
    (∑ i, ∫ z, diffForm ρ i (V i) z) = diffConst ρ * ∑ i, dirEnergy (n+ρ) i u := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => h.diff_integral hp hq (hi i)

theorem PureDerivs.diff_characterization (h : PureDerivs n u V) (hp : 0 < ρ) (hq : ρ < 1) :
    InH (n+ρ) 0 u ↔ ∀ i, Integrable (diffForm ρ i (V i)) := by
  constructor
  · intro hu i
    exact (h.diff_iff hp hq i).mpr (hu.direction (by positivity) i).1
  intro hi
  exact (inH_of_directions (by positivity : 0 < (n:ℝ)+ρ)
    (fun i => (h.diff_iff hp hq i).mp (hi i))).1

theorem inH_iff_differences (n : ℕ) (hp : 0 < ρ) (hq : ρ < 1) :
    InH (n+ρ) 0 u ↔ ∃ V, PureDerivs n u V ∧ ∀ i, Integrable (diffForm ρ i (V i)) := by
  constructor
  · intro hu
    obtain ⟨V,h⟩ := hu.pure (n := n) (le_add_of_nonneg_right hp.le)
    exact ⟨V,h,(h.diff_characterization hp hq).mp hu⟩
  rintro ⟨V,h,hi⟩
  exact (h.diff_characterization hp hq).mpr hi

end FLRW
