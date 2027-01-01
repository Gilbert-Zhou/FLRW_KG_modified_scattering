import FLRW.Fractional.Equivalent

/-! Pure distributional derivatives of arbitrary integer order. -/
noncomputable section
open Real MeasureTheory SobolevSpace Set Filter Topology
namespace FLRW
variable {d n : ℕ} {s : ℝ} {u : CField d} {V : Fin d → CField d}

def PureDerivs (n : ℕ) (u : CField d) (V : Fin d → CField d) : Prop :=
  ∀ i, HasComplexWeakDerivativeOn univ (List.replicate n i) u (V i)

theorem pure_one_iff : PureDerivs 1 u V ↔ WeakGradient u V :=
  weakGradient_iff_weakDerivative.symm

def pureSymbol (n : ℕ) (i : Fin d) (u : CField d) (ξ : Space d) :=
  (Complex.I * (ξ i : ℂ)) ^ n * FT u ξ

theorem pure_iff_fourier :
    PureDerivs n u V ↔ ∀ i, pureSymbol n i u =ᵐ[volume] FT (V i) := by
  unfold PureDerivs
  apply forall_congr'
  intro i
  rw [hasComplexWeakDerivativeOn_iff_unitaryFourier]
  have he (ξ : Space d) :
      (∏ j : Fin (List.replicate n i).length,
        Complex.I * (ξ ((List.replicate n i).get j) : ℂ)) = (Complex.I * (ξ i : ℂ)) ^ n := by
    simp [List.get_eq_getElem]
  simp_rw [he]
  rfl

theorem pureSymbol_sq (n : ℕ) (i : Fin d) (u : CField d) (ξ : Space d) :
    ‖pureSymbol n i u ξ‖^2 = dirDensity n i u ξ := by
  simp only [pureSymbol,norm_mul,norm_pow,Complex.norm_I,one_pow,one_mul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,dirDensity]
  rw [← pow_mul,show 2*(n:ℝ) = ((n*2:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast]

theorem PureDerivs.density (h : PureDerivs n u V) (i : Fin d) :
    (fun ξ => ‖FT (V i) ξ‖^2) =ᵐ[volume] dirDensity n i u := by
  filter_upwards [pure_iff_fourier.mp h i] with ξ hξ
  rw [← hξ,pureSymbol_sq]

theorem PureDerivs.energy (h : PureDerivs n u V) (i : Fin d) :
    Integrable (dirDensity n i u) ∧ dirEnergy n i u = ‖V i‖^2 := by
  refine ⟨(lp_sq_integrable _).congr (h.density i),?_⟩
  rw [dirEnergy,integral_congr_ae (h.density i).symm,← lp_two_sq,FT.norm_map]

theorem pure_exists (h : ∀ i, Integrable (dirDensity n i u)) :
    ∃ V, PureDerivs n u V := by
  have hm (i : Fin d) : MemLp (pureSymbol n i u) 2 volume := by
    have hc : Continuous (fun ξ : Space d => (Complex.I * (ξ i : ℂ))^n) :=
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (PiLp.continuous_apply _ _ i))).pow _
    have he : AEStronglyMeasurable (pureSymbol n i u) volume :=
      hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
    rw [memLp_two_iff_integrable_sq_norm he]
    simp_rw [pureSymbol_sq]
    exact h i
  refine ⟨fun i => FT.symm ((hm i).toLp _),pure_iff_fourier.mpr ?_⟩
  intro i
  rw [FT.apply_symm_apply]
  exact (hm i).coeFn_toLp.symm

theorem InH.pure (h : InH s 0 u) (hn : (n:ℝ) ≤ s) :
    ∃ V, PureDerivs n u V :=
  pure_exists fun i => ((h.mono hn le_rfl).direction (by positivity) i).1

end FLRW
