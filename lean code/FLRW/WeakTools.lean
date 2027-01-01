import FLRW.Rescaling

/-! Products of a time weight with spacetime tests supported away from t=0. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ContDiff
namespace FLRW

variable {d : ℕ}

theorem future_open (d : ℕ) : IsOpen (future d) := isOpen_lt continuous_const continuous_fst

theorem IntegralZero.congr {F G : ST d → ℝ} (hf : IntegralZero F)
    (h : EqOn F G (future d)) : IntegralZero G := by
  have hmeas := (future_open d).measurableSet
  exact ⟨hf.1.congr_fun h hmeas, (setIntegral_congr_fun hmeas h).symm.trans hf.2⟩

theorem IntegralZero.sub {F G : ST d → ℝ} (hf : IntegralZero F)
    (hg : IntegralZero G) : IntegralZero (fun z => F z - G z) := by
  refine ⟨hf.1.sub hg.1, ?_⟩
  rw [integral_sub hf.1 hg.1, hf.2, hg.2, sub_zero]

def weightTest (A : ℝ → ℝ) (ψ : ST d → ℝ) (z : ST d) := A z.1 * ψ z

theorem Test.weight {ψ : ST d → ℝ} (hψ : Test ψ) {A : ℝ → ℝ}
    (hA : ∀ t > (0 : ℝ), ContDiffAt ℝ ∞ A t) : Test (weightTest A ψ) := by
  have hs : tsupport (weightTest A ψ) ⊆ future d :=
    (tsupport_mul_subset_right (f := fun z : ST d => A z.1)).trans hψ.2.2
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,
    HasCompactSupport.mul_left (f := fun z : ST d => A z.1) hψ.2.1, hs⟩
  intro z
  by_cases hz : z ∈ future d
  · exact ((hA z.1 hz).comp z contDiffAt_fst).mul (hψ.1.contDiffAt)
  · have hzero := notMem_tsupport_iff_eventuallyEq.mp (mt (@hs z) hz)
    exact contDiffAt_const.congr_of_eventuallyEq hzero

theorem Test.dt_weight {ψ : ST d → ℝ} (hψ : Test ψ) {A : ℝ → ℝ}
    {z : ST d} {a : ℝ} (hA : HasDerivAt A a z.1) :
    dtTest (weightTest A ψ) z = a * ψ z + A z.1 * dtTest ψ z := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => ψ (t,z.2)) :=
    hψ.1.comp (contDiff_id.prodMk contDiff_const)
  have ht := (h.differentiable (by simp) z.1).hasDerivAt
  exact (hA.mul ht).deriv

theorem partialR_const_mul (i : Fin d) (a : ℝ) (ψ : Space d → ℝ) :
    partialR i (fun x => a * ψ x) = fun x => a * partialR i ψ x := by
  funext x
  by_cases ha : a = 0
  · simp [ha, partialR]
  letI : Invertible a := invertibleOfNonzero ha
  change fderiv ℝ (a • ψ) x (axis i) = a * fderiv ℝ ψ x (axis i)
  rw [fderiv_const_smul_of_invertible]
  rfl

theorem lap_weightTest (A : ℝ → ℝ) (ψ : ST d → ℝ) (z : ST d) :
    lapTest (weightTest A ψ) z = A z.1 * lapTest ψ z := by
  simp only [lapTest, weightTest, laplacian, partialR_const_mul, Finset.mul_sum]

variable {f g : ℝ → RField d} {F G : ST d → ℝ}

theorem time_continuousOn {A : ℝ → ℝ} (hA : ∀ t > (0 : ℝ), ContDiffAt ℝ ∞ A t) :
    ContinuousOn (fun z : ST d => A z.1) (future d) :=
  fun z hz => ((hA _ hz).continuousAt.comp continuousAt_fst).continuousWithinAt

theorem SectionRep.smul (hf : SectionRep f F) {A : ℝ → ℝ}
    (hA : ∀ t > (0 : ℝ), ContDiffAt ℝ ∞ A t) :
    SectionRep (fun t => A t • f t) (fun z => A z.1 * F z) := by
  have hl := hf.2.1.continuousOn_mul (time_continuousOn hA) (future_open d).isLocallyClosed
  refine ⟨hl.aestronglyMeasurable,hl,?_⟩
  filter_upwards [hf.2.2] with t ht
  filter_upwards [ht,Lp.coeFn_smul (A t) (f t)] with x hx hs
  change A t * F (t,x) = _
  rw [hs,Pi.smul_apply,smul_eq_mul]
  exact congrArg (A t * ·) hx

theorem SectionRep.add (hf : SectionRep f F) (hg : SectionRep g G) :
    SectionRep (fun t => f t + g t) (fun z => F z + G z) := by
  have hl := hf.2.1.add hg.2.1
  refine ⟨hl.aestronglyMeasurable,hl,?_⟩
  filter_upwards [hf.2.2,hg.2.2] with t ht hu
  exact (ht.add hu).trans (Lp.coeFn_add _ _).symm

end FLRW
