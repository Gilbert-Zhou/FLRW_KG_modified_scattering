import FLRW.Weak.Coordinates
import FLRW.Linear.Propagator

/-! Identities for multiplication on the same frequency ball. -/
noncomputable section
open MeasureTheory Set Filter
namespace FLRW
variable {d : ℕ} {t : ℝ} {M : Model d} {u : Data d} {w : CField d}
  {A B D : ℝ → Space d → Mat₂}

theorem CPlane.lift_neg (A : Mat₂) (x : CPlane) :
    CPlane.lift (-A) x = -CPlane.lift A x :=
  CPlane.ext_re_im (by simp) (by simp)

theorem trunc_comp (N : ℕ) (ht : 0 ≤ t)
    (hA : ContinuousOn (fun z : ℝ × Space d => A z.1 z.2) (halfStrip (Space d)))
    (hB : ContinuousOn (fun z : ℝ × Space d => B z.1 z.2) (halfStrip (Space d)))
    (hD : ContinuousOn (fun z : ℝ × Space d => D z.1 z.2) (halfStrip (Space d)))
    (he : ∀ ξ, D t ξ = (A t ξ).comp (B t ξ)) (x : PField d) :
    trunc N D t x = trunc N A t (trunc N B t x) := by
  apply Lp.ext
  filter_upwards [trunc_ae N hD ht x,trunc_ae N hA ht (trunc N B t x),trunc_ae N hB ht x]
    with ξ h1 h2 h3
  by_cases h : ξ ∈ cutSet d N <;> simp [h1,h2,h3,h,he,CPlane.lift_comp]

theorem trunc_neg (N : ℕ) (ht : 0 ≤ t)
    (hA : ContinuousOn (fun z : ℝ × Space d => A z.1 z.2) (halfStrip (Space d)))
    (x : PField d) :
    trunc N (fun t ξ => -A t ξ) t x = -trunc N A t x := by
  apply Lp.ext
  filter_upwards [trunc_ae (A := fun t ξ => -A t ξ) N hA.neg ht x,trunc_ae N hA ht x,
    Lp.coeFn_neg (trunc N A t x)] with ξ h1 h2 h3
  rw [h1,h3,Pi.neg_apply,h2]
  by_cases h : ξ ∈ cutSet d N <;> simp [h,CPlane.lift_neg]

namespace Model

theorem trunc_dIdentify (M : Model d) (N : ℕ) (ht : 0 ≤ t) (x : PField d) :
    trunc N M.dIdentify t x = -trunc N M.identify t (trunc N M.generator t x) := by
  let D := fun t ξ => (M.identify t ξ).comp (M.generator t ξ)
  have hD : ContinuousOn (fun z : ℝ × Space d => D z.1 z.2) (halfStrip (Space d)) :=
    M.identify_continuous.clm_comp M.generator_cont
  exact (trunc_neg N ht hD x).trans (congrArg Neg.neg
    (trunc_comp N ht M.identify_continuous M.generator_cont hD (fun _ => rfl) x))

theorem trunc_dEvolve (M : Model d) (N : ℕ) (ht : 0 ≤ t) (x : PField d) :
    trunc N M.dEvolve t x = trunc N M.generator t (trunc N M.evolve t x) :=
  trunc_comp N ht M.generator_cont M.evolve_continuous M.dEvolve_cont (fun _ => rfl) x

theorem Spectral.cut_evolve (h : M.Spectral t w u) (N : ℕ) (ht : 0 ≤ t) :
    trunc N M.evolve t (ampFT w) = cutoff N (dataFT u) := by
  apply Lp.ext
  filter_upwards [trunc_ae N M.evolve_continuous ht (ampFT w),cutoff_ae N (dataFT u),
    dataFT_ae u,ampFT_ae w,h] with ξ h1 h2 h3 h4 h5
  by_cases hh : ξ ∈ cutSet d N <;> simp [h1,h2,h3,h4,h5,hh,applySymbol]

theorem Spectral.cut_identify (h : M.Spectral t w u) (N : ℕ) (ht : 0 ≤ t) :
    trunc N M.identify t (dataFT u) = cutoff N (ampFT w) := by
  apply Lp.ext
  filter_upwards [trunc_ae N M.identify_continuous ht (dataFT u),cutoff_ae N (ampFT w),
    dataFT_ae u,ampFT_ae w,h.inverse ht] with ξ h1 h2 h3 h4 h5
  by_cases hh : ξ ∈ cutSet d N <;> simp [h1,h2,h3,h4,h5,hh,applySymbol]

end Model
end FLRW
