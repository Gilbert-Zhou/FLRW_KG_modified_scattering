import FLRW.FourierReality
import PDE.Analysis.Fourier.WeakDerivatives

/-! Identification of the actual test-function definition with the angular derivative symbol. -/
noncomputable section
open MeasureTheory Set SobolevSpace TopologicalSpace
open scoped ContDiff Distributions
namespace FLRW

variable {d : ℕ} {u : CField d} {G : Fin d → CField d}

theorem partialR_mem (i : Fin d) {ψ : Space d → ℝ}
    (hc : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) :
    MemLp (partialR i ψ) 2 volume := by
  have h := PDE.contDiff_top_iteratedPartialDeriv hc [i]
  exact h.continuous.memLp_of_hasCompactSupport (hasCompactSupport_iteratedPartialDeriv hk [i])

theorem integrable_test_smul (u : CField d) {ψ : Space d → ℝ} (hψ : MemLp ψ 2 volume) :
    Integrable (fun x => ψ x • u x) := by
  simp only [Complex.real_smul]
  exact hψ.ofReal.integrable_mul (Lp.memLp u)

theorem weak_test_iff (i : Fin d) (u v : CField d) (ψ : Space d → ℝ)
    (hc : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) :
    (let F := fun x : Space d => partialR i ψ x • u x + ψ x • v x
     Integrable F volume ∧ (∫ x, F x) = 0) ↔
    (∫ x, u x * ((PDE.iteratedPartialDeriv [i] ψ x : ℝ) : ℂ)) =
      (-1:ℂ)^([i].length) * ∫ x, v x * (ψ x : ℂ) := by
  have h1 := integrable_test_smul u (partialR_mem i hc hk)
  have h2 := integrable_test_smul v (hc.continuous.memLp_of_hasCompactSupport hk)
  have e1 : (fun x => u x * ((PDE.iteratedPartialDeriv [i] ψ x : ℝ) : ℂ)) =
      fun x => partialR i ψ x • u x := by
    funext x
    rw [Complex.real_smul,mul_comm]
    rfl
  have e2 : (fun x => v x * (ψ x : ℂ)) = fun x => ψ x • v x := by
    funext x
    rw [Complex.real_smul,mul_comm]
  dsimp only
  have hi : Integrable (fun x => partialR i ψ x • u x + ψ x • v x) volume := h1.add h2
  rw [and_iff_right hi, integral_add h1 h2, e1,e2]
  simp only [List.length_cons,List.length_nil,zero_add,pow_one,neg_one_mul,eq_neg_iff_add_eq_zero]

theorem weakGradient_iff_weakDerivative :
    WeakGradient u G ↔ ∀ i, HasComplexWeakDerivativeOn univ [i] u (G i) := by
  have hmem (w : CField d) : MemLp w 2 (domainMeasure d univ) := by
    simpa only [domainMeasure,Measure.restrict_univ] using Lp.memLp w
  constructor
  · intro h i
    apply (hasComplexWeakDerivativeOn_iff_integral_identity (hmem u) (hmem (G i))).mpr
    intro ψ _
    rw [domainMeasure,Measure.restrict_univ]
    exact (weak_test_iff i u (G i) ψ.toFun ψ.contDiff ψ.hasCompactSupport).mp
      (h i ψ.toFun ψ.contDiff ψ.hasCompactSupport)
  · intro h i ψ hc hk
    let φ : 𝓓((⊤ : Opens (Space d)), ℝ) := ⟨ψ,hc,hk,by simp⟩
    have he := (hasComplexWeakDerivativeOn_iff_integral_identity (hmem u) (hmem (G i))).mp
      (h i) φ (subset_univ _)
    rw [domainMeasure,Measure.restrict_univ] at he
    exact (weak_test_iff i u (G i) ψ hc hk).mpr he

theorem weakGradient_iff_fourier :
    WeakGradient u G ↔ ∀ i, (fun ξ : Space d => Complex.I * (ξ i : ℂ) * FT u ξ)
      =ᵐ[volume] FT (G i) := by
  rw [weakGradient_iff_weakDerivative]
  apply forall_congr'
  intro i
  rw [hasComplexWeakDerivativeOn_iff_unitaryFourier]
  simp only [show ∀ v : CField d, PDE.Analysis.Fourier.unitaryFourier v = FT v from fun _ => rfl]
  simp

theorem WeakGradient.unique {G' : Fin d → CField d} (h : WeakGradient u G)
    (h' : WeakGradient u G') : G = G' := by
  funext i
  exact FT.injective (Lp.ext (((weakGradient_iff_fourier.mp h) i).symm.trans
    ((weakGradient_iff_fourier.mp h') i)))

end FLRW
