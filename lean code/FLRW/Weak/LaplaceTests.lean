import FLRW.Weak.LaplaceSymbol
import FLRW.TensorTests

/-! Equivalence between the real compact-test Laplacian and the full angular multiplier. -/
noncomputable section
open MeasureTheory Set Filter Topology LineDeriv
open scoped SchwartzMap Laplacian ContDiff
namespace FLRW
variable {d : ℕ}

theorem partialR_schwartz_map (L : ℂ →L[ℝ] ℝ) (i : Fin d) (ψ : 𝓢(Space d, ℂ)) :
    partialR i (fun x => L (ψ x)) = fun x => L (∂_{axis i} ψ x) := by
  funext x
  rw [partialR,SchwartzMap.lineDerivOp_apply_eq_fderiv]
  exact congrArg (fun A : Space d →L[ℝ] ℝ => A (axis i))
    (L.comp_hasFDerivAt ψ.differentiableAt.hasFDerivAt).fderiv

theorem laplacian_schwartz_map (L : ℂ →L[ℝ] ℝ) (ψ : 𝓢(Space d, ℂ)) (x : Space d) :
    laplacian (fun y => L (ψ y)) x = L (Δ ψ x) := by
  rw [laplacian,SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin d) ℝ),
    sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [partialR_schwartz_map,partialR_schwartz_map,EuclideanSpace.basisFun_apply]
  rfl

theorem real_test_pairing (L : ℂ →L[ℝ] ℝ) (u : RField d) (ψ : 𝓢(Space d, ℂ)) :
    L ((complexify u : 𝓢'(Space d, ℂ)) ψ) = ∫ x, L (ψ x) * u x := by
  have hi : Integrable (fun x => ψ x • complexify u x) volume :=
    (ψ.memLp 2 volume).integrable_mul (Lp.memLp _)
  rw [Lp.toTemperedDistribution_apply,← L.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [complexify_ae u] with x hx
  rw [hx,smul_eq_mul,mul_comm,← Complex.real_smul,map_smul,smul_eq_mul,mul_comm]

def WeakLaplace (u v : RField d) : Prop :=
  ∀ ψ : Space d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ x, laplacian ψ x * u x) = ∫ x, ψ x * v x

theorem WeakLaplace.tempered {u v : RField d} (h : WeakLaplace u v) :
    Δ (complexify u : 𝓢'(Space d, ℂ)) = (complexify v : 𝓢'(Space d, ℂ)) := by
  have he : Set.EqOn (fun ψ : 𝓢(Space d, ℂ) => (Δ (complexify u : 𝓢'(Space d, ℂ))) ψ)
      (complexify v : 𝓢'(Space d, ℂ))
      {ψ : 𝓢(Space d, ℂ) | HasCompactSupport (ψ : Space d → ℂ)} := by
    intro ψ hψ
    have hk : HasCompactSupport (ψ : Space d → ℂ) := hψ
    have hp (L : ℂ →L[ℝ] ℝ) :
        L ((Δ (complexify u : 𝓢'(Space d, ℂ))) ψ) = L ((complexify v : 𝓢'(Space d, ℂ)) ψ) := by
      rw [TemperedDistribution.laplacian_apply_apply,real_test_pairing,real_test_pairing]
      have he' := h (fun x => L (ψ x)) (L.contDiff.comp (ψ.smooth ⊤))
        (hk.comp_left (g := L) (map_zero _))
      simpa only [laplacian_schwartz_map] using he'
    exact Complex.ext (hp Complex.reCLM) (hp Complex.imCLM)
  have H := Continuous.ext_on SchwartzMap.dense_hasCompactSupport
    (Δ (complexify u : 𝓢'(Space d, ℂ))).continuous
    (complexify v : 𝓢'(Space d, ℂ)).continuous he
  ext ψ
  exact congrFun H ψ

theorem weakLaplace_of_tempered {u v : RField d}
    (h : Δ (complexify u : 𝓢'(Space d, ℂ)) = (complexify v : 𝓢'(Space d, ℂ))) :
    WeakLaplace u v := by
  intro ψ hc hk
  let φ : 𝓢(Space d, ℂ) :=
    (hk.comp_left (g := Complex.ofRealCLM) (by simp)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hc)
  have he := congrArg (fun S : 𝓢'(Space d, ℂ) => Complex.reCLM (S φ)) h
  rw [TemperedDistribution.laplacian_apply_apply,real_test_pairing,real_test_pairing] at he
  simp_rw [← laplacian_schwartz_map] at he
  exact he

theorem weakLaplace_iff_FT {u v : RField d} :
    WeakLaplace u v ↔
      (fun ξ => (-‖ξ‖ ^ 2) • FT (complexify u) ξ) =ᵐ[volume] FT (complexify v) := by
  rw [← lap_iff_FT]
  exact ⟨WeakLaplace.tempered,weakLaplace_of_tempered⟩

end FLRW
