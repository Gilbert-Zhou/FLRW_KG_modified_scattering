import FLRW.Sobolev

/-! Quadratic densities used in Plancherel estimates and the action. -/
noncomputable section
open MeasureTheory
namespace FLRW
variable {d : ℕ} {s r : ℝ} {f : CField d}

@[simp] theorem bracket_neg (ξ : Space d) : bracket (-ξ) = bracket ξ := by
  simp [bracket]

@[simp] theorem weight_neg (s r : ℝ) (ξ : Space d) : weight s r (-ξ) = weight s r ξ := by
  simp [weight]

def hDensity (s r : ℝ) (f : CField d) (ξ : Space d) : ℝ :=
  weight s r ξ ^ 2 * ‖FT f ξ‖ ^ 2

theorem hDensity_eq (s r : ℝ) (f : CField d) (ξ : Space d) :
    hDensity s r f ξ = ‖weighted s r f ξ‖ ^ 2 := by
  rw [hDensity,weighted,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

theorem hDensity_nonneg (s r : ℝ) (f : CField d) (ξ : Space d) :
    0 ≤ hDensity s r f ξ := mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem inH_iff_density : InH s r f ↔ Integrable (hDensity s r f) := by
  rw [InH,memLp_two_iff_integrable_sq_norm (weighted_measurable _ _ _)]
  simp_rw [show hDensity s r f = fun ξ => ‖weighted s r f ξ‖ ^ 2 from
    funext (hDensity_eq _ _ _)]

theorem InH.integrable_density (hf : InH s r f) : Integrable (hDensity s r f) :=
  inH_iff_density.mp hf

theorem lp_two_sq {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g : Lp E 2 μ) :
    ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem hNorm_sq (hf : InH s r f) : hNorm s r f ^ 2 = ∫ ξ, hDensity s r f ξ := by
  rw [← norm_coord hf,lp_two_sq]
  apply integral_congr_ae
  filter_upwards [coord_ae hf] with ξ hξ
  rw [hξ,hDensity_eq]

theorem even_integral {F G : Space d → ℝ}
    (hF : Integrable F) (h : ∀ᵐ ξ ∂volume, 2 * G ξ = F ξ + F (-ξ)) :
    Integrable G ∧ (∫ ξ, G ξ) = ∫ ξ, F ξ := by
  have hi : Integrable (fun ξ => F (-ξ)) :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hF
  have he : G =ᵐ[volume] fun ξ => (F ξ + F (-ξ)) / 2 := by
    filter_upwards [h] with ξ hξ
    linarith
  refine ⟨((hF.add hi).div_const (2:ℝ)).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_div,integral_add hF hi,integral_neg_eq_self F]
  ring

end FLRW
