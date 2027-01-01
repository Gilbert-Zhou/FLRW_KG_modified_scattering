import FLRW.Push.Test

noncomputable section
open Real MeasureTheory Filter Set Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ} {u v W : CField d} {G H : Fin d → CField d}
  {w : Space d → ℂ} {x z : Space d} {a b y t : ℝ}

namespace Model
variable {s r b η δ μ r' : ℝ} {M : Model d} {U : LowConstants} {g : Amplitude d}
variable {C D K L : ℝ} {V : Space d → Space d}
open scoped FourierTransform ContDiff
variable {φ : Space d → ℂ} {A B : Amplitude d}
variable {R ε : ℝ} {ξ : Space d}

lemma cross_bound {q : Space d → ℝ} (hm : Measurable q) (he : ∀ ξ, q (-ξ) = q ξ)
    (hi : Integrable (fun ξ => |q ξ| * ‖FT u ξ‖^2)) :
    Integrable (fun ξ => (q ξ:ℂ)*(FT u ξ * FT u (-ξ))) ∧
    ‖crossForm q u‖ ≤ ∫ ξ, |q ξ| * ‖FT u ξ‖^2 := by
  let F : Space d → ℝ := fun ξ => |q ξ| * ‖FT u ξ‖^2
  let H : Space d → ℝ := fun ξ => (F ξ+F (-ξ))/2
  have hh := even_integral (F:=F) (G:=H) hi (.of_forall fun ξ => by unfold H; ring)
  have hb (ξ : Space d) : ‖(q ξ:ℂ)*(FT u ξ * FT u (-ξ))‖ ≤ H ξ := by
    dsimp only [H,F]
    rw [he,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,← mul_add,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖FT u ξ‖-‖FT u (-ξ)‖)])
      (abs_nonneg _)
  have hf := (Lp.stronglyMeasurable (FT u)).measurable
  have hm' := (Complex.continuous_ofReal.measurable.comp hm).mul
    (hf.mul (hf.comp measurable_neg))
  refine ⟨hh.1.mono' hm'.aestronglyMeasurable (.of_forall hb),?_⟩
  exact (norm_integral_le_of_norm_le hh.1 (.of_forall hb)).trans_eq hh.2

lemma cross_weight (hu : InH μ r u) (y : ℝ) :
    Integrable (fun ξ => ((bWeight μ r y ξ^2:ℝ):ℂ)*(FT u ξ * FT u (-ξ))) := by
  have hi := bDensity_integrable hu y
  have hm : Measurable (fun ξ : Space d => bWeight μ r y ξ ^ 2) :=
    ((continuous_weight μ r).measurable.div_const _).pow_const _
  refine (cross_bound (u:=u) hm (by intro ξ; simp [bWeight]) ?_).1
  simp only [abs_of_nonneg (sq_nonneg (bWeight μ r y _))]
  exact hi

end Model
end FLRW
