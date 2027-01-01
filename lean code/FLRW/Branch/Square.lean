import FLRW.Push.Limit
import FLRW.Analysis.HBound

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
open scoped ComplexConjugate

lemma real_quad (p : CPlane) :
    2*‖p.1‖^2 = quad p +
      ((p.1-Complex.I*p.2) * conj (p.1+Complex.I*p.2)).re := by
  simp [quad,Complex.sq_norm,Complex.normSq_apply]
  ring

lemma real_density (u : CField d) (μ r y : ℝ) :
    ∀ᵐ ξ ∂volume, 2*bDensity μ r y (complexify (realPart u)) ξ =
      bWeight μ r y ξ^2 * quad (ampPair u ξ) +
      (((bWeight μ r y ξ^2:ℝ):ℂ)*(FT u ξ*FT u (-ξ))).re := by
  filter_upwards [ampPair_id u] with ξ hx
  have he := real_quad (ampPair u ξ)
  rw [← hx.1,← hx.2,starRingEnd_self_apply] at he
  rw [bDensity,mul_left_comm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,← mul_add]
  exact congrArg (fun t => bWeight μ r y ξ^2*t) he

lemma real_square (hu : InH μ r u) (y : ℝ) :
    2*(hNorm μ r (complexify (realPart u))/growthFactor μ r y)^2 =
      (hNorm μ r u/growthFactor μ r y)^2 + (fullCross μ r y u).re := by
  have hi := cross_weight hu y
  have he := ampPair_even_weight u (fun ξ => bWeight μ r y ξ^2)
    (fun ξ => by simp [bWeight]) (bDensity_integrable hu y)
  rw [← bDensity_mass hu.bound.re.1,← bDensity_mass hu,← integral_const_mul,
    integral_congr_ae (real_density u μ r y)]
  erw [integral_add he.1 hi.re,he.2,
    integral_re hi]
  rfl

lemma fullCross_smul (u : CField d) (c : ℂ) (μ r y : ℝ) :
    fullCross μ r y (c • u) = c^2 * fullCross μ r y u := by
  unfold fullCross crossForm
  rw [← integral_const_mul,FT.map_smul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c (FT u),ae_neg (Lp.coeFn_smul c (FT u))] with ξ h1 h2
  rw [h1,h2,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

end Model
end FLRW
