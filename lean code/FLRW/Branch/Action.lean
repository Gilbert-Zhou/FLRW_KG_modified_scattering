import FLRW.Branch.Quad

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
variable {p : Path d} {c : ℝ → ℂ}

def actionGap (M : Model d) (t : ℝ) := 2*(M.actionError*(T t)⁻¹)*(M.actionBound+2)

lemma Spectral.action_point {X : Data d} (he : M.Spectral t u X)
    (ht : 0 ≤ t) (μ r : ℝ) :
    ∀ᵐ ξ ∂volume, |M.actionDensity μ r t X ξ-pairDensity μ r (unpack u) ξ| ≤
      M.actionGap t * pairDensity μ r (unpack u) ξ := by
  filter_upwards [he] with ξ hξ
  rw [M.actionDensity_eq,hξ,applySymbol,M.cost_eq ht,← CPlane.lift_comp,pairDensity,
    ← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),mul_left_comm (M.actionGap t)]
  exact mul_le_mul_of_nonneg_left (lift_rot_gap (M.actionForward_bound ht ξ)
    (M.actionForward_error ht ξ) (ampPair u ξ)) (sq_nonneg _)

lemma Spectral.action_gap {X : Data d} (he : M.Spectral t u X)
    (ht : 0 ≤ t) (hu : InH μ r u) :
    |M.action μ r t X ^ 2 - hNorm μ r u ^ 2| ≤ M.actionGap t * hNorm μ r u ^ 2 := by
  have hi := he.inAction ht hu
  rw [action_sq hi,← hu.pair_energy,← integral_sub hi hu.pair_integrable,
    ← integral_const_mul]
  unfold InAction at hi
  exact (abs_integral_le_integral_abs).trans (integral_mono_ae
    (hi.sub hu.pair_integrable).abs
    (hu.pair_integrable.const_mul _) (he.action_point ht _ _))

lemma actionGap_limit (M : Model d) :
    Tendsto (fun y => M.actionGap (time y)) atTop (𝓝 0) := by
  have ht := ((exp_tail (show (0:ℝ) < 1 by norm_num) M.actionError).const_mul 2).mul_const
    (M.actionBound+2)
  simpa only [actionGap,T_time,neg_mul,one_mul,exp_neg,mul_zero,zero_mul] using ht

lemma AmplitudeOf.at_time (he : M.AmplitudeOf p g) (hy : 0 ≤ y) :
    M.Spectral (time y) (g y) (M.v p (time y)) :=
  ((linearAt_iff (time_nonneg hy)).mp (he y hy)).2

end Model
end FLRW
