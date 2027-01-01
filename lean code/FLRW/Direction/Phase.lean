import FLRW.Direction.Transfer
import FLRW.Flow.Radial
import FLRW.TerminalDefinitions
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

noncomputable section
open Real MeasureTheory Filter Set Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ} {u v W : CField d} {G H : Fin d → CField d}
  {w : Space d → ℂ} {x z : Space d} {a b y t : ℝ}

lemma dirGrad_axis (G : Fin d → CField d) (i : Fin d) :
    dirGrad G (axis i) = G i := by
  simp [dirGrad,axis,ite_smul]

lemma inner_axis (z : Space d) (i : Fin d) : inner ℝ z (axis i) = z i := by
  rw [axis,EuclideanSpace.inner_single_right,conj_trivial,one_mul]

lemma complex_real_inner (z w : ℂ) : inner ℝ z w = (star z*w).re := by
  rw [mul_comm]
  rfl

namespace Model
variable (M : Model d)

/-- Real phase of the asymptotic rotation before the factor -y. -/
def phaseRate (w : ℂ) : ℝ := M.κ * ‖w‖^M.k

lemma phaseRate_cont : Continuous M.phaseRate :=
  continuous_const.mul (continuous_norm.rpow_const (fun _ => Or.inr M.k_pos.le))

lemma gamma_measurable (W : CField d) (G : Fin d → CField d) :
    Measurable (M.Gamma W G) := by
  have hm := (Lp.stronglyMeasurable W).measurable
  refine Measurable.ite (measurableSet_eq_fun hm measurable_const) measurable_const ?_
  refine (WithLp.measurable_toLp _ _).comp (Measurable.of_eval ?_)
  intro i
  have hg := (Lp.stronglyMeasurable (G i)).measurable
  exact (measurable_const.mul (hm.norm.pow_const _)).mul
    (Complex.continuous_re.measurable.comp ((continuous_star.measurable.comp hm).mul hg))

lemma moment_measurable (W : CField d) (G : Fin d → CField d) (μ : ℝ) :
    Measurable (M.momentFunction W G μ) :=
  (Lp.stronglyMeasurable W).measurable.norm.mul ((M.gamma_measurable W G).norm.pow_const _)

lemma gamma_apply (h : W x ≠ 0) (G : Fin d → CField d) (i : Fin d) :
    M.Gamma W G x i = M.κ * M.radial (W x) (G i x) := by
  rw [Gamma,ite_eq_right h,PiLp.toLp_apply,M.radial_apply,complex_real_inner,k,
    show M.p-1-2=M.p-3 by ring]
  ring

lemma gamma_inner (h : W x ≠ 0) (G : Fin d → CField d) (z : Space d) :
    inner ℝ (M.Gamma W G x) z =
      M.κ*M.radial (W x) (∑ i, (z i : ℂ)*G i x) := by
  simp only [PiLp.inner_apply,Real.inner_apply,M.gamma_apply h,← Complex.real_smul,
    map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem phaseRate_deriv (hg : WeakGradient W G) (hw : Rep W w) (z : Space d) :
    ∀ᵐ x ∂volume, w x ≠ 0 → HasDerivAt (fun t : ℝ => M.phaseRate (w (x+t • z)))
      (inner ℝ (M.Gamma W G x) z) 0 := by
  filter_upwards [hg.along hw z,hw.2,dirGrad_ae G z] with x h h1 h2 hx
  have hn : W x ≠ 0 := by rwa [← h1]
  have h' := ((M.hasFDerivAt_norm_k (show w (x+(0:ℝ) • z) ≠ 0 by simpa using hx)).comp_hasDerivAt 0 h).const_mul M.κ
  rw [M.gamma_inner hn,← h2,← h1]
  simpa only [phaseRate,zero_smul,add_zero,Function.comp_def] using h'

end Model
end FLRW
