import FLRW.Paralinear.HighDerivative

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
open Taylor
variable {d : ℕ} {C L H τ θ b γ : ℝ} {u v : CField d}

namespace Model
variable (M : Model d) {S t : ℝ}

theorem mean_rotate_cont (hu : Bounded u) :
    Continuous (fun x => M.meanField (M.R x u)) := by
  refine continuous_iff_continuousAt.mpr fun r => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h := (tendsto_iff_norm_sub_tendsto_zero.mp ((M.R_continuous hu).tendsto r)).const_mul
    (|M.κ| * M.p * (supNorm u)^M.k)
  rw [mul_zero] at h
  exact squeeze_zero (fun _ => norm_nonneg _) (fun x =>
    M.mean_lipschitz ((M.R_bounded x u).mpr hu) (M.R_supNorm _ _).le
      ((M.R_bounded r u).mpr hu) (M.R_supNorm _ _).le) h

theorem mean_tame (hs : M.CompOrder S) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 0 ≤ L → ∀ u : CField d, InH S 0 u →
      u ∈ Smoothing.ball d L → HBound S 0 (M.meanField u) (K*L^M.k*hNorm S 0 u) := by
  obtain ⟨C,hc,hC⟩ := M.polar_tame hs
  refine ⟨|M.κ| * C,by positivity,?_⟩
  intro L hL u hu hf
  obtain ⟨v,hv,hb⟩ := hC u L hL hu hf
  have he : M.meanField u = (-Complex.I * M.κ) • v := by
    apply Lp.ext
    filter_upwards [M.meanField_ae (bounded_of_ae hf hL).1,hv,
      Lp.coeFn_smul (-Complex.I * M.κ) v] with x hx hx' h
    rw [hx,h,Pi.smul_apply,hx',smul_eq_mul,resonantField]
  rw [he]
  refine (hb.smul _).mono ?_
  rw [norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact le_of_eq (by ring)

def incPhase (t : ℝ) (z : ℂ) := phase M.κ M.k t z - z
def incD (t : ℝ) (z : ℂ) := M.phaseD t z - ContinuousLinearMap.id ℝ ℂ

lemma inc_ae (t : ℝ) (u : CField d) : Acts (M.incPhase t) u (M.R t u-u) := by
  unfold Acts
  filter_upwards [M.R_ae t u,Lp.coeFn_sub (M.R t u) u] with x hx h
  rw [h,Pi.sub_apply,hx,incPhase]

end Model
end FLRW
