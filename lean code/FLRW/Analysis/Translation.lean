import FLRW.Analysis.Dominated
import FLRW.Analysis.Holder
import FLRW.Flow.Harmonic
import PDE.Analysis.Lp.Translation

/-! Forward increments and angular frequency ξ. -/
noncomputable section
open Real MeasureTheory Filter Topology PDE.Analysis PDE.Analysis.Fourier
namespace FLRW
variable {d : ℕ} {u : CField d}

def move (h : Space d) : CField d →ₗᵢ[ℂ] CField d := translateL2 ℂ (-h)

theorem move_ae (h : Space d) (u : CField d) :
    (move h u : Space d → ℂ) =ᵐ[volume] fun x => u (x+h) := by
  simpa only [move,sub_neg_eq_add] using translateL2_ae_eq ℂ (-h) u

theorem move_rep {f : Space d → ℂ} (h : Space d) (hf : f =ᵐ[volume] u) :
    (move h u : Space d → ℂ) =ᵐ[volume] fun x => f (x+h) :=
  (move_ae h u).trans
    ((measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp hf.symm)

theorem move_continuous (u : CField d) : Continuous (fun h => move h u) :=
  (continuous_translateL2 ℂ u).comp continuous_neg

theorem invIntegral_move (x h : Space d) (g : Space d → ℂ) :
    unitaryFourierInvIntegral g (x+h) = unitaryFourierInvIntegral
      (fun ξ => phasor (inner ℝ ξ h) * g ξ) x := by
  unfold unitaryFourierInvIntegral
  refine congrArg (fun a : ℂ => unitaryFourierFactor (Space d) • a) ?_
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [smul_eq_mul,inner_add_right,phasor,Complex.ofReal_add,add_mul,Complex.exp_add,
    mul_assoc]

theorem move_ft_L1 (h : Space d) (hi : Integrable ((FT u) : Space d → ℂ)) :
    (FT (move h u) : Space d → ℂ) =ᵐ[volume]
      fun ξ => phasor (inner ℝ ξ h) * FT u ξ := by
  let f := fun ξ => phasor (inner ℝ ξ h) * FT u ξ
  have hi' : Integrable f := inverse_integrable hi h
  have hm : MemLp f 2 volume := by
    apply (Lp.memLp (FT u)).of_le hi'.aestronglyMeasurable
    filter_upwards with ξ
    simp [f]
  have he : move h u = FT.symm (hm.toLp f) := by
    apply Lp.ext
    refine (move_rep h (representative_ae hi)).trans (EventuallyEq.trans ?_
      (unitaryFourierInvIntegral_eq_L2_ae hi' _ hm.coeFn_toLp.symm))
    filter_upwards with x
    exact invIntegral_move x h (FT u)
  rw [he,FT.apply_symm_apply]
  exact hm.coeFn_toLp

theorem move_ft (h : Space d) (u : CField d) :
    (FT (move h u) : Space d → ℂ) =ᵐ[volume]
      fun ξ => phasor (inner ℝ ξ h) * FT u ξ := by
  have ht : Tendsto (fun n : ℕ => FT (move h (lowPass n u))) atTop (𝓝 (FT (move h u))) :=
    (FT.continuous.tendsto _).comp (((move h).continuous.tendsto _).comp (tendsto_lowPass u))
  obtain ⟨k,hk,hk'⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have he : ∀ᵐ ξ ∂volume, ∀ n : ℕ, FT (move h (lowPass n u)) ξ =
      phasor (inner ℝ ξ h) * (if ‖ξ‖ ≤ (n:ℝ) then FT u ξ else 0) := by
    apply ae_all_iff.mpr
    intro n
    filter_upwards [move_ft_L1 h ((lowPass_inBall n u).fourier_L1 (by positivity)).1,
      lowPass_ae n u] with ξ h₁ h₂
    rw [h₁,h₂]
  filter_upwards [he,hk'] with ξ hh hx
  refine tendsto_nhds_unique hx (tendsto_const_nhds.congr' ?_)
  filter_upwards [(tendsto_natCast_atTop_atTop.comp hk.tendsto_atTop).eventually
    (eventually_ge_atTop ‖ξ‖)] with n hn
  change ‖ξ‖ ≤ (k n : ℝ) at hn
  rw [hh,ite_eq_left hn]

end FLRW
