import FLRW.Weak.LaplaceTests
import FLRW.WeakVelocity

/-! Spatial equation after integration against a time test. -/
noncomputable section
open Set MeasureTheory Filter Topology
open PDE.Analysis.Evolution
open scoped ContDiff
namespace FLRW
variable {d : ℕ} {u : Path d} {c V : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
  {f : ℝ → RField d}

theorem laplacian_mem {ψ : Space d → ℝ} (hc : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) :
    MemLp (laplacian ψ) 2 volume := by
  apply memLp_finsetSum Finset.univ (f := fun i => partialR i (partialR i ψ))
  intro i _
  exact (PDE.contDiff_top_iteratedPartialDeriv hc [i,i]).continuous.memLp_of_hasCompactSupport
    (SobolevSpace.hasCompactSupport_iteratedPartialDeriv hk [i,i])

def ForceSection (F : ℝ → ℝ → ℝ) (u : Path d) (f : ℝ → RField d) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), (f t : Space d → ℝ) =ᵐ[volume]
    fun x => F t ((u t).1 x)

theorem weakLaplace_of_integral {X Y : ℝ → RField d}
    (hi : IntegrableOn X (Ioi 0) volume) (hj : IntegrableOn Y (Ioi 0) volume)
    (h : ∀ ψ : Space d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ t in Ioi (0:ℝ), (∫ x, laplacian ψ x * X t x + ψ x * Y t x)) = 0) :
    WeakLaplace (∫ t in Ioi (0:ℝ), X t) (-(∫ t in Ioi (0:ℝ), Y t)) := by
  intro ψ hψ hk
  have hm : MemLp ψ 2 volume := hψ.continuous.memLp_of_hasCompactSupport hk
  have hl := laplacian_mem hψ hk
  rw [← spatial_inner hl,← spatial_inner hm,inner_neg_right,← integral_inner hi,
    ← integral_inner hj,eq_neg_iff_add_eq_zero,← integral_add
    (Integrable.const_inner (𝕜 := ℝ) _ hi) (Integrable.const_inner (𝕜 := ℝ) _ hj)]
  refine Eq.trans ?_ (h ψ hψ hk)
  apply integral_congr_ae
  filter_upwards with t
  rw [spatial_inner,spatial_inner]
  exact (integral_add (hl.integrable_mul (Lp.memLp (X t)))
    (hm.integrable_mul (Lp.memLp (Y t)))).symm

theorem test_average_lap {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcφ : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0)
    (hu : WeakSystem c (fun _ => 0) V F u) (hf : ForceSection F u f)
    (hi : IntegrableOn (fun t => φ t • (c t • (u t).1)) (Ioi 0) volume)
    (hj : IntegrableOn (fun t => deriv φ t • (u t).2 + φ t • (f t - V t • (u t).1))
        (Ioi 0) volume) :
    WeakLaplace (∫ t in Ioi (0:ℝ), φ t • (c t • (u t).1))
      (-(∫ t in Ioi (0:ℝ), deriv φ t • (u t).2 + φ t • (f t - V t • (u t).1))) := by
  apply weakLaplace_of_integral hi hj
  intro ψ hψ hk
  obtain ⟨U,G,hU,hG,_,h⟩ := hu
  have hrow := (h _ (test_tensor hφ hcφ hs hψ hk)).2
  refine Eq.trans ?_ (congrArg Neg.neg hrow.2 |>.trans neg_zero)
  rw [integral_future _ hrow.1,← integral_neg]
  apply integral_congr_ae
  filter_upwards [hU.2.2,hG.2.2,hf] with t hUt hGt hft
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards [hUt,hGt,hft,Lp.coeFn_smul (c t) (u t).1,
    Lp.coeFn_smul (φ t) (c t • (u t).1),Lp.coeFn_smul (deriv φ t) (u t).2,
    Lp.coeFn_smul (V t) (u t).1,Lp.coeFn_sub (f t) (V t • (u t).1),
    Lp.coeFn_smul (φ t) (f t - V t • (u t).1), Lp.coeFn_add (deriv φ t • (u t).2)
      (φ t • (f t - V t • (u t).1))] with x hx hy hz h1 h2 h3 h4 h5 h6 h7
  simp only [h7,Pi.add_apply,h6,h3,h2,Pi.smul_apply,h5,Pi.sub_apply,h4,h1,hz,
    smul_eq_mul,dt_tensor hφ,lap_tensor,tensorTest,hx,hy]
  ring

end FLRW
