import FLRW.Moment.Fatou
import FLRW.Line.Cauchy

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

lemma moment_nonneg (M : Model d) (W : CField d) (G : Fin d → CField d) (μ : ℝ) :
    0 ≤ M.moment W G μ := ENNReal.toReal_nonneg

lemma cutMoment_limit (hμ : 0 < μ) (hi : MemLp (M.momentFunction W G μ) 2 volume) :
    Tendsto (M.cutMoment W G μ) atTop (𝓝 (M.moment W G μ ^ 2)) := by
  have hh := (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi
  rw [moment,FLRW.eLpNorm_sq hi]
  unfold cutMoment
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖M.momentFunction W G μ x‖^2) ?_ ?_ hh (.of_forall (M.cutMoment_point W G hμ))
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    exact (power_integrable hR μ (M.gamma_measurable W G).neg W).aestronglyMeasurable
  filter_upwards with R
  filter_upwards with x
  rw [Real.norm_of_nonneg (mul_nonneg (powerTest_nn _ _ _) (sq_nonneg _)),
    momentFunction,Real.norm_eq_abs,sq_abs,mul_pow,mul_comm (‖W x‖^2),powerTest_even]
  exact mul_le_mul_of_nonneg_right (powerTest_le _ _ _) (sq_nonneg _)

lemma sqrt_ratio_limit {F : ℝ → ℝ} (hF : ∀ᶠ y in atTop, 0 ≤ F y)
    (hc : 0 ≤ C) (ht : Tendsto (fun y => F y ^ 2) atTop (𝓝 (C^2))) :
    Tendsto F atTop (𝓝 C) := by
  have h := ht.sqrt
  rw [Real.sqrt_sq hc] at h
  exact h.congr' (hF.mono fun _ => Real.sqrt_sq)

theorem LowBounds.momentLimit (h : M.LowBounds b U δ g W) (hg : WeakGradient W G)
    (hw : Rep W w) (ht : TightDensity μ r g) (hμ : 0 < μ) :
    Tendsto (fun y => hNorm μ r (g y) / growthFactor μ r y) atTop
      (𝓝 (M.moment W G μ)) := by
  have hi := h.finite_moment hg hw ht hμ
  refine sqrt_ratio_limit ?_ (M.moment_nonneg _ _ _)
    ((h.viaTests hg hw ht).limit (cutMoment_limit hμ hi))
  filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
  exact div_nonneg (hNorm_nonneg _ _ _) (growth_pos hy _ _).le

theorem LowBounds.all_moments (h : M.LowBounds b U δ g W) (hg : WeakGradient W G)
    (hw : Rep W w) (hn : W ≠ 0) (ht : ∀ {μ r'}, Orders s r μ r' → TightDensity μ r' g) :
    ∀ μ : ℝ, 0 < μ → μ ≤ s →
      MemLp (M.momentFunction W G μ) 2 volume ∧ 0 < M.moment W G μ := by
  intro μ hp hs
  have ho : Orders s r μ r :=
    hs.lt_or_eq.elim (fun hh => Or.inl ⟨hp,hh⟩) (fun hh => Or.inr ⟨hp,hh,le_rfl⟩)
  have hi := h.finite_moment hg hw (ht ho) hp
  exact ⟨hi,moment_pos hg hw hn hi⟩

end Model
end FLRW
