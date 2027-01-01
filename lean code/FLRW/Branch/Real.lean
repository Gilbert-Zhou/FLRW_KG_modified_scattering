import FLRW.Branch.Square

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

theorem LowBounds.twisted_cross (h : M.LowBounds b U δ g W) (hg : WeakGradient W G)
    (hw : Rep W w) (ht : TightDensity μ r g) (hc : ∀ y, ‖c y‖ = 1) :
    Tendsto (fun y => (fullCross μ r y (c y • g y)).re) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y => fullCross μ r y (c y • g y)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [fullCross_smul,norm_mul,norm_pow,hc,one_pow,one_mul]
    exact tendsto_zero_iff_norm_tendsto_zero.mp (h.crossVanish hg hw ht)
  exact (Complex.continuous_re.tendsto 0).comp h1

theorem LowBounds.real_limit (h : M.LowBounds b U δ g W) (hg : WeakGradient W G)
    (hw : Rep W w) (ht : TightDensity μ r g) (hμ : 0 < μ) (hc : ∀ y, ‖c y‖ = 1) :
    Tendsto (fun y => hNorm μ r (complexify (realPart (c y • g y)))/growthFactor μ r y)
      atTop (𝓝 (M.moment W G μ / √2)) := by
  have hl := (((h.momentLimit hg hw ht hμ).pow 2).add (h.twisted_cross hg hw ht hc)).div_const 2
  rw [add_zero] at hl
  refine sqrt_ratio_limit ?_ (div_nonneg (M.moment_nonneg _ _ _) (sqrt_nonneg _)) ?_
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
    exact div_nonneg (hNorm_nonneg _ _ _) (growth_pos hy _ _).le
  rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  refine hl.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
  have hi := ht.1 y hy
  have hh := real_square (hi.smul (c y)) y
  rw [hNorm_smul hi,hc,one_mul] at hh
  rw [← hh,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

end Model
end FLRW
