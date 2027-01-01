import FLRW.Branch.Low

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
variable {X Y : Data d}

lemma proj_estimate (he : M.AmplitudeOf p g) (hy : 1 ≤ y) (hr : 0 ≤ R)
    (hu : InH μ r (g y)) :
    hNorm μ r (M.projError (time y) (g y) (M.v p (time y))) / growthFactor μ r y ≤
      √2*M.posConstant*((1+R)*(y*exp (-M.ν*y))*(hNorm μ r (g y)/growthFactor μ r y)) +
      √2*M.posConstant*(hNorm μ r (spectralPiece (innerBall d (R*y))ᶜ (g y)) /
        growthFactor μ r y) := by
  have h₀ := zero_le_one.trans hy
  have ht := time_nonneg h₀
  obtain ⟨ha,hs⟩ := (linearAt_iff ht).mp (he y h₀)
  have hc := M.linearData_spec ht (clip_bound (R*y) ha).1
  have h1 := hc.position_low hy hr hu
  have h2 : InH μ r (g y-clip (R*y) (g y)) :=
    hu.sub (piece_bound (ball_meas _ _) hu).1
  have h3 := h1.add ((hs.sub hc).position_zero ht h2)
  rw [M.projError_add,clip,piece_compl (ball_meas _ _)] at h3
  exact (div_le_div_of_nonneg_right h3.2 (growth_pos hy μ r).le).trans_eq (by ring)

lemma LowBounds.proj_small (h : M.LowBounds b U δ g W) (hg : WeakGradient W G)
    (hw : Rep W w) (ht : TightDensity μ r g) (hμ : 0 < μ) (R : ℝ) :
    Tendsto (fun y => √2*M.posConstant*((1+R)*(y*exp (-M.ν*y))*
      (hNorm μ r (g y)/growthFactor μ r y))) atTop (𝓝 0) := by
  have hl := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ M.ν_pos
  simp only [rpow_one] at hl
  simpa only [mul_zero,zero_mul] using
    (((hl.const_mul (1+R)).mul (h.momentLimit hg hw ht hμ)).const_mul (√2*M.posConstant))

end Model
end FLRW
