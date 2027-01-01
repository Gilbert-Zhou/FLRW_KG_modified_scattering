import FLRW.Branch.Speed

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

lemma speed_mem (he : M.AmplitudeOf p g) (hy : 1 ≤ y) (hu : InH (μ+1/2) r (g y)) :
    InH μ r (complexify (M.v p (time y)).2) := by
  have hs := (speed_estimate he hy hu).1.add
    (M.D₀_mem (time y) (hu.lower (show μ < μ+1/2 by linarith) r))
  rwa [sub_add_cancel] at hs

lemma LowBounds.speed_error (h : M.LowBounds b U δ g W) (hg : WeakGradient W G)
    (hw : Rep W w) (he : M.AmplitudeOf p g)
    (ht : TightDensity (μ+1/2) r g) (hμ : 0 < μ) :
    Tendsto (fun y => hNorm μ r (complexify (M.v p (time y)).2 -
      complexify (M.D₀ (time y) (g y)))/growthFactor μ r y) atTop (𝓝 0) := by
  have hl := M.speed_factor.mul (h.momentLimit hg hw ht (by positivity))
  rw [zero_mul] at hl
  refine squeeze_zero' ?_ ?_ hl
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
    exact div_nonneg (hNorm_nonneg _ _ _) (growth_pos hy _ _).le
  filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
  exact speed_bound he hy (ht.1 y hy)

theorem LowBounds.speed_limit (h : M.LowBounds b U δ g W) (hg : WeakGradient W G)
    (hw : Rep W w) (he : M.AmplitudeOf p g)
    (ht : ∀ {μ r'}, Orders s r μ r' → TightDensity μ r' g)
    (ho : Orders (s-1/2) r μ r') :
    (∀ y ≥ (1:ℝ), InH μ r' (complexify (M.v p (time y)).2)) ∧
    Tendsto (fun y => hNorm μ r' (complexify (M.v p (time y)).2)/growthFactor μ r' y)
      atTop (𝓝 (M.m*M.moment W G μ / √2)) := by
  have hh := ht ho.raise_half
  have hi := ht ho.below_half
  have hm := fun y hy => speed_mem he hy (hh.1 y hy)
  refine ⟨hm,transfer_limit (A:=fun y => complexify (M.v p (time y)).2)
    (B:=fun y => complexify (M.D₀ (time y) (g y))) ?_
    (h.D₀_limit hg hw hi ho.positive) (h.speed_error hg hw he hh ho.positive)⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
  exact ⟨hm y hy,M.D₀_mem _ (hi.1 y hy)⟩

end Model
end FLRW
