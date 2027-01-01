import FLRW.Branch.Split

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

lemma LowBounds.proj_limit (h : M.LowBounds b U δ g W) (hg : WeakGradient W G)
    (hw : Rep W w) (ht : TightDensity μ r g) (hμ : 0 < μ) (he : M.AmplitudeOf p g) :
    Tendsto (fun y => hNorm μ r (complexify (M.v p (time y)).1-
      complexify (M.C₀ (time y) (g y)))/growthFactor μ r y) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc : 0 ≤ √2*M.posConstant := mul_nonneg (sqrt_nonneg _) M.posConstant_nonneg
  have hc' := add_pos_of_nonneg_of_pos hc one_pos
  obtain ⟨R,hr,hR⟩ := ((ht.outer _ (div_pos (half_pos hε) hc')).and
    (eventually_ge_atTop (0:ℝ))).exists
  filter_upwards [hr,eventually_ge_atTop (1:ℝ),
    (h.proj_small hg hw ht hμ R).eventually (gt_mem_nhds (half_pos hε))] with y hy hy1 hl
  have hb := (le_div_iff₀' hc').mp hy
  have hn := div_nonneg (hNorm_nonneg μ r (spectralPiece (innerBall d (R*y))ᶜ (g y)))
    (growth_pos hy1 μ r).le
  have hp := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hn).trans hb
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (hNorm_nonneg _ _ _) (growth_pos hy1 μ r).le),
    ← map_sub]
  exact (proj_estimate he hy1 hR (ht.1 y hy1)).trans_lt
    ((add_lt_add_of_lt_of_le hl hp).trans_eq (add_halves ε))

theorem LowBounds.position_limit (h : M.LowBounds b U δ g W) (hg : WeakGradient W G)
    (hw : Rep W w) (ht : TightDensity μ r g) (hμ : 0 < μ) (he : M.AmplitudeOf p g) :
    Tendsto (fun y => hNorm μ r (complexify (M.v p (time y)).1)/growthFactor μ r y)
      atTop (𝓝 (M.moment W G μ / √2)) := by
  refine transfer_limit (A:=fun y => complexify (M.v p (time y)).1)
    (B:=fun y => complexify (M.C₀ (time y) (g y))) ?_
    (h.C₀_limit hg hw ht hμ) (h.proj_limit hg hw ht hμ he)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
  have hp := zero_le_one.trans hy
  exact ⟨((he.at_time hp).position (time_nonneg hp) (ht.1 y hy)).1,
    (M.free_HBound _ (ht.1 y hy).bound).1⟩

end Model
end FLRW
