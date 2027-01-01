import FLRW.Scaled.Inner

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t τ : ℝ}
  {U : LowConstants} {W u v : CField d} {P : SquarePartition d} {j : ℕ}
  {a : Amplitude d}

variable {x R : ℝ}
variable {B α ρ μ r' ξ₀ T₀ Z : ℝ} {ξ : Space d} {p : Path d} {f : Amplitude d}

/-- Exact scaled density control, including both deleted neighborhoods in the
annular approximation. The starting time may depend on the chosen radius. -/
def TightDensity (s r : ℝ) (a : Amplitude d) : Prop :=
  (∀ y ≥ (1:ℝ), InH s r (a y)) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ᶠ y : ℝ in atTop,
    (∫ ξ in innerBall d (y/R), bDensity s r y (a y) ξ) ≤ ε ∧
    (∫ ξ in (innerBall d (R*y))ᶜ, bDensity s r y (a y) ξ) ≤ ε

lemma tight_of_tails (hh : HighTail s r a) (hl : LowTail s r a)
    (ha : ∀ y ≥ (1:ℝ), InH s r (a y)) : TightDensity s r a := by
  refine ⟨ha,?_⟩
  intro ε hε
  have he := sqrt_pos_of_pos hε
  filter_upwards [hh _ he,hl _ he] with R hR hR'
  filter_upwards [hR,hR',eventually_ge_atTop (1:ℝ)] with y hy hy' hy1
  have hp := growth_pos hy1 s r
  rw [bDensity_set (ball_meas _ _) (ha y hy1),bDensity_set (ball_meas _ _).compl (ha y hy1)]
  exact ⟨(pow_le_pow_left₀ (div_nonneg (hNorm_nonneg _ _ _) hp.le) hy' 2).trans_eq
    (Real.sq_sqrt hε.le),(pow_le_pow_left₀ (div_nonneg (hNorm_nonneg _ _ _) hp.le) hy 2).trans_eq
    (Real.sq_sqrt hε.le)⟩

lemma LowBounds.tight_density (h : M.LowBounds b U δ a W) (hs : SmoothApprox s r a)
    (ha : ∀ y ≥ (1:ℝ), InH s r (a y)) (ho : Orders s r μ r') :
    TightDensity μ r' a :=
  tight_of_tails (hs.high.orders ho ha)
    (low_of_bounded ho.positive (add_nonneg U.err_pos.le (norm_nonneg W))
      (fun _ hy => h.mass_bound (zero_le_one.trans hy)) r') (fun _ hy => ho.mem (ha _ hy))

theorem ComparisonData.tight (q : M.ComparisonData P s b η U)
    (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size)
    (hp : M.BandParameters s b₁ b S γ ζ η) (hr : M.Regular s)
    (ha : M.Trajectory s r forwardTime a) (hw : InH s (r-1) W) :
    ∀ {μ r' : ℝ}, Orders s r μ r' → TightDensity μ r' a := by
  have hh := q.smooth h hs hp hr (ha.mem (show (0:ℝ) ≤ 0 from le_rfl)) hw
  exact fun _ _ ho => h.tight_density hh (fun _ hy => ha.mem (zero_le_one.trans hy)) ho

end FLRW.Model
