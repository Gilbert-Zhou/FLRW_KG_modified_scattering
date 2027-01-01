import FLRW.ScatteringDefinitions

/-! The graph is built solely from Fourier cutoffs and pointwise rotations. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace FLRW

variable {d : ℕ}

def freq (j : ℕ) : ℝ := 2 ^ j
def logScale (j : ℕ) : ℝ := 1 + Real.log (freq j)
def bandWeight (s r : ℝ) (j : ℕ) : ℝ := freq j ^ s * logScale j ^ r

/-- Includes the low pass at index 0. The annulus is open.
A rescaled derivative bound is required at every order. -/
structure SquarePartition (d : ℕ) where
  symbol : ℕ → Space d → ℝ
  smooth : ∀ j, ContDiff ℝ ∞ (symbol j)
  even : ∀ j ξ, symbol j (-ξ) = symbol j ξ
  low : HasCompactSupport (symbol 0)
  annulus : ∀ j : ℕ, 1 ≤ j → tsupport (symbol j) ⊆
    {ξ | freq j / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2 * freq j}
  uniform : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 1 ≤ j → ∀ ξ : Space d,
    ‖iteratedFDeriv ℝ k (fun x : Space d => symbol j (freq j • x)) ξ‖ ≤ C
  squares : ∀ ξ, HasSum (fun j => symbol j ξ ^ 2) 1

namespace SquarePartition

variable (P : SquarePartition d)

theorem abs_symbol_le (j : ℕ) (ξ : Space d) : |P.symbol j ξ| ≤ 1 := by
  have hh := P.squares ξ
  have h : P.symbol j ξ ^ 2 ≤ 1 := by
    rw [← hh.tsum_eq]
    exact hh.summable.le_tsum j fun _ _ => sq_nonneg _
  nlinarith [sq_nonneg (|P.symbol j ξ| - 1), sq_abs (P.symbol j ξ)]

theorem band_mem (j : ℕ) (f : CField d) :
    MemLp (fun ξ => P.symbol j ξ • FT f ξ) 2 volume := by
  apply (Lp.memLp (FT f)).of_le
  · exact (P.smooth j).continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (FT f))
  · filter_upwards with ξ
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (P.abs_symbol_le j ξ)

/-- The smooth multipliers P_j are not treated as idempotents. -/
def project (j : ℕ) (f : CField d) : CField d :=
  FT.symm ((P.band_mem j f).toLp _)

end SquarePartition

/-- Internally, index n always denotes j=n+1 in the paper. -/
def bandTerm (s r : ℝ) (X : ℕ → CField d) (n : ℕ) : ℝ :=
  bandWeight s r (n+1) ^ 2 * ‖X (n+1)‖ ^ 2

def BandFinite (s r : ℝ) (X : ℕ → CField d) : Prop := Summable (bandTerm s r X)
def bandNorm (s r : ℝ) (X : ℕ → CField d) : ℝ := Real.sqrt (∑' n, bandTerm s r X n)

namespace Model
variable (M : Model d)

def transition (j : ℕ) : ℝ := 2 * Real.log (freq j) / M.σ
def B (P : SquarePartition d) (W : CField d) (j : ℕ) : CField d :=
  P.project j (M.R (M.transition j) W)

def movingB (P : SquarePartition d) (a : Amplitude d) (y : ℝ) (j : ℕ) : CField d :=
  P.project j (M.R (-(max (y - M.transition j) 0)) (a y))

def Terminal (P : SquarePartition d) (s r b₁ : ℝ) : Domain (CField d) where
  carrier := {W | InH b₁ 0 W ∧ BandFinite s r (M.B P W)}
  dist W U := hNorm b₁ 0 (W-U) + bandNorm s r (M.B P W - M.B P U)

def PowerIn (s r : ℝ) (W : CField d) : Prop :=
  ∃ f : CField d, InH s r f ∧ ∀ᵐ x ∂volume, f x = (↑(‖W x‖ ^ M.p) : ℂ)

end Model
end FLRW
