import FLRW.Window.Facts
import FLRW.Window.Angle

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {x t D : ℝ} {ξ : Space d}

def omegaSymbol (M : Model d) (j : ℕ) (y : ℝ) (ξ : Space d) : ℂ :=
  M.normOmega j y (clippedRad j ξ)

def rateSymbol (M : Model d) (j : ℕ) (y : ℝ) (ξ : Space d) : ℂ :=
  M.normRate j y (clippedRad j ξ)

def freqOp (M : Model d) (j : ℕ) (y : ℝ) : ROp d :=
  asReal d (fm (M.omegaSymbol j y))

def freqOpRate (M : Model d) (j : ℕ) (y : ℝ) : ROp d :=
  asReal d (fm (M.rateSymbol j y))

lemma omegaSymbol_bound (M : Model d) (j : ℕ) (y : ℝ) :
    MultBound (M.omegaSymbol j y) M.omegaHi := by
  have h := (M.normOmega_cont j).comp ((continuous_const (y:=y)).prodMk (clippedRad_cont d j))
  simp only [Function.comp_def,Function.uncurry] at h
  refine ⟨(Complex.continuous_ofReal.comp h).aestronglyMeasurable,?_⟩
  filter_upwards with ξ
  rw [omegaSymbol,Complex.norm_real,Real.norm_of_nonneg (M.normOmega_nn j y _)]
  exact M.normOmega_hi j y (clippedRad_range j ξ)

lemma rateSymbol_bound (M : Model d) (j : ℕ) (y : ℝ) :
    MultBound (M.rateSymbol j y) (M.omegaHi*M.α) := by
  have h := (M.normRate_cont j).comp ((continuous_const (y:=y)).prodMk (clippedRad_cont d j))
  simp only [Function.comp_def,Function.uncurry] at h
  refine ⟨(Complex.continuous_ofReal.comp h).aestronglyMeasurable,?_⟩
  filter_upwards with ξ
  rw [rateSymbol,Complex.norm_real,Real.norm_of_nonneg (M.normRate_nn j y _)]
  exact M.normRate_le j y (clippedRad_range j ξ)

lemma freqOp_norm (M : Model d) (j : ℕ) (y : ℝ) : ‖M.freqOp j y‖ ≤ M.omegaHi := by
  rw [freqOp,asReal_norm]
  exact (M.omegaSymbol_bound j y).fm_norm M.omegaHi_pos.le

lemma freqOpRate_norm (M : Model d) (j : ℕ) (y : ℝ) :
    ‖M.freqOpRate j y‖ ≤ M.omegaHi*M.α := by
  rw [freqOpRate,asReal_norm]
  exact (M.rateSymbol_bound j y).fm_norm (mul_pos M.omegaHi_pos M.α_pos).le

lemma freqOp_symmetric (M : Model d) (j : ℕ) (y : ℝ) (u v : CField d) :
    inner ℝ (M.freqOp j y u) v = inner ℝ u (M.freqOp j y v) :=
  fm_real_inner (q:=fun ξ => M.normOmega j y (clippedRad j ξ)) (M.omegaSymbol_bound j y) u v

lemma freqOp_complex (M : Model d) (j : ℕ) (y : ℝ) (c : ℂ) (u : CField d) :
    M.freqOp j y (c • u) = c • M.freqOp j y u :=
  (fm (M.omegaSymbol j y)).map_smul c u

lemma freqOp_contract (hy : M.firstTime j ≤ y) :
    ‖(1 : ROp d) - M.omegaHi⁻¹ • M.freqOp j y‖ ≤ 1 - M.omegaLo/M.omegaHi :=
  fm_contraction (q:=fun ξ => M.normOmega j y (clippedRad j ξ)) (M.omegaSymbol_bound j y)
    M.omegaHi_pos M.omegaLo_le (fun ξ => normOmega_lo hy (clippedRad_range j ξ))
    (fun ξ => M.normOmega_hi j y (clippedRad_range j ξ))

theorem freqOp_deriv (M : Model d) (j : ℕ) (y : ℝ) :
    HasDerivAt (M.freqOp j) (M.freqOpRate j y) y := by
  have h := fm_deriv (f:=M.omegaSymbol j) (g:=M.rateSymbol j) (t:=y) (h:=fun _ => 1)
    (F:=fun t r => (M.normOmega j t r:ℂ)) (G:=fun t r => (M.normRate j t r:ℂ))
    isCompact_Icc (clippedRad_range (d:=d) j) (Complex.continuous_ofReal.comp (M.normRate_cont j))
    (fun t r => (M.normOmega_deriv j t r).ofReal_comp)
    (fun t => ⟨_,M.omegaSymbol_bound j t⟩) ⟨_,M.rateSymbol_bound j y⟩
    (fun _ _ => (one_mul _).symm) (fun _ => (one_mul _).symm) (fun _ => norm_one)
  exact (asReal d).hasFDerivAt.comp_hasDerivAt y h

end FLRW.Model
