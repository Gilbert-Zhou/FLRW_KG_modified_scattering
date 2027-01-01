import FLRW.Window.Rate

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {x t D : ℝ} {ξ : Space d}

lemma bandOmega_cont (M : Model d) (j : ℕ) : Continuous (Function.uncurry (M.bandOmega j)) := by
  unfold Function.uncurry bandOmega speedScale
  fun_prop

lemma normOmega_cont (M : Model d) (j : ℕ) : Continuous (Function.uncurry (M.normOmega j)) := by
  exact (continuous_snd.pow 2).div ((M.bandOmega_cont j).add continuous_const)
    (fun p => (add_pos (M.bandOmega_pos j p.1 p.2) M.mass).ne')

lemma normRate_cont (M : Model d) (j : ℕ) : Continuous (Function.uncurry (M.normRate j)) := by
  have hn : Continuous (fun p : ℝ × ℝ => M.α * M.speedScale j p.1 * p.2^2) := by
    unfold speedScale
    fun_prop
  have hd := hn.div (M.bandOmega_cont j) (fun p => (M.bandOmega_pos j p.1 p.2).ne')
  have hv := (M.normOmega_cont j).mul (hd.div ((M.bandOmega_cont j).add (continuous_const (y:=M.m)))
    (fun p => (add_pos (M.bandOmega_pos j p.1 p.2) M.mass).ne'))
  exact hv

def detune (M : Model d) (j : ℕ) (y r : ℝ) := M.oscScale j y * M.normOmega j y r

lemma detune_cont (M : Model d) (j : ℕ) : Continuous (Function.uncurry (M.detune j)) :=
  (show Continuous (fun z : ℝ × ℝ => M.oscScale j z.1) by unfold oscScale; fun_prop).mul
    (M.normOmega_cont j)

def turnAngle (M : Model d) (j : ℕ) (y r : ℝ) := ∫ t in (0:ℝ)..y, M.detune j t r

lemma turnAngle_cont (M : Model d) (j : ℕ) : Continuous (Function.uncurry (M.turnAngle j)) := by
  have h := (M.detune_cont j).comp
    (show Continuous (fun p : (ℝ × ℝ) × ℝ => (p.2,p.1.2)) by fun_prop)
  simp only [Function.comp_def,Function.uncurry] at h
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun p : ℝ × ℝ => fun t => M.detune j t p.2) (a₀:=0) (μ:=volume) h continuous_fst

lemma turnAngle_deriv (M : Model d) (j : ℕ) (y r : ℝ) :
    HasDerivAt (fun t => M.turnAngle j t r) (M.detune j y r) y := by
  have hc := (M.detune_cont j).comp (show Continuous (fun t : ℝ => (t,r)) by fun_prop)
  simp only [Function.comp_def,Function.uncurry] at hc
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

end FLRW.Model
