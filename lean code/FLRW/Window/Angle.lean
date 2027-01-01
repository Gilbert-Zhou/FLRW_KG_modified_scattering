import FLRW.Window.Integrand

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {x t D : ℝ} {ξ : Space d}

def slideAngle (M : Model d) (j : ℕ) (y : ℝ) (ξ : Space d) :=
  M.linearPhase 0 ξ + M.turnAngle j y (clippedRad j ξ)

lemma slideAngle_eq (M : Model d) (hy : 0 ≤ y) (hξ : ξ ∈ bandSet d j) :
    M.slideAngle j y ξ = M.linearPhase (time y) ξ - M.fastAngle y := by
  let H : ℝ → ℝ := fun t => M.linearPhase (time t) ξ - M.fastAngle t
  have hp : MapsTo (fun t => (time t,ξ)) (Icc 0 y) (halfStrip (Space d)) :=
    fun _ ht => time_nonneg ht.1
  have ht := M.linearPhase_continuous.comp
    (time_cont.prodMk (continuous_const (y:=ξ))).continuousOn hp
  simp only [Function.comp_def] at ht
  have hc : ContinuousOn H (Icc 0 y) := ht.sub M.angle_cont.continuousOn
  have hd : ∀ t ∈ Ioo 0 y, HasDerivAt H (M.detune j t (clippedRad j ξ)) t := by
    intro t ht
    have ht0 : 0 < time t := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht.1)
    have he := ((M.linearPhase_deriv ht0.le ξ).hasDerivAt
      (Ici_mem_nhds ht0)).comp t (hasDerivAt_time t)
    rw [detune,M.normOmega_eq ht.1.le hξ,mul_sub,mul_comm (exp _),mul_comm (exp _)]
    exact he.sub (M.fastAngle_deriv t)
  have hk := (M.detune_cont j).comp
    (show Continuous (fun t : ℝ => (t,clippedRad j ξ)) by fun_prop)
  simp only [Function.comp_def,Function.uncurry] at hk
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy hc hd
    (hk.intervalIntegrable _ _)
  change M.linearPhase 0 ξ + M.turnAngle j y (clippedRad j ξ) = H y
  rw [show M.turnAngle j y (clippedRad j ξ) = _ from h,
    show H 0 = M.linearPhase 0 ξ by simp [H,fastAngle]]
  ring

lemma slideAngle_cont (M : Model d) (j : ℕ) (y : ℝ) : Continuous (M.slideAngle j y) := by
  have hc := M.linearPhase_continuous.comp_continuous
    (show Continuous (fun p : Space d => ((0:ℝ),p)) by fun_prop)
    (fun _ => show (0:ℝ) ≤ 0 from le_rfl)
  simp only [Function.comp_def] at hc
  have h := (M.turnAngle_cont j).comp ((continuous_const (y:=y)).prodMk (clippedRad_cont d j))
  simp only [Function.comp_def,Function.uncurry] at h
  exact hc.add h

lemma slideAngle_even (M : Model d) (j : ℕ) (y : ℝ) (ξ : Space d) :
    M.slideAngle j y (-ξ) = M.slideAngle j y ξ := by simp [slideAngle,clippedRad]

end FLRW.Model
