import FLRW.Linear.Joint
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The two generator identities on the real oscillator. -/
noncomputable section
open Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} (M : Model d) {t : ℝ}

theorem speedSq_cont : ContinuousOn M.speedSq forwardTime :=
  fun _ ht => (M.speedSq_deriv ht).continuousAt.continuousWithinAt

theorem potential_cont : ContinuousOn M.potential forwardTime :=
  continuousOn_const.add (continuousOn_const.div
    ((continuousOn_const.add continuousOn_id).pow 2)
    (fun _ ht => pow_ne_zero 2 (T_pos ht).ne'))

theorem stiffness_eq (ht : 0 ≤ t) (ξ : Space d) :
    M.stiffness t ξ = M.speedSq t * ‖ξ‖ ^ 2 + M.potential t := by
  rw [stiffness,M.omega_sq ht,potential,div_eq_mul_inv,inv_pow]
  ring

def generator (t : ℝ) (ξ : Space d) : Mat₂ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (-M.stiffness t ξ • ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem generator_apply (t : ℝ) (ξ : Space d) (x : Plane) :
    M.generator t ξ x = (x.2, -M.stiffness t ξ * x.1) := rfl

theorem generator_cont :
    ContinuousOn (fun z : ℝ × Space d => M.generator z.1 z.2) (halfStrip (Space d)) := by
  have hc : ContinuousOn (fun z : ℝ × Space d => M.stiffness z.1 z.2)
      (halfStrip (Space d)) := by
    apply ContinuousOn.congr
      (((M.speedSq_cont.comp continuousOn_fst fun _ h => h).mul
        (continuousOn_snd.norm.pow 2)).add (M.potential_cont.comp continuousOn_fst fun _ h => h))
    exact fun z hz => M.stiffness_eq hz z.2
  exact Plane.continuousOn_prod continuousOn_const (hc.neg.smul continuousOn_const)

def dEvolve (t : ℝ) (ξ : Space d) : Mat₂ :=
  (M.generator t ξ).comp (M.evolve t ξ)

def dIdentify (t : ℝ) (ξ : Space d) : Mat₂ :=
  -((M.identify t ξ).comp (M.generator t ξ))

theorem dEvolve_cont :
    ContinuousOn (fun z : ℝ × Space d => M.dEvolve z.1 z.2) (halfStrip (Space d)) :=
  M.generator_cont.clm_comp M.evolve_continuous

theorem dIdentify_cont :
    ContinuousOn (fun z : ℝ × Space d => M.dIdentify z.1 z.2) (halfStrip (Space d)) :=
  (M.identify_continuous.clm_comp M.generator_cont).neg

theorem identify_fixed_deriv (ht : 0 ≤ t) (ξ : Space d) (x : Plane) :
    HasDerivWithinAt (fun y => M.identify y ξ x) (M.dIdentify t ξ x) forwardTime t := by
  let b := M.identify t ξ x
  have hd : HasDerivWithinAt (fun y => M.evolve y ξ b) (M.generator t ξ x)
      forwardTime t := by
    have h : HasDerivWithinAt (fun y => M.evolve y ξ b)
        (M.generator t ξ (M.evolve t ξ b)) forwardTime t := M.evolve_deriv ht ξ b
    rwa [show M.evolve t ξ b = x from M.evolve_identify ht ξ x] at h
  have hc : Tendsto (fun y => M.identify y ξ) (𝓝[forwardTime \ {t}] t)
      (𝓝 (M.identify t ξ)) :=
    ((Volterra.time_slice M.identify_continuous ξ) t ht).mono sdiff_subset
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hh : Continuous (fun p : Mat₂ × Plane => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hlim := (hh.tendsto (M.identify t ξ,M.generator t ξ x)).comp
    (hc.prodMk_nhds (hasDerivWithinAt_iff_tendsto_slope.mp hd))
  refine hlim.neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp only [Function.comp_apply,slope_def_module,map_smul,map_sub,M.identify_evolve hy.1,
    b, M.evolve_identify ht,← smul_neg,neg_sub]

end FLRW.Model
