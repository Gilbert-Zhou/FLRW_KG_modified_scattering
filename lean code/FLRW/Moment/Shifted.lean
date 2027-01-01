import FLRW.Moment.Modulation

noncomputable section
open Real MeasureTheory Filter Set Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ} {u v W : CField d} {G H : Fin d → CField d}
  {w : Space d → ℂ} {x z : Space d} {a b y t : ℝ}

namespace Model
variable {s r b η δ μ r' : ℝ} {M : Model d} {U : LowConstants} {g : Amplitude d}
variable {C D K L : ℝ} {V : Space d → Space d}

lemma phase_factor (M : Model d) (w : Space d → ℂ) (y : ℝ) (x z : Space d) :
    phase M.κ M.k y (w (x+y⁻¹ • z)) =
      phasor (-y*M.phaseRate (w x))*
        (phasor (-M.phaseDifference w y z x)*w (x+y⁻¹ • z)) := by
  rw [← mul_assoc,← phasor_add,phaseDifference,
    show -y*M.phaseRate (w x)+ -(y*(M.phaseRate (w (x+y⁻¹ • z))-M.phaseRate (w x))) =
      -M.κ*y*‖w (x+y⁻¹ • z)‖^M.k by unfold phaseRate;ring,mul_comm]
  rfl

lemma shifted_wave_bound (M : Model d) (hw : Rep W w) (hV : Measurable V) (z : Space d) (y : ℝ) :
    ‖move (y⁻¹ • z) (M.R y W)-(osc_bound hV z).act (M.R y W)‖ ≤
      ‖(M.increment_bound hw.1 y z).act (move (y⁻¹ • z) W)-(osc_bound hV z).act W‖ := by
  have hs : (fun x => phase M.κ M.k y (w x)) =ᵐ[volume] M.R y W :=
    (hw.2.fun_comp (phase M.κ M.k y)).trans (M.R_ae y W).symm
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [move_rep (y⁻¹ • z) hs,move_rep (y⁻¹ • z) hw.2,hs,hw.2,
    (M.increment_bound hw.1 y z).ae (move (y⁻¹ • z) W),(osc_bound hV z).ae W,
    (osc_bound hV z).ae (M.R y W),
    Lp.coeFn_sub (move (y⁻¹ • z) (M.R y W)) ((osc_bound hV z).act (M.R y W)),
    Lp.coeFn_sub ((M.increment_bound hw.1 y z).act (move (y⁻¹ • z) W))
      ((osc_bound hV z).act W)] with x h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [h8,h9,Pi.sub_apply,Pi.sub_apply,h1,h5,h6,h7,h2,← h3,← h4,M.phase_factor]
  have h0 : phase M.κ M.k y (w x) = phasor (-y*M.phaseRate (w x))*w x := by
    rw [phaseRate,show -y*(M.κ*‖w x‖^M.k) = -M.κ*y*‖w x‖^M.k by ring,mul_comm]
    rfl
  rw [h0,mul_left_comm (osc _ _ _),← mul_sub,norm_mul,phasor_norm,one_mul]

theorem shifted_wave (M : Model d) (hg : WeakGradient W G) (hw : Rep W w) (z : Space d) :
    Tendsto (fun y : ℝ =>
      ‖move (y⁻¹ • z) (M.R y W) -
        (osc_bound (M.gamma_measurable W G).neg z).act (M.R y W)‖) atTop (𝓝 0) :=
  squeeze_zero (fun _ => norm_nonneg _) (M.shifted_wave_bound hw (M.gamma_measurable W G).neg z)
    (tendsto_iff_norm_sub_tendsto_zero.mp (M.translated_increment hg hw z))

lemma LowBounds.free_limit (h : M.LowBounds b U δ g W) :
    Tendsto (fun y => ‖g y-M.R y W‖) atTop (𝓝 0) :=
  squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop (0:ℝ)).mono h.error) (exp_tail U.decay_pos _)

theorem LowBounds.shifted (h : M.LowBounds b U δ g W) (hg : WeakGradient W G)
    (hw : Rep W w) (z : Space d) :
    Tendsto (fun y : ℝ => ‖move (y⁻¹ • z) (g y) -
      (osc_bound (M.gamma_measurable W G).neg z).act (M.R y W)‖) atTop (𝓝 0) := by
  have ht := h.free_limit.add (M.shifted_wave hg hw z)
  rw [zero_add] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) ht
  have hh := norm_sub_le_norm_sub_add_norm_sub (move (y⁻¹ • z) (g y))
    (move (y⁻¹ • z) (M.R y W)) ((osc_bound (M.gamma_measurable W G).neg z).act (M.R y W))
  rwa [← map_sub,LinearIsometry.norm_map] at hh

end Model
end FLRW
