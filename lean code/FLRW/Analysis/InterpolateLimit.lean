import FLRW.Analysis.HLimits
import FLRW.Interpolation

/-! Weak convergence here always means convergence in the weaker norm L².
No compact embedding on the unbounded spatial domain is invoked. -/
noncomputable section
open Real Set Filter Topology
namespace FLRW
variable {d : ℕ} {X : Type*} {l : Filter X} {s b R : ℝ}
  {U : X → CField d} {u : CField d}

theorem hBound_interp (hs : 0 ≤ b) (hb : b < s) (hu : HBound s 0 u R) :
    HBound b 0 u (‖u‖^(1-b/s)*R^(b/s)) := by
  have hp := hs.trans_lt hb
  refine ⟨hu.1.mono hb.le le_rfl,(hInterpolation hu.1 hp ⟨hs,hb.le⟩).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hNorm_nonneg _ _ _) hu.2
    (div_nonneg hs hp.le)) (by positivity)

theorem HTendsto.of_L2 (hs : 0 ≤ b) (hb : b < s) (r : ℝ)
    (hu : HBound s 0 u R) (hU : ∀ᶠ x in l, HBound s 0 (U x) R)
    (ht : Tendsto U l (𝓝 u)) : HTendsto b r U l u := by
  obtain ⟨c,hc,hc'⟩ := exists_between hb
  have hp := hs.trans_lt hc
  have hq : 0 < 1-c/s := sub_pos.mpr ((div_lt_one (hp.trans hc')).mpr hc')
  have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp ht).rpow_const (p := 1-c/s) (Or.inr hq.le)
  rw [Real.zero_rpow hq.ne'] at h1
  have h2 := h1.mul_const ((R+R)^(c/s))
  rw [zero_mul] at h2
  suffices hi : HTendsto c 0 U l u from hi.lower hc r
  refine ⟨hu.1.lower hc' _,hU.mono (fun _ h => h.1.lower hc' _),
    squeeze_zero' (.of_forall fun _ => hNorm_nonneg _ _ _) ?_ h2⟩
  filter_upwards [hU] with x hx
  exact (hBound_interp hp.le hc' (hx.sub hu)).2

end FLRW
