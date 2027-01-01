import FLRW.Periodic.DFAlgebra
import FLRW.Periodic.Joint
import FLRW.Periodic.Size

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
open Taylor
variable {d : ℕ} {A B C L t : ℝ} {W : CField d}


lemma slice_cont {E F G : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
    {f : E × F → G} (h : Continuous f) (x : E) : Continuous (fun z => f (x,z)) :=
  h.comp (continuous_const.prodMk continuous_id)

namespace Model
open Periodic
variable (M : Model d)

def primOp (W : CField d) (t : ℝ) : ROp d := df (M.K₂ (M.fastAngle t) t) W
def fastOp (W : CField d) (t : ℝ) : ROp d := df (M.fastD (M.fastAngle t) t) W
def slowOp (W : CField d) (t : ℝ) : ROp d := df (M.slowD (M.fastAngle t) t) W

theorem primOp_deriv (hW : Bounded W) (t : ℝ) :
    HasDerivAt (M.primOp W) ((M.m*exp t) • M.fastOp W t + M.slowOp W t) t := by
  let F := fun y => M.K₂ (M.fastAngle y) y
  let G := fun y z => (M.m*exp y) • M.fastD (M.fastAngle y) y z + M.slowD (M.fastAngle y) y z
  have hs : Continuous (fun p : ℝ × ℂ => M.m*exp p.1) :=
    continuous_const.mul continuous_fst.rexp
  have hg : Continuous (Function.uncurry G) := (hs.smul M.fastD_cont).add M.slowD_cont
  have hd : ∀ x z, HasDerivAt (fun y => F y z) (G x z) x :=
    fun x z => M.K₂_deriv (M.fastAngle_deriv x) z
  have h := df_deriv (F := F) hW (fun x => slice_cont M.K₂_cont x) hg hd t
  have he : df (G t) W = (M.m*exp t) • M.fastOp W t + M.slowOp W t := by
    have hf : Continuous (M.fastD (M.fastAngle t) t) := slice_cont M.fastD_cont t
    have hl : Continuous (M.slowD (M.fastAngle t) t) := slice_cont M.slowD_cont t
    exact (df_add hW (hf.const_smul (M.m*exp t)) hl).trans
      (congrArg (fun T => T+M.slowOp W t) (df_smul hW hf _))
  rw [he] at h
  exact h

lemma primOp_le (hW : Bounded W) (hL : supNorm W ≤ L) (t : ℝ) :
    ‖M.primOp W t‖ ≤ M.bandPrimConst * L^M.k := by
  have hl := (supNorm_nonneg _).trans hL
  have hp := M.bandPrimConst_pos
  refine df_bound hW hL (slice_cont M.K₂_cont t) (by positivity) ?_
  exact fun z hz => (M.K₂_le _ _ z).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (norm_nonneg _) hz M.k_pos.le) hp.le)

lemma slowOp_le (hW : Bounded W) (hL : supNorm W ≤ L) (t : ℝ) :
    ‖M.slowOp W t‖ ≤ M.bandSlowConst * (L^M.k)^2 := by
  have hl := (supNorm_nonneg _).trans hL
  have hp := M.bandSlowConst_pos
  refine df_bound hW hL (slice_cont M.slowD_cont t) (by positivity) ?_
  exact fun z hz => (M.slowD_le _ _ z).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (rpow_le_rpow (norm_nonneg _) hz M.k_pos.le) 2) hp.le)

end Model
end FLRW
