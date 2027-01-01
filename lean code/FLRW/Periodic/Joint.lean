import FLRW.Periodic.Primitive

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
open Taylor
variable {d : ℕ} {A B C L t : ℝ} {W : CField d}

namespace Model
open Periodic
variable (M : Model d)


lemma spinVelocity_cont : Continuous M.spinVelocity :=
  continuous_const.mul (continuous_norm.rpow_const (fun _ => Or.inr M.k_pos.le))

lemma slowAngle_cont : Continuous (Function.uncurry M.slowAngle) :=
  continuous_fst.mul (M.spinVelocity_cont.comp continuous_snd)

lemma phase_joint_cont : Continuous (fun p : ℝ × ℂ => phase M.κ M.k p.1 p.2) := by
  simp_rw [← M.slow_to_phase]
  exact (spin_cont.comp M.slowAngle_cont).clm_apply continuous_snd

lemma angle_cont : Continuous M.fastAngle :=
  continuous_iff_continuousAt.mpr fun _ => (M.fastAngle_deriv _).continuousAt

lemma shiftedKD_cont :
    Continuous (fun p : ℝ × ℂ => M.KD p.2 (M.fastAngle p.1+M.slowAngle p.1 p.2)) := by
  have h := M.KD_cont.comp (continuous_snd.prodMk ((M.angle_cont.comp continuous_fst).add M.slowAngle_cont))
  simp only [Function.comp_def,Function.uncurry,Pi.add_apply] at h
  exact h

lemma K₂_cont : Continuous (fun p : ℝ × ℂ => M.K₂ (M.fastAngle p.1) p.1 p.2) := by
  have h := turn_cont.comp (M.slowAngle_cont.prodMk M.shiftedKD_cont)
  simp only [Function.comp_def,Function.uncurry] at h
  unfold K₂
  exact h

lemma fastD_cont : Continuous (fun p : ℝ × ℂ => M.fastD (M.fastAngle p.1) p.1 p.2) := by
  have h := M.oscillatoryD_cont.comp (M.phase_joint_cont.prodMk (M.angle_cont.comp continuous_fst))
  simp only [Function.comp_def,Function.uncurry] at h
  unfold fastD
  exact h

lemma slowD_cont : Continuous (fun p : ℝ × ℂ => M.slowD (M.fastAngle p.1) p.1 p.2) := by
  have hs := M.slowAngle_cont
  have hv := M.spinVelocity_cont.comp (continuous_snd (X := ℝ))
  have hk := M.shiftedKD_cont
  unfold slowD turnRate spinRate
  unfold Function.uncurry at hs
  refine (hv.smul M.fastD_cont).add ?_
  have hp := spin_cont.comp hs
  have hm := spin_cont.comp hs.neg
  have h1 := ((Complex.continuous_ofReal.comp hv).mul (continuous_const (y := Complex.I))).smul hp
  have h2 := ((Complex.continuous_ofReal.comp hv.neg).mul (continuous_const (y := Complex.I))).smul hm
  exact (h1.clm_comp (hk.clm_comp hm)).add (hp.clm_comp (hk.clm_comp h2))

end Model
end FLRW
