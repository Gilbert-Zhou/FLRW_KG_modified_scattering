import FLRW.EdS.Errors
import FLRW.Flow.Peak

/-! A common branch at every time, including the zero set. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace FLRW.Model
variable {M : Model 3} {C δ : ℝ} {u : Path 3} {W : CField 3}

theorem eds_carrier (hk : M.k = 1) (hκ : M.κ = edsKappa M.m M.lam) (t : ℝ) (z : ℂ) :
    (phasor (M.peakAngle t z) * z).re =
    ‖z‖ * cos (M.m*t - edsKappa M.m M.lam * ‖z‖ * ell t + z.arg) := by
  have hp : (‖z‖:ℂ) * phasor z.arg = z := Complex.norm_mul_exp_arg_mul_I z
  have hx : (phasor (M.peakAngle t z) * z).re =
      ‖z‖ * (phasor (M.peakAngle t z + z.arg)).re := by
    rw [← Complex.re_ofReal_mul,phasor_add,mul_left_comm,hp]
  rw [hx,show M.peakAngle t z = M.m*t - edsKappa M.m M.lam * ‖z‖ * ell t by
    rw [peakAngle,hk,hκ,rpow_one]; ring,phasor_eq]
  simp [-Complex.ofReal_cos,-Complex.ofReal_sin]

theorem eds_rep {w e : Space 3 → ℂ} (hh : M.h = 1) {t : ℝ} (ht : 0 ≤ t) (hw : Rep W w)
    (he : Rep (complexify ((M.v u t).1 - M.C₀ t (M.R (ell t) W))) e) :
    Rep (u t).1 (fun x => (T t)⁻¹ *
      ((phasor (M.peakAngle t (w x)) * w x).re + (e x).re)) := by
  have hp := M.peak_rep t hw
  refine ⟨continuous_const.mul (hp.1.add (Complex.continuous_re.comp he.1)),?_⟩
  let P := M.C₀ t (M.R (ell t) W)
  have hv : (M.v u t).1 = T t • (u t).1 := by rw [v,rescale,hh,rpow_one]
  filter_upwards [hp.2,he.2,complexify_ae ((M.v u t).1 - P),
    Lp.coeFn_sub (M.v u t).1 P,Lp.coeFn_smul (T t) (u t).1] with x h₁ h₂ h₃ h₄ h₅
  change (phasor (M.peakAngle t (w x)) * w x).re = P x at h₁
  change e x = complexify ((M.v u t).1 - P) x at h₂
  rw [h₁,h₂,h₃,Complex.ofReal_re,h₄,Pi.sub_apply,add_sub_cancel,hv,h₅,
    Pi.smul_apply,smul_eq_mul,inv_mul_cancel_left₀ (T_pos ht).ne']

def edsCost (C : ℝ) := (1 + embeddingConst 3 (13/8)) * C

theorem le_edsCost (hc : 0 ≤ C) : C ≤ edsCost C :=
  le_mul_of_one_le_left hc (le_add_of_nonneg_right (embeddingConst_nonneg _ _))

theorem PhysicalBounds.edsCosine (h : M.PhysicalBounds (9/4) 2 (1/400) C δ u W)
    (hh : M.h = 1) (hk : M.k = 1) (hκ : M.κ = edsKappa M.m M.lam)
    (hr : 1/16 < M.ρ (9/4) (13/8) - 3*(1/400)) :
    M.EdSCosine (edsCost C) δ u W := by
  have hw := h.1.rep (by norm_num)
  refine ⟨representative W,hw,fun x => (representative W x).arg,
    fun x => (Complex.norm_mul_exp_arg_mul_I _).symm,fun x hx => ?_,?_⟩
  · simp only [hx,Complex.arg_zero]
  intro t ht
  have hu := ((h.2 t ht).2.2 (13/8) ⟨by norm_num,by norm_num⟩).1
  have he := hu.1.rep (by norm_num)
  obtain ⟨hb,hs⟩ := hu.1.bounded (by norm_num)
  refine ⟨_,eds_rep hh ht hw he,?_⟩
  intro x
  have hd : 0 ≤ C * δ := by
    have h' := (h.2 0 le_rfl).2.1
    exact (add_nonneg (hNorm_nonneg _ _ _) (supNorm_nonneg _)).trans h'
  have hp := T_pos ht
  have ht' : 0 ≤ (T t)⁻¹ := (inv_pos.mpr hp).le
  dsimp only
  rw [eds_carrier hk hκ,mul_assoc (T t)⁻¹,← mul_sub,add_sub_cancel_left,abs_mul,abs_of_nonneg ht',
    sub_eq_add_neg (-1 : ℝ),Real.rpow_add hp,Real.rpow_neg_one,
    mul_left_comm (edsCost C * δ) (T t)⁻¹]
  apply mul_le_mul_of_nonneg_left _ ht'
  refine (Complex.abs_re_le_norm _).trans ((he.norm_le hb x).trans
    (hs.trans ((mul_le_mul_of_nonneg_left hu.2 (embeddingConst_nonneg _ _)).trans ?_)))
  rw [← mul_assoc]
  apply mul_le_mul _ (rpow_le_rpow_of_exponent_le (one_le_T ht) (by linarith))
    (rpow_nonneg hp.le _)
  · rw [edsCost,mul_assoc]
    exact mul_nonneg (add_nonneg zero_le_one (embeddingConst_nonneg _ _)) hd
  rw [edsCost,mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hd

end FLRW.Model
