import FLRW.EdS.RotatedGradient
import FLRW.EdS.Positive

/-! Comparison of the derivative of the rotated field with its leading term. -/
noncomputable section
open Real MeasureTheory Filter Topology
namespace FLRW
variable {d : ℕ} {W : CField d} {w : Space d → ℂ} {G U A V : Fin d → CField d}

theorem cfield_norm_eq {f g : CField d} (h : ∀ᵐ x ∂volume, ‖f x‖ = ‖g x‖) : ‖f‖ = ‖g‖ :=
  le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ hx => hx.le))
    (Lp.norm_le_norm_of_ae_le (h.mono fun _ hx => hx.ge))

theorem rotated_component (hw : Rep W w) (hb : Bounded W) (c : ℝ)
    (ha : ∀ i, ∀ᵐ x ∂volume, A i x = (‖W x‖:ℂ) * G i x)
    (hv : ∀ i, ∀ᵐ x ∂volume, V i x = phasor (‖W x‖*c) *
      (U i x + Complex.I * (c:ℂ) * W x * G i x)) (i : Fin d) :
    |‖V i‖ - |c| * ‖A i‖| ≤ ‖U i‖ := by
  let B := (hw.multBound hb).act (G i)
  let a := Complex.I * (c:ℂ)
  have hB : ‖B‖ = ‖A i‖ := by
    apply cfield_norm_eq
    filter_upwards [(hw.multBound hb).ae (G i),ha i,hw.2] with x hx hy hz
    simp only [B,hx,hy,hz,norm_mul,Complex.norm_real,norm_norm]
  have hV : ‖V i‖ = ‖U i + a • B‖ := by
    apply cfield_norm_eq
    filter_upwards [hv i,(hw.multBound hb).ae (G i),hw.2,
      Lp.coeFn_add (U i) (a • B),Lp.coeFn_smul a B] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₄,Pi.add_apply,h₅,Pi.smul_apply,norm_mul,phasor_norm,one_mul]
    simp only [a,B,h₂,h₃,smul_eq_mul,mul_assoc]
  have he : ‖a • B‖ = |c| * ‖A i‖ := by simp [a,norm_smul,hB]
  rw [hV,← he]
  simpa only [add_sub_cancel_right] using abs_norm_sub_norm_le (U i + a • B) (a • B)

theorem WeakGradient.component {f : CField d} {r C : ℝ} (hu : WeakGradient f U)
    (hr : 1 ≤ r) (hf : HBound r 0 f C) (i : Fin d) : ‖U i‖ ≤ C := by
  have hb : gradNorm U ≤ hNorm 1 0 f := by
    apply le_of_sq_le_sq _ (hNorm_nonneg _ _ _)
    rw [hu.energy]
    exact le_add_of_nonneg_left (sq_nonneg _)
  exact (gradNorm_component U i).trans
    (hb.trans ((hf.1.weaken hr le_rfl).2.trans hf.2))

theorem component_limit {f : ℝ → ℝ} {C B : ℝ}
    (he : ∀ᶠ t in atTop, |f t - B * ell t| ≤ C) :
    Tendsto (fun t => f t / ell t) atTop (𝓝 B) := by
  have ht := tendsto_ell.inv_tendsto_atTop.const_mul C
  rw [mul_zero] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [he,tendsto_ell.eventually (eventually_gt_atTop (0:ℝ))] with t hh hp
  rw [Real.norm_eq_abs,div_sub' hp.ne',mul_comm (ell t) B,abs_div,abs_of_pos hp,Pi.inv_apply,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hh hp.le

end FLRW
