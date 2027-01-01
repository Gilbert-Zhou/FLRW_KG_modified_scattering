import FLRW.Compare.Free

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {x t D : ℝ} {ξ : Space d}
open Plane
variable {O : ROp d} {θ : Space d → ℝ} {F : RField d} {X₀ : Data d}

lemma LowBounds.DN_delta (h : M.LowBounds b U δ a W) (hc : M.CoeffEstimate U C)
    (hy : 0 ≤ y) (F : RField d) :
    ‖M.DN (M.disp y (a y)) F - M.DN (M.approxDisp y W) F‖ ≤
      C*δ^M.k*exp (-M.coeffRate U*y)*‖F‖ := by
  have hp := h.peak.atTime hy
  have hb := M.approx_peak y h.limit_peak.1
  obtain ⟨_,h1,h2⟩ := h.track y hy
  have h3 := (le_add_of_nonneg_left (supNorm_nonneg _)).trans h2
  have hw := hb.2.trans h.limit_peak.2
  have ha := hp.disp_le.trans (mul_le_mul_of_nonneg_right
    (show U.peak ≤ U.radius from le_add_of_nonneg_right U.tr_pos.le) h.nonneg)
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [M.DN_ae hp.disp F,M.DN_ae hb.1 F,hp.disp.ae_le,hb.1.ae_le,h1.ae_le,
    Lp.coeFn_sub (M.disp y (a y)) (M.approxDisp y W),
    Lp.coeFn_sub (M.DN (M.disp y (a y)) F) (M.DN (M.approxDisp y W) F)]
    with x h4 h5 h6 h7 h8 h9 h10
  change ‖(M.disp y (a y)-M.approxDisp y W : RField d) x‖ ≤ _ at h8
  rw [h9,Pi.sub_apply] at h8
  have H := hc.estimate h.nonneg hy (v:=M.disp y (a y) x) (w:=M.approxDisp y W x)
    (by simpa only [Real.norm_eq_abs] using h6.trans ha)
    (by simpa only [Real.norm_eq_abs] using h7.trans hw)
    (by simpa only [Real.norm_eq_abs] using h8.trans h3)
  rw [h10,Pi.sub_apply,h4,h5,← sub_mul,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right H (norm_nonneg _)

def bandInput (M : Model d) (U : LowConstants) := M.p*U.peak^M.k

lemma bandInput_pos (M : Model d) (U : LowConstants) : 0 < M.bandInput U :=
  mul_pos M.p_pos (rpow_pos_of_pos U.peak_pos _)

lemma LowBounds.DN_obs (h : M.LowBounds b U δ a W) (hy : 0 ≤ y) (F : RField d) :
    ‖M.DN (M.disp y (a y)) F‖ ≤ M.bandInput U * δ^M.k * ‖F‖ := by
  have hp := h.peak.atTime hy
  have ht := M.DN_bound hp.disp hp.disp_le F
  rw [mul_rpow U.peak_pos.le h.nonneg,← mul_assoc] at ht
  exact ht

lemma LowBounds.band_input (h : M.LowBounds b U δ a W)
    (he : M.BandLinearization P s b η A U.poly D)
    (hj : 1 ≤ j) (hy : y ∈ Icc 0 (bandEnd A j)) :
    ‖M.bandForce P a j y‖ ≤ (M.bandInput U * M.obsFactor)*δ^M.k*‖zPath P a j y‖ +
       D*M.bandTail s (3*η) δ j := by
  have ho := h.z_observe P hj hy.1
  have hh := Real.sqrt_le_sqrt (M.bandGain_le j y)
  rw [sqrt_one] at hh
  have hr := ho.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right M.obsFactor_pos.le hh) (norm_nonneg _))
  have := h.nonneg
  have := M.bandInput_pos U
  refine (h.force_norm he hj hy).trans (add_le_add ?_ le_rfl)
  rw [mul_right_comm (M.bandInput U), mul_assoc _ M.obsFactor]
  exact mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ M.bandInput U * δ^M.k)

end FLRW.Model
