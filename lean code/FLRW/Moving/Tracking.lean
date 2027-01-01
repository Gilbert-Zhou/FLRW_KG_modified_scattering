import FLRW.Coarse.Dependence

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t τ : ℝ}
  {U : LowConstants} {W u v : CField d} {P : SquarePartition d} {j : ℕ}
  {a : Amplitude d}

variable {x R : ℝ}
open MeasureTheory

lemma LowBounds.peaks (h : M.LowBounds b U δ a W) (hy : 0 ≤ y) :
    supNorm (a y) ≤ U.radius ∧ supNorm (M.R y W) ≤ U.radius := by
  have hp : U.peak ≤ U.radius := le_add_of_nonneg_right U.tr_pos.le
  rw [R_supNorm]
  exact ⟨(h.peak.atTime hy).amp_le.trans ((mul_le_of_le_one_right
    U.peak_pos.le h.unit).trans hp),h.limit_peak.2.trans
    (mul_le_of_le_one_right U.radius_pos.le h.unit)⟩

lemma absorb_fifth (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ≥ (0:ℝ), (1+y)^5*exp (-c*y) ≤ C := by
  obtain ⟨K,hk,h⟩ := logWeight_le_power hc 5
  refine ⟨K,hk,?_⟩
  intro y hy
  have hx := h (exp y) (one_le_exp_iff.mpr hy)
  rw [log_exp,show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,rpow_natCast,rpow_def_of_pos (exp_pos _),
    log_exp] at hx
  refine (mul_le_mul_of_nonneg_right hx (exp_pos (-c*y)).le).trans_eq ?_
  rw [mul_assoc,← exp_add,show y*c+-c*y = 0 by ring,exp_zero,mul_one]

lemma LowBounds.rotation_difference (h : M.LowBounds b U δ a W) :
    ∃ C : ℝ, 0 < C ∧ ∀ {y t D : ℝ} {u : CField d}, 0 ≤ y → |t| ≤ y →
      ‖u‖ ≤ (1+y)*D → ‖M.phaseOp t (a y) u - M.phaseOp t (M.R y W) u‖ ≤ C*D := by
  obtain ⟨K,hk,hK⟩ := M.phaseD_disc
  obtain ⟨B,hb,hB⟩ := absorb_fifth (mul_pos U.rate_pos M.θ_pos)
  have hl := U.radius_pos
  have ht := U.tr_pos
  let C := K*(1+U.radius^M.k)^3*U.radius^(M.k-M.θ)*U.tr^M.θ
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C*B,mul_pos hc hb,?_⟩
  intro y t D u hy hty hu
  have hd : 0 ≤ D := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hu) (by positivity)
  have hp := h.peaks hy
  have ha := (h.peak.atTime hy).amp
  have hw := (M.R_bounded y W).mpr h.limit_peak.1
  have hδ := (le_add_of_nonneg_right (supNorm_nonneg _)).trans (h.track y hy).2.2
  have hz := hδ.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right ht.le h.unit) (exp_pos _).le)
  have h1 : 1+|t| * U.radius^M.k ≤ (1+y)*(1+U.radius^M.k) := by
    linarith only [hy,show 0 ≤ U.radius^M.k by positivity,
      mul_le_mul_of_nonneg_right hty (show 0 ≤ U.radius^M.k by positivity)]
  have h2 : ∀ᵐ x ∂volume, ‖M.phaseD t (a y x)-M.phaseD t (M.R y W x)‖ ≤
      K*(1+y)*((1+y)*(1+U.radius^M.k))^3*U.radius^(M.k-M.θ)*
        (U.tr*exp (-U.rate*y))^M.θ := by
    filter_upwards [ha.ae_le,hw.ae_le,(h.track y hy).1.ae_le,Lp.coeFn_sub (a y) (M.R y W)]
      with x hx hwx hdx he
    rw [he,Pi.sub_apply] at hdx
    refine (hK t U.radius hl.le _ _ (hx.trans hp.1) (hwx.trans hp.2)).trans ?_
    have ht1 : |t| ≤ 1+y := by linarith
    have ht2 := hdx.trans hz
    have hθ := M.θ_pos
    gcongr
  have h3 := (df_diff (M.phaseD_cont t) ha hw h2 u).trans
    (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [mul_rpow ht.le (exp_pos _).le,rpow_def_of_pos (exp_pos _),log_exp,
    show -U.rate*y*M.θ = -(U.rate*M.θ)*y by ring] at h3
  refine h3.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hB y hy) hc.le) hd))
  unfold C
  ring

end FLRW.Model
