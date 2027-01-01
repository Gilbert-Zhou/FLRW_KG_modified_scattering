import FLRW.Direction.Phase
import FLRW.Analysis.Modulus
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
open Real MeasureTheory Filter Set Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ} {u v W : CField d} {G H : Fin d → CField d}
  {w : Space d → ℂ} {x z : Space d} {a b y t : ℝ}

lemma norm_derivative_real {f : ℝ → ℂ} {b : ℂ}
    (h : HasDerivAt (fun r : ℝ => (‖f r‖ : ℂ)) b 0) :
    HasDerivAt (fun r => ‖f r‖) b.re 0 ∧ (b.re : ℂ) = b := by
  have h1 : HasDerivAt (fun r => ‖f r‖) b.re 0 := by
    have he := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h
    simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using he
  exact ⟨h1,h1.ofReal_comp.unique h⟩

lemma both_zero_derivatives {f : ℝ → ℂ} {c e : ℂ} (h : HasDerivAt f c 0)
    (h' : HasDerivAt (fun r : ℝ => (‖f r‖ : ℂ)) e 0) (hz : f 0 = 0) :
    c = 0 ∧ e = 0 := by
  obtain ⟨hm,hme⟩ := norm_derivative_real h'
  have hmin : IsLocalMin (fun r => ‖f r‖) 0 :=
    .of_forall (fun r => by simpa only [hz,norm_zero] using norm_nonneg (f r))
  have he := hmin.hasDerivAt_eq_zero hm
  have h1 := hm.tendsto_slope.norm
  rw [he,norm_zero] at h1
  have ht : Tendsto (fun r => ‖slope f 0 r‖) (𝓝[≠] 0) (𝓝 0) := by
    refine h1.congr' (.of_forall fun r => ?_)
    simp only [slope_def_module,hz,norm_zero,sub_zero,norm_smul,norm_norm]
  exact ⟨norm_eq_zero.mp (tendsto_nhds_unique h.tendsto_slope.norm ht),
    hme.symm.trans (by rw [he,Complex.ofReal_zero])⟩

theorem WeakGradient.on_zero (hg : WeakGradient W G) (hw : Rep W w)
    (hh : WeakGradient (modulus W) H) (i : Fin d) :
    ∀ᵐ x ∂volume, W x = 0 → G i x = 0 ∧ H i x = 0 := by
  filter_upwards [hg.along hw (axis i),hh.along hw.modulus_rep (axis i),hw.2]
    with x ha hb hc h0
  rw [dirGrad_axis] at ha hb
  exact both_zero_derivatives ha hb (by simpa only [zero_smul,add_zero,hc] using h0)

namespace Model
variable (M : Model d)

lemma phaseRate_flat {f : ℝ → ℂ} {e : ℂ} (hz : f 0 ≠ 0)
    (h : HasDerivAt (fun r : ℝ => M.phaseRate (f r)) 0 0)
    (h' : HasDerivAt (fun r : ℝ => (‖f r‖ : ℂ)) e 0) : e = 0 := by
  obtain ⟨hr,he⟩ := norm_derivative_real h'
  have h1 := ((hr.rpow_const (p:=M.k) (Or.inl (norm_ne_zero_iff.mpr hz))).const_mul
    M.κ).unique h
  have hn := (rpow_pos_of_pos (norm_pos_iff.mpr hz) (M.k-1)).ne'
  have he0 : e.re = 0 := by
    simpa only [mul_eq_zero,M.κ_ne_zero,M.k_pos.ne',hn,false_or,or_false] using h1
  rw [← he,he0,Complex.ofReal_zero]

theorem gamma_nontrivial (hg : WeakGradient W G) (hw : Rep W w)
    (hz : ∀ᵐ x ∂volume, W x ≠ 0 → M.Gamma W G x = 0) : W = 0 := by
  have : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) M.dimension)⟩
  obtain ⟨A,hA⟩ := inH_one_iff.mp hg.inH.modulus_H1
  have ha (i : Fin d) : A i = 0 := by
    apply Lp.ext
    filter_upwards [hz,M.phaseRate_deriv hg hw (axis i),hA.along hw.modulus_rep (axis i),
      hg.on_zero hw hA i,hw.2,Lp.coeFn_zero ℂ 2 (volume : Measure (Space d))]
      with x hx h1 h2 h3 h4 h5
    rw [h5]
    by_cases he : W x = 0
    · exact (h3 he).2
    have hn : w x ≠ 0 := by rwa [h4]
    have h6 := h1 hn
    rw [hx he,inner_zero_left] at h6
    rw [dirGrad_axis] at h2
    exact M.phaseRate_flat (by simpa using hn) h6 h2
  have hm := hA.eq_zero ha
  apply Lp.ext
  filter_upwards [modulus_ae W,Lp.coeFn_zero ℂ 2 (volume : Measure (Space d))] with x h1 h2
  rw [hm,h2] at h1
  rw [h2]
  simpa using h1.symm

end Model
end FLRW
