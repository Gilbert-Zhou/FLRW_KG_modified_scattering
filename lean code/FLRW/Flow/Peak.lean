import FLRW.Flow.PeakGeometry
import FLRW.Linear.Limit

/-! Real peaks at every sufficiently large time. There is no branch
choice for the argument of a field. -/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} (M : Model d) {u : CField d} {f : Space d → ℂ} {c s : ℝ}

def peakAngle (t : ℝ) (z : ℂ) := M.m * t + (-M.κ * ell t * ‖z‖ ^ M.k)

theorem peakAngle_cont (t : ℝ) : Continuous (M.peakAngle t) :=
  continuous_const.add (continuous_const.mul
    (continuous_id.norm.rpow_const (fun _ => Or.inr M.k_pos.le)))

theorem peakAngle_gap {z w : ℂ} (h : ‖z‖ < ‖w‖) :
    Tendsto (fun t => |M.peakAngle t z - M.peakAngle t w|) atTop atTop := by
  have h1 := Real.rpow_lt_rpow (norm_nonneg _) h M.k_pos
  have hp := mul_pos (abs_pos.mpr M.κ_ne_zero) (sub_pos.mpr h1)
  refine ((tendsto_const_mul_atTop_of_pos hp).mpr tendsto_ell).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [show M.peakAngle t z - M.peakAngle t w =
    M.κ * (‖w‖ ^ M.k - ‖z‖ ^ M.k) * ell t by unfold peakAngle; ring,
    abs_mul,abs_mul,abs_of_pos (sub_pos.mpr h1),abs_of_nonneg (ell_nonneg ht)]

theorem peak_rep (t : ℝ) (hf : Rep u f) : Rep (M.C₀ t (M.R (ell t) u))
    (fun x => (phasor (M.peakAngle t (f x)) * f x).re) := by
  refine ⟨Complex.continuous_re.comp
    ((phasor_cont.comp ((M.peakAngle_cont t).comp hf.1)).mul hf.1),?_⟩
  filter_upwards [hf.2,realPart_ae (M.carrierWave t • M.R (ell t) u),
    Lp.coeFn_smul (M.carrierWave t) (M.R (ell t) u),M.R_ae (ell t) u] with x he h1 h2 h3
  simp only [C₀,h1,h2,Pi.smul_apply,smul_eq_mul,h3,he]
  rw [peakAngle,phasor_add,mul_assoc,mul_comm (phasor _) (u x)]
  rfl

theorem free_bounded (t : ℝ) (hu : Bounded u) :
    Bounded (M.C₀ t u) ∧ supNorm (M.C₀ t u) ≤ supNorm u := by
  refine bounded_of_ae ?_ (supNorm_nonneg u)
  filter_upwards [hu.ae_le,realPart_ae (M.carrierWave t • u),
    Lp.coeFn_smul (M.carrierWave t) u] with x hx h1 h2
  rw [C₀,h1,h2,Pi.smul_apply,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (by rw [norm_smul,M.carrier_norm,one_mul]; exact hx)

theorem peak_lower (hf : Rep u f) (hu : Bounded u)
    (h0 : Tendsto f (cocompact (Space d)) (𝓝 0)) (hc : 0 ≤ c) (hc' : c < supNorm u) :
    ∀ᶠ t in atTop, c < supNorm (M.C₀ t (M.R (ell t) u)) := by
  let _ : NeZero d := ⟨by have := M.dimension; omega⟩
  obtain ⟨x,y,δ,hδ,hy,hxy,hb⟩ := hf.peak_ball h0 hc hc'
  filter_upwards [(M.peakAngle_gap hxy).eventually (eventually_ge_atTop (2*π))] with t ht
  let a := fun q => M.peakAngle t (f q)
  obtain ⟨w,hw,he⟩ := phasor_on_ball hδ hy ((M.peakAngle_cont t).comp hf.1) ht (f x)
  have he' : phasor (a w) * f x = (‖f x‖:ℂ) := he
  have hdiff : |(phasor (a w) * f w).re - ‖f x‖| < ‖f x‖ - c := by
    have hh := Complex.abs_re_le_norm (phasor (a w) * f w - phasor (a w) * f x)
    rw [Complex.sub_re,he',Complex.ofReal_re,← he',← mul_sub,norm_mul,phasor_norm,one_mul] at hh
    exact hh.trans_lt (hb w hw)
  have hr := (M.peak_rep t hf).norm_le
    (M.free_bounded t ((M.R_bounded _ _).mpr hu)).1 w
  rw [Real.norm_eq_abs] at hr
  exact lt_of_lt_of_le (by linarith [(abs_lt.mp hdiff).1] :
    c < (phasor (a w) * f w).re) ((le_abs_self _).trans hr)

theorem maxModulusLimit (hu : InH s 0 u) (hs : (d:ℝ)/2 < s) :
    Tendsto (fun t => supNorm (M.C₀ t (M.R (ell t) u))) atTop (𝓝 (supNorm u)) := by
  have hb := (hu.bounded hs).1
  apply tendsto_order.mpr
  constructor
  · intro a ha
    rcases le_or_gt 0 a with h|h
    · exact M.peak_lower (hu.rep hs) hb (hu.zeroAtInfinity hs) h ha
    exact Eventually.of_forall fun t => h.trans_le (supNorm_nonneg _)
  · intro a ha
    filter_upwards with t
    exact lt_of_le_of_lt (by simpa using (M.free_bounded t ((M.R_bounded (ell t) u).mpr hb)).2) ha

end FLRW.Model
