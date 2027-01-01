import FLRW.Weak.TestCurve
import FLRW.Weak.Representatives

/-! Fubini for moving tests, including the endpoints of time integration. -/
noncomputable section
open MeasureTheory Set Filter
namespace FLRW

variable {d : ℕ} {ψ U V : ST d → ℝ} {u v : ℝ → RField d} {R : ℝ}

def Before (ψ : ST d → ℝ) (R : ℝ) : Prop := ∀ z ∈ tsupport ψ, z.1 < R

theorem Test.time_bounds (h : Test ψ) :
    ∃ R, 0 < R ∧ Before ψ R ∧ Before (dtTest ψ) R ∧ Before (lapTest ψ) R := by
  let K := tsupport ψ ∪ (tsupport (dtTest ψ) ∪ tsupport (lapTest ψ))
  have hk : IsCompact K :=
    (show IsCompact (tsupport ψ) from h.2.1).union
      ((show IsCompact (tsupport (dtTest ψ)) from h.dt.2.1).union h.lap.2.1)
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn continuous_fst.continuousOn
  have hh : ∀ z ∈ K, z.1 < |B| + 1 := by
    intro z hz
    have he := hB z hz
    rw [Real.norm_eq_abs] at he
    linarith [le_abs_self z.1,le_abs_self B]
  exact ⟨|B|+1,by positivity,fun z hz => hh z (.inl hz),
    fun z hz => hh z (.inr (.inl hz)),fun z hz => hh z (.inr (.inr hz))⟩

theorem Test.slice_endpoints (h : Test ψ) (hR : Before ψ R) :
    h.slice 0 = 0 ∧ h.slice R = 0 :=
  ⟨h.slice_zero fun _ hx => lt_irrefl (0:ℝ) (h.2.2 hx),
    h.slice_zero fun x hx => lt_irrefl R (hR (R,x) hx)⟩

theorem SectionRep.scale (h : SectionRep u U) {c : ℝ → ℝ}
    (hc : ContinuousOn c forwardTime) :
    SectionRep (fun t => c t • u t) (fun z => c z.1 * U z) := by
  have hh : ContinuousOn (fun z : ST d => c z.1) (future d) :=
    hc.comp continuousOn_fst (fun z hz => (show (0:ℝ) < z.1 from hz).le)
  have hi := h.2.1.continuousOn_mul hh (future_open d).isLocallyClosed
  refine ⟨hi.aestronglyMeasurable,hi,?_⟩
  filter_upwards [h.2.2] with t ht
  filter_upwards [ht,Lp.coeFn_smul (c t) (u t)] with x hx he
  rw [he,Pi.smul_apply,smul_eq_mul,hx]

theorem SectionRep.sub (h : SectionRep u U) (g : SectionRep v V) :
    SectionRep (fun t => u t - v t) (fun z => U z - V z) := by
  have hi := h.2.1.sub g.2.1
  refine ⟨hi.aestronglyMeasurable,hi,?_⟩
  filter_upwards [h.2.2,g.2.2] with t ht gt
  exact (ht.sub gt).trans (Lp.coeFn_sub _ _).symm

theorem SectionRep.test_integral (h : SectionRep u U) (hψ : Test ψ) (hr : 0 ≤ R)
    (hR : Before ψ R) :
    IntegrableOn (fun z => U z * ψ z) (future d) volume ∧
    (∫ z in future d, U z * ψ z) = ∫ t in (0:ℝ)..R, inner ℝ (hψ.slice t) (u t) := by
  have hi := (h.2.1.integrableOn_compact_subset hψ.2.2 hψ.2.1).mul_continuousOn
    hψ.1.continuous.continuousOn hψ.2.1
  have hj : Integrable (fun z => U z * ψ z) volume :=
    (integrableOn_iff_integrable_of_support_subset
      (fun z hz => subset_tsupport ψ (right_ne_zero_of_mul hz))).mp hi
  refine ⟨hj.integrableOn,?_⟩
  rw [integral_future _ hj.integrableOn,intervalIntegral.integral_of_le hr]
  have he : (∫ t in Ioi (0:ℝ), ∫ x, U (t,x) * ψ (t,x)) =
      ∫ t in Ioi (0:ℝ), inner ℝ (hψ.slice t) (u t) := by
    apply integral_congr_ae
    filter_upwards [h.2.2] with t ht
    rw [Test.slice,spatial_inner]
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    rw [hx,mul_comm]
  have hz (t : ℝ) (ht : t ∉ Ioc (0:ℝ) R) : inner ℝ (hψ.slice t) (u t) = 0 := by
    rw [hψ.slice_zero (fun x hx => ht ⟨hψ.2.2 hx,(hR _ hx).le⟩),inner_zero_left]
  rw [he,setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun t ht => hz t (fun h => ht h.1)),setIntegral_eq_integral_of_forall_compl_eq_zero hz]

end FLRW
