import FLRW.Weak.TestDerivatives
import FLRW.Weak.CompactField
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A smooth spacetime test is a strongly differentiable L²-valued curve. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace FLRW

theorem deriv_of_evaluations {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {u v : ℝ → E} (hv : Continuous v)
    (L : ι → E →L[ℝ] ℝ) (he : ∀ x y, (∀ i, L i x = L i y) → x = y)
    (hd : ∀ i t, HasDerivAt (fun s => L i (u s)) (L i (v t)) t) (t : ℝ) :
    HasDerivAt u (v t) t := by
  have h : (fun y => u 0 + ∫ s in (0:ℝ)..y, v s) = u := by
    funext y
    apply he
    intro i
    rw [map_add,← (L i).intervalIntegral_comp_comm (hv.intervalIntegrable 0 y),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd i x)
        (((L i).continuous.comp hv).intervalIntegrable 0 y)]
    abel
  rw [← h]
  exact (hv.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _

variable {d : ℕ} {ψ : ST d → ℝ}

def Test.restrictCurve (h : Test ψ) (K : Set (Space d)) (t : ℝ) : C(↥K,ℝ) :=
  ⟨fun x => ψ (t,x), (h.slice_smooth t).continuous.comp continuous_subtype_val⟩

theorem Test.restrict_cont (h : Test ψ) (K : Set (Space d)) :
    Continuous (h.restrictCurve K) :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (h.1.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))

theorem Test.embed_eq (h : Test ψ) (K : Set (Space d)) [CompactSpace K]
    (hs : ∀ z ∈ tsupport ψ, z.2 ∈ K) :
    (fun t => CompactField.embed K (h.restrictCurve K t)) = h.slice := by
  funext t
  apply Lp.ext
  refine (CompactField.toField_ae _).trans (EventuallyEq.trans ?_ (h.slice_ae t).symm)
  filter_upwards with x
  by_cases hx : x ∈ K
  · rw [CompactField.zeroExt,dite_eq_left hx]
    rfl
  · rw [CompactField.zeroExt,dite_eq_right hx]
    exact (image_eq_zero_of_notMem_tsupport (fun hz => hx (hs (t,x) hz))).symm

theorem Test.continuous_slice (h : Test ψ) : Continuous h.slice := by
  let K := Prod.snd '' tsupport ψ
  letI : CompactSpace K := isCompact_iff_compactSpace.mp
    ((show IsCompact (tsupport ψ) from h.2.1).image continuous_snd)
  rw [← h.embed_eq K (fun z hz => ⟨z,hz,rfl⟩)]
  exact (CompactField.embed K).continuous.comp (h.restrict_cont K)

theorem Test.deriv_slice (h : Test ψ) (t : ℝ) : HasDerivAt h.slice (h.dt.slice t) t := by
  let K := Prod.snd '' tsupport ψ
  letI : CompactSpace K := isCompact_iff_compactSpace.mp
    ((show IsCompact (tsupport ψ) from h.2.1).image continuous_snd)
  have hs : ∀ z ∈ tsupport (dtTest ψ), z.2 ∈ K := by
    rw [h.dt_eq]
    exact fun z hz => ⟨z,tsupport_fderiv_apply_subset ℝ (1,0) hz,rfl⟩
  have hd : HasDerivAt (h.restrictCurve K) (h.dt.restrictCurve K t) t := by
    refine deriv_of_evaluations (h.dt.restrict_cont K) (ContinuousMap.evalCLM ℝ)
      (fun x y hx => ContinuousMap.ext hx) ?_ t
    intro x y
    have hc : ContDiff ℝ ∞ (fun r : ℝ => ψ (r,x.1)) :=
      h.1.comp (contDiff_id.prodMk contDiff_const)
    exact (hc.differentiable (by simp) y).hasDerivAt
  rw [← h.embed_eq K (fun z hz => ⟨z,hz,rfl⟩),← h.dt.embed_eq K hs]
  exact (CompactField.embed K).hasFDerivAt.comp_hasDerivAt t hd

theorem Test.slice_zero (h : Test ψ) {a : ℝ} (ha : ∀ x : Space d, (a,x) ∉ tsupport ψ) :
    h.slice a = 0 := by
  apply Lp.ext
  filter_upwards [h.slice_ae a,Lp.coeFn_zero ℝ 2 (volume : Measure (Space d))] with x h1 h2
  rw [h1,h2]
  exact image_eq_zero_of_notMem_tsupport (ha x)

end FLRW
