import FLRW.Weak.Triangle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Signed fundamental theorem on an interval, in a form that also applies to
integrable sources. The product identity uses Fubini, without a C¹ hypothesis. -/
noncomputable section
open Set MeasureTheory
namespace FLRW

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {I : Set ℝ} {u f : ℝ → E} {v g : ℝ → F}

structure PrimitiveOn (I : Set ℝ) (u f : ℝ → E) : Prop where
  cont : ContinuousOn u I
  integ : ∀ ⦃a b⦄, a ∈ I → b ∈ I → IntervalIntegrable f volume a b
  eqn : ∀ ⦃a b⦄, a ∈ I → b ∈ I → (∫ t in a..b, f t) = u b - u a

namespace PrimitiveOn

theorem congr (hI : OrdConnected I) (hu : PrimitiveOn I u f)
    {w k : ℝ → E} (hw : EqOn w u I) (hk : EqOn k f I) : PrimitiveOn I w k := by
  refine ⟨hu.cont.congr hw,?_,?_⟩
  · intro a b ha hb
    exact (hu.integ ha hb).congr (hk.symm.mono
      (uIoc_subset_uIcc.trans (hI.uIcc_subset ha hb)))
  · intro a b ha hb
    rw [intervalIntegral.integral_congr (hk.mono (hI.uIcc_subset ha hb)),hu.eqn ha hb,
      hw ha,hw hb]

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]

theorem map (L : E →L[ℝ] F) (hu : PrimitiveOn I u f) :
    PrimitiveOn I (fun t => L (u t)) (fun t => L (f t)) := by
  refine ⟨L.continuous.comp_continuousOn hu.cont,?_,?_⟩
  · intro a b ha hb
    exact ⟨L.integrable_comp (hu.integ ha hb).1,L.integrable_comp (hu.integ ha hb).2⟩
  · intro a b ha hb
    rw [L.intervalIntegral_comp_comm (hu.integ ha hb),hu.eqn ha hb,map_sub]

theorem integral_product (hI : OrdConnected I) (B : E →L[ℝ] F →L[ℝ] G)
    (hu : PrimitiveOn I u f) (hv : PrimitiveOn I v g)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
    (∫ t in a..b, B (f t) (v t) + B (u t) (g t)) = B (u b) (v b) - B (u a) (v a) := by
  have hsub := hI.uIcc_subset ha hb
  have hf := hu.integ ha hb
  have hg := hv.integ ha hb
  have h1 : IntervalIntegrable (fun t => B (f t) (v t)) volume a b :=
    interval_bilin_left B.flip (hv.cont.mono hsub) hf
  have h2 := interval_bilin_left B (hu.cont.mono hsub) hg
  have e :
      (∫ t in a..b, B (u t) (g t) - B (u a) (g t)) =
      (∫ t in a..b, B (f t) (v b) - B (f t) (v t)) := by
    refine Eq.trans ?_ ((triangle_bilin B hab hf hg).trans ?_)
    · apply intervalIntegral.integral_congr
      intro t ht
      dsimp only
      rw [hu.eqn ha (hsub ht),map_sub,ContinuousLinearMap.sub_apply]
    · apply intervalIntegral.integral_congr
      intro t ht
      dsimp only
      rw [hv.eqn (hsub ht) hb,map_sub]
  have h3 := interval_bilin_left B (continuousOn_const (c := u a)) hg
  have h4 : IntervalIntegrable (fun t => B (f t) (v b)) volume a b :=
    interval_bilin_left B.flip continuousOn_const hf
  rw [intervalIntegral.integral_sub h2 h3,intervalIntegral.integral_sub h4 h1,
    (B (u a)).intervalIntegral_comp_comm hg,hv.eqn ha hb,map_sub] at e
  have e' : (∫ t in a..b, B (f t) (v b)) = B (u b) (v b) - B (u a) (v b) := by
    change (∫ t in a..b, B.flip (v b) (f t)) = _
    rw [(B.flip (v b)).intervalIntegral_comp_comm hf,hu.eqn ha hb,map_sub]
    rfl
  rw [e'] at e
  rw [intervalIntegral.integral_add h1 h2,← sub_add_cancel (∫ t in a..b, B (u t) (g t))
    (B (u a) (v b) - B (u a) (v a)),e]
  abel

theorem bilin (hI : OrdConnected I) (B : E →L[ℝ] F →L[ℝ] G)
    (hu : PrimitiveOn I u f) (hv : PrimitiveOn I v g) :
    PrimitiveOn I (fun t => B (u t) (v t)) (fun t => B (f t) (v t) + B (u t) (g t)) := by
  refine ⟨(B.continuous.comp_continuousOn hu.cont).clm_apply hv.cont,?_,?_⟩
  · intro a b ha hb
    have hsub := hI.uIcc_subset ha hb
    exact (interval_bilin_left B.flip (hv.cont.mono hsub) (hu.integ ha hb)).add
      (interval_bilin_left B (hu.cont.mono hsub) (hv.integ ha hb))
  · intro a b ha hb
    rcases le_total a b with hab | hba
    · exact integral_product hI B hu hv ha hb hab
    rw [intervalIntegral.integral_symm,integral_product hI B hu hv hb ha hba,neg_sub]

end PrimitiveOn
end FLRW
