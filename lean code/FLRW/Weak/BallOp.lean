import FLRW.Weak.BallCurve
import FLRW.Linear.ComplexPlane

/-! An actual spectral cutoff on L² pairs, bilinear in the matrix and the data. -/
noncomputable section
open Set MeasureTheory Filter
namespace FLRW

abbrev PField (d : ℕ) := Lp CPlane 2 (volume : Measure (Space d))

def CPlane.liftL : Mat₂ →L[ℝ] CPlane →L[ℝ] CPlane where
  toFun := lift
  map_add' A B := ContinuousLinearMap.ext (lift_add A B)
  map_smul' a A := ContinuousLinearMap.ext (lift_smul a A)
  cont := lift_continuous

namespace BallMat
variable {d N : ℕ}

open scoped Classical in
def extend (A : BallMat d N) (ξ : Space d) : Mat₂ :=
  if h : ξ ∈ cutSet d N then A ⟨ξ,h⟩ else 0

theorem measurable_extend (A : BallMat d N) : StronglyMeasurable (extend A) := by
  have hm : MeasurableSet (cutSet d N) := measurableSet_closedBall
  apply stronglyMeasurable_of_restrict_of_restrict_compl hm
  · have h : (cutSet d N).domRestrict (extend A) = ⇑A := by
      funext ξ
      simp [domRestrict,extend,ξ.property]
    rw [h]
    exact A.continuous.stronglyMeasurable
  · have h : (cutSet d N)ᶜ.domRestrict (extend A) = fun _ => 0 := by
      funext ξ
      simp [domRestrict,extend,show ξ.1 ∉ cutSet d N from ξ.property]
    rw [h]
    exact stronglyMeasurable_const

theorem norm_extend (A : BallMat d N) (ξ : Space d) : ‖extend A ξ‖ ≤ ‖A‖ := by
  unfold extend
  split
  · exact A.norm_coe_le_norm _
  · rw [norm_zero]
    exact norm_nonneg A

theorem coeff_le (A : BallMat d N) (ξ : Space d) (z : CPlane) :
    ‖CPlane.lift (extend A ξ) z‖ ≤ (‖CPlane.liftL‖ * ‖A‖) * ‖z‖ :=
  (CPlane.liftL.le_opNorm₂ (extend A ξ) z).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_extend A ξ)
      (norm_nonneg CPlane.liftL)) (norm_nonneg z))

theorem measurable_pair_action {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F →L[ℝ] F) {f : Space d → E} {g : Space d → F}
    (hf : StronglyMeasurable f) (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (fun ξ => L (f ξ) (g ξ)) volume :=
  L.continuous₂.comp_aestronglyMeasurable (hf.aestronglyMeasurable.prodMk hg)

theorem coeff_meas (A : BallMat d N) (u : PField d) :
    AEStronglyMeasurable (fun ξ => CPlane.lift (extend A ξ) (u ξ)) volume :=
  measurable_pair_action CPlane.liftL (measurable_extend A) (Lp.aestronglyMeasurable u)

theorem coeff_mem (A : BallMat d N) (u : PField d) :
    MemLp (fun ξ => CPlane.lift (extend A ξ) (u ξ)) 2 volume := by
  exact (Lp.memLp u).of_le_mul (c := ‖CPlane.liftL‖ * ‖A‖) (coeff_meas A u)
    (.of_forall fun ξ => coeff_le A ξ (u ξ))

def act (A : BallMat d N) (u : PField d) : PField d :=
  (coeff_mem A u).toLp _

theorem act_ae (A : BallMat d N) (u : PField d) :
    act A u =ᵐ[volume] fun ξ => CPlane.lift (extend A ξ) (u ξ) :=
  (coeff_mem A u).coeFn_toLp

theorem act_bound (A : BallMat d N) (u : PField d) :
    ‖act A u‖ ≤ (‖CPlane.liftL‖ * ‖A‖) * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [act_ae A u] with ξ he
  rw [he]
  exact coeff_le A ξ _

def actL (A : BallMat d N) : PField d →L[ℝ] PField d :=
  LinearMap.mkContinuous
    { toFun := act A
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [act_ae A (u+v),act_ae A u,act_ae A v,Lp.coeFn_add u v,
          Lp.coeFn_add (act A u) (act A v)] with ξ h1 h2 h3 h4 h5
        simp only [h1,h5,Pi.add_apply,h2,h3,h4,map_add]
      map_smul' := by
        intro a u
        apply Lp.ext
        filter_upwards [act_ae A (a • u),act_ae A u,Lp.coeFn_smul a u,
          Lp.coeFn_smul a (act A u)] with ξ h1 h2 h3 h4
        simp only [RingHom.id_apply,h1,h4,Pi.smul_apply,h2,h3,map_smul] }
    (‖CPlane.liftL‖ * ‖A‖) (act_bound A)

theorem extend_add (A B : BallMat d N) (ξ : Space d) :
    extend (A+B) ξ = extend A ξ + extend B ξ := by
  by_cases h : ξ ∈ cutSet d N <;> simp [extend,h]

theorem extend_smul (a : ℝ) (A : BallMat d N) (ξ : Space d) :
    extend (a • A) ξ = a • extend A ξ := by
  by_cases h : ξ ∈ cutSet d N <;> simp [extend,h]

def op : BallMat d N →L[ℝ] PField d →L[ℝ] PField d :=
  LinearMap.mkContinuous
    { toFun := actL
      map_add' := by
        intro A B
        apply ContinuousLinearMap.ext
        intro u
        apply Lp.ext
        change act (A+B) u =ᵐ[volume] (act A u + act B u : PField d)
        filter_upwards [act_ae (A+B) u,act_ae A u,act_ae B u,Lp.coeFn_add (act A u)
          (act B u)] with ξ h1 h2 h3 h4
        rw [h1,h4,Pi.add_apply,h2,h3,extend_add,CPlane.lift_add]
      map_smul' := by
        intro a A
        apply ContinuousLinearMap.ext
        intro u
        apply Lp.ext
        change act (a • A) u =ᵐ[volume] (a • act A u : PField d)
        filter_upwards [act_ae (a • A) u,act_ae A u,Lp.coeFn_smul a (act A u)]
          with ξ h1 h2 h3
        rw [h1,h3,Pi.smul_apply,h2,extend_smul,CPlane.lift_smul] }
    ‖CPlane.liftL‖ (fun A => (actL A).opNorm_le_bound (mul_nonneg (norm_nonneg CPlane.liftL) (norm_nonneg A)) (act_bound A))

theorem op_ae (A : BallMat d N) (u : PField d) :
    op A u =ᵐ[volume] fun ξ => CPlane.lift (extend A ξ) (u ξ) := act_ae A u

end BallMat
end FLRW
