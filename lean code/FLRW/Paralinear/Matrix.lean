import FLRW.Average.Lift
import FLRW.Taylor.Jet

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
open Taylor
variable {d : ℕ} {C L H τ θ b γ : ℝ} {u v : CField d}

abbrev ROp (d : ℕ) := CField d →L[ℝ] CField d
abbrev MatrixField (d : ℕ) := Space d → Der

def MatrixBound (A : MatrixField d) (C : ℝ) :=
  AEStronglyMeasurable A volume ∧ ∀ᵐ x ∂volume, ‖A x‖ ≤ C

def ActsR (T : ROp d) (A : MatrixField d) : Prop :=
  ∀ v, (T v : Space d → ℂ) =ᵐ[volume] fun x => A x (v x)

namespace MatrixBound
variable {A B : MatrixField d}

lemma eval_ae (h : MatrixBound A C) (v : CField d) :
    (fieldOf (fun x => A x (v x)) : Space d → ℂ) =ᵐ[volume] fun x => A x (v x) := by
  have hc : Continuous (fun p : Der × ℂ => p.1 p.2) := continuous_fst.clm_apply continuous_snd
  apply fieldOf_ae (u := v) (C := C)
    (hc.comp_aestronglyMeasurable (h.1.prodMk (Lp.aestronglyMeasurable v)))
  filter_upwards [h.2] with x hx
  exact (A x).le_of_opNorm_le hx _

theorem exists_op (h : MatrixBound A C) : ∃ T : ROp d, ActsR T A := by
  let F := fun v : CField d => fieldOf (fun x => A x (v x))
  have hadd (u v : CField d) : F (u+v) = F u + F v := by
    apply Lp.ext
    filter_upwards [h.eval_ae (u+v),h.eval_ae u,h.eval_ae v,Lp.coeFn_add (F u) (F v),Lp.coeFn_add u v]
      with x ha hb hc hd he
    change F (u+v) x = _
    change F (u+v) x = _ at ha
    change F u x = _ at hb
    change F v x = _ at hc
    rw [ha,hd,Pi.add_apply,hb,hc,he,Pi.add_apply,map_add]
  have hsmul (r : ℝ) (v : CField d) : F (r • v) = r • F v := by
    apply Lp.ext
    filter_upwards [h.eval_ae (r • v),h.eval_ae v,Lp.coeFn_smul r (F v),Lp.coeFn_smul r v]
      with x ha hb hc hd
    change F (r • v) x = _
    change F (r • v) x = _ at ha
    change F v x = _ at hb
    rw [ha,hc,Pi.smul_apply,hb,hd,Pi.smul_apply,map_smul]
  have hn (v : CField d) : ‖F v‖ ≤ C * ‖v‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [h.eval_ae v,h.2] with x ha hb
    change F v x = _ at ha
    rw [ha]
    exact (A x).le_of_opNorm_le hb _
  let T : CField d →ₗ[ℝ] CField d := { toFun := F, map_add' := hadd, map_smul' := hsmul }
  exact ⟨T.mkContinuous C hn,h.eval_ae⟩

end MatrixBound

open Classical in
def matrixOp (A : MatrixField d) : ROp d :=
  if h : ∃ T : ROp d, ActsR T A then h.choose else 0

namespace MatrixBound
variable {A B : MatrixField d}

lemma acts (h : MatrixBound A C) : ActsR (matrixOp A) A := by
  rw [matrixOp,dif_pos h.exists_op]
  exact h.exists_op.choose_spec

lemma bound (h : MatrixBound A C) (v : CField d) : ‖matrixOp A v‖ ≤ C * ‖v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [h.acts v,h.2] with x ha hb
  rw [ha]
  exact (A x).le_of_opNorm_le hb _

lemma norm_le (h : MatrixBound A C) (hc : 0 ≤ C) : ‖matrixOp A‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hc h.bound

lemma diff (h : MatrixBound A C) (g : MatrixBound B L)
    (hAB : ∀ᵐ x ∂volume, ‖A x-B x‖ ≤ H) (v : CField d) :
    ‖matrixOp A v - matrixOp B v‖ ≤ H * ‖v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [h.acts v,g.acts v,hAB,Lp.coeFn_sub (matrixOp A v) (matrixOp B v)]
    with x ha hb hc hd
  rw [hd,Pi.sub_apply,ha,hb]
  exact (A x - B x).le_of_opNorm_le hc _

end MatrixBound
end FLRW
