import FLRW.Spaces
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Zero extension on a compact spatial set as a bounded map into L². -/
noncomputable section
open MeasureTheory Set Filter
namespace FLRW.CompactField
variable {d : ℕ} {K : Set (Space d)} [CompactSpace K]

open scoped Classical in
def zeroExt (g : C(↥K,ℝ)) (x : Space d) : ℝ :=
  if hx : x ∈ K then g ⟨x,hx⟩ else 0

theorem measurable_zeroExt (g : C(↥K,ℝ)) : Measurable (zeroExt g) := by
  classical
  exact g.continuous.measurable.dite (measurable_const (a := (0:ℝ)))
    (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace K)).measurableSet

theorem zeroExt_le (g : C(↥K,ℝ)) (x : Space d) :
    ‖zeroExt g x‖ ≤ ‖g‖ * ‖K.indicator (fun _ => (1:ℝ)) x‖ := by
  by_cases h : x ∈ K
  · rw [zeroExt,dite_eq_left h,indicator_of_mem h,norm_one,mul_one]
    exact g.norm_coe_le_norm _
  · simp [zeroExt,h]

theorem ind_mem (K : Set (Space d)) [CompactSpace K] :
    MemLp (K.indicator (fun _ => (1:ℝ))) 2 volume := by
  have hk : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  exact memLp_indicator_const _ hk.measurableSet.nullMeasurableSet 1 (.inr hk.measure_ne_top)

theorem zeroExt_mem (g : C(↥K,ℝ)) :
    MemLp (zeroExt g) 2 volume :=
  (ind_mem K).of_le_mul (measurable_zeroExt g).aestronglyMeasurable
    (.of_forall (zeroExt_le g))

def toField (g : C(↥K,ℝ)) : RField d := (zeroExt_mem g).toLp _

theorem toField_ae (g : C(↥K,ℝ)) : toField g =ᵐ[volume] zeroExt g :=
  (zeroExt_mem g).coeFn_toLp

theorem toField_bound (g : C(↥K,ℝ)) :
    ‖toField g‖ ≤ ‖(ind_mem K).toLp _‖ * ‖g‖ := by
  rw [mul_comm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [toField_ae g,(ind_mem K).coeFn_toLp] with x h1 h2
  rw [h1,h2]
  exact zeroExt_le _ _

def embed (K : Set (Space d)) [CompactSpace K] : C(↥K,ℝ) →L[ℝ] RField d :=
  LinearMap.mkContinuous
    { toFun := toField
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [toField_ae (f+g),toField_ae f,toField_ae g,
          Lp.coeFn_add (toField f) (toField g)] with x h1 h2 h3 h4
        rw [h1,h4,Pi.add_apply,h2,h3]
        by_cases h : x ∈ K <;> simp [zeroExt,h]
      map_smul' := by
        intro r f
        apply Lp.ext
        filter_upwards [toField_ae (r • f),toField_ae f,
          Lp.coeFn_smul r (toField f)] with x h1 h2 h3
        rw [RingHom.id_apply,h1,h3,Pi.smul_apply,h2]
        by_cases h : x ∈ K <;> simp [zeroExt,h] }
    ‖(ind_mem K).toLp _‖ toField_bound

end FLRW.CompactField
