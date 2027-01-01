import FLRW.Push.Bound

noncomputable section
open Real MeasureTheory Filter Set Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ} {u v W : CField d} {G H : Fin d → CField d}
  {w : Space d → ℂ} {x z : Space d} {a b y t : ℝ}

namespace Model
variable {s r b η δ μ r' : ℝ} {M : Model d} {U : LowConstants} {g : Amplitude d}
variable {C D K L : ℝ} {V : Space d → Space d}
open scoped FourierTransform ContDiff
variable {φ : Space d → ℂ} {A B : Amplitude d}
variable {R ε : ℝ} {ξ : Space d}

def fullCross (μ r y : ℝ) (u : CField d) := crossForm (fun ξ => bWeight μ r y ξ^2) u
def cutCross (μ R y : ℝ) (u : CField d) :=
  crossForm (fun ξ => powerTest μ R (rescaled y ξ)) u

lemma cross_gap (hu : InH μ r u) (hR : 0 < R) (y : ℝ) :
    ‖fullCross μ r y u - cutCross μ R y u‖ ≤ ∫ ξ, gapDensity μ r R y u ξ := by
  let q : Space d → ℝ := fun ξ => bWeight μ r y ξ ^ 2 - powerTest μ R (rescaled y ξ)
  have hm : Measurable q :=
    (((continuous_weight μ r).measurable.div_const _).pow_const _).sub
      ((powerTest_smooth hR μ).continuous.measurable.comp (rescaled_meas y))
  have he (ξ : Space d) : q (-ξ) = q ξ := by
    simp only [q,bWeight,rescaled,weight_neg,smul_neg,powerTest_even]
  have hh := cross_bound (u:=u) hm he (gap_integrable hR hu y)
  have hi := cross_weight hu y
  have ht : Integrable (fun ξ => (↑(powerTest μ R (rescaled y ξ)) : ℂ)*
      (FT u ξ*FT u (-ξ))) := by
    refine (hi.sub hh.1).congr (.of_forall fun ξ => ?_)
    simp only [Pi.sub_apply,q,Complex.ofReal_sub,sub_mul,sub_sub_cancel]
  unfold fullCross cutCross crossForm
  rw [← integral_sub hi ht]
  simp_rw [← sub_mul,← Complex.ofReal_sub]
  exact hh.2

theorem LowBounds.crossVanish (h : M.LowBounds b U δ g W) (hg : WeakGradient W G)
    (hw : Rep W w) (ht : TightDensity μ r g) :
    Tendsto (fun y => fullCross μ r y (g y)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R,hr,hR⟩ := ((h.smallGap ht _ (half_pos hε)).and (eventually_gt_atTop (0:ℝ))).exists
  have hh : Tendsto (fun y => cutCross μ R y (g y)) atTop (𝓝 0) := h.ring_test hg hw hR μ
  filter_upwards [hr,Metric.tendsto_nhds.mp hh _ (half_pos hε),eventually_ge_atTop (1:ℝ)]
    with y hy hh' hy1
  rw [dist_zero_right] at hh' ⊢
  exact (norm_le_norm_sub_add _ (cutCross μ R y (g y))).trans_lt
    ((add_lt_add_of_le_of_lt ((cross_gap (ht.1 y hy1) hR y).trans hy) hh').trans_eq (add_halves ε))

end Model
end FLRW
