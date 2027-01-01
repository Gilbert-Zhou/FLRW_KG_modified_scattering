import FLRW.Compare.Window

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {x t D : ℝ} {ξ : Space d}
open Plane
variable {O : ROp d} {θ : Space d → ℝ} {F : RField d} {X₀ : Data d}

lemma middle_window (M : Model d) (j : ℕ) (hy : 0 ≤ y) (hc : c ≤ 1) :
    M.WindowControl j y (M.middleWeight j c y) (M.slide j y) (M.slideAngle j y) := by
  refine ⟨hy,M.pairRot_slide j y,?_,M.middleWeight_simple j c y,?_⟩
  · exact (le_add_of_nonneg_right (inv_pos.mpr (M.oscScale_pos j y)).le).trans
      (middleWeight_controls hc hy M j)
  intro ξ hξ
  rw [M.slideAngle_eq hy hξ,fastAngle,show M.m*time y + (M.linearPhase (time y) ξ-M.m*time y) = M.linearPhase (time y) ξ by ring,sub_self,abs_zero]
  exact mul_nonneg M.phaseCost_pos.le (M.middleWeight_pos _ _ _).le

def lateWeight (M : Model d) (j : ℕ) (c y : ℝ) := exp (-c*y) + M.oscScale j y

lemma late_window (M : Model d) (j : ℕ) (hy : 0 ≤ y) (hc : c ≤ 1) :
    M.WindowControl j y (M.lateWeight j c y) 1 (fun _ => 0) := by
  have hp : M.oscScale j y ≤ M.lateWeight j c y := le_add_of_nonneg_left (exp_pos _).le
  refine ⟨hy,pairRot_id _,?_,?_,?_⟩
  · exact (Real.exp_le_exp.mpr (by nlinarith : -y ≤ -c*y)).trans
      (le_add_of_nonneg_right (M.oscScale_pos _ _).le)
  · rw [← M.speed_osc]
    exact (mul_le_of_le_one_left (M.oscScale_pos _ _).le
      (exp_le_one_iff.mpr (neg_nonpos.mpr hy))).trans hp
  · intro ξ hξ
    rw [add_zero]
    exact (M.phase_band_error hy hξ).trans (mul_le_mul_of_nonneg_left hp M.phaseCost_pos.le)

lemma WindowControl.observe (h : M.WindowControl j y B O θ)
    (hu : InH (1/2) 0 u) (hb : PairBand j u) :
    ‖M.disp y u-M.C₀ (time y) (O u)‖ ≤ √2*M.posBandCost*B*‖u‖ := by
  rw [mul_assoc (√2)]
  exact (M.linearData_spec (time_nonneg h.nn) hu).twist_position_l2
    (time_nonneg h.nn) h.rot hb (mul_nonneg M.posBandCost_pos.le h.nonneg)
    (fun _ he => h.position he)

lemma WindowControl.inject (h : M.WindowControl j y B O θ)
    (hf : OnBand j (complexify F)) :
    ‖O (M.source (time y) F)-M.G₀ (time y) F‖ ≤ √2*2*M.forceBandCost*B*‖F‖ := by
  have he := (M.source_spec (time_nonneg h.nn) F).twist_force_l2
    (time_nonneg h.nn) h.rot hf (mul_nonneg M.forceBandCost_pos.le h.nonneg)
    (fun _ ha => h.force ha)
  exact he.trans_eq (by ring)

end FLRW.Model
