import FLRW.Line.RealMax

/-! Directional derivative control of increments on either side of the base point. -/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f g : Space d → E}

def LineDeriv (i : Fin d) (f g : Space d → E) : Prop :=
  ∀ x : Space d, ∀ t : ℝ,
    HasDerivAt (fun r : ℝ => f (x + r • axis i)) (g (x + t • axis i)) t

theorem LineDeriv.ftc {i : Fin d} (h : LineDeriv i f g) (hg : Continuous g)
    (x : Space d) (z : ℝ) :
    (∫ t in (0:ℝ)..z, g (x + t • axis i)) = f (x+z • axis i) - f x := by
  have hc : Continuous (fun t : ℝ => g (x+t • axis i)) :=
    hg.comp (continuous_const.add (continuous_id.smul continuous_const))
  simpa only [zero_smul,add_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => h x t) (hc.intervalIntegrable 0 z)

theorem segment_bound {G : ℝ → E} (hg : Continuous G) (z : ℝ) :
    ‖∫ t in (0:ℝ)..z, G t‖ ≤ ∫ t in ball (0:ℝ) |z|, ‖G t‖ := by
  have hs : uIoc 0 z ⊆ Icc (-|z|) |z| := uIoc_subset_uIcc.trans
    ((ordConnected_Icc (a := -|z|) (b := |z|)).uIcc_subset
      ⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩ ⟨neg_abs_le _,le_abs_self _⟩)
  rw [Real.ball_zero_eq_Ioo,← integral_Icc_eq_integral_Ioo]
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    (setIntegral_mono_set hg.norm.integrableOn_Icc
      (.of_forall fun _ => norm_nonneg _) (Filter.Eventually.of_forall hs))

theorem LineDeriv.increment {i : Fin d} (h : LineDeriv i f g) (hg : Continuous g)
    {x : Space d} (hx : dirMax i (fun w => ENNReal.ofReal ‖g w‖) x < ⊤) (z : ℝ) :
    ‖f (x + z • axis i) - f x‖ ≤ 2 * |z| * maxAlong i g x := by
  by_cases hz : z = 0
  · simp [hz]
  have hc : Continuous (fun t : ℝ => g (x+t • axis i)) :=
    hg.comp (continuous_const.add (continuous_id.smul continuous_const))
  rw [← h.ftc hg]
  refine (segment_bound hc z).trans (maxAlong_ball i hx (abs_pos.mpr hz) ?_)
  rw [Real.ball_zero_eq_Ioo]
  exact hc.norm.integrableOn_Icc.mono_set Ioo_subset_Icc_self

end FLRW
