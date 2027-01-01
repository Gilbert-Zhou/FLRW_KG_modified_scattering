import FLRW.Flow.Correspondence
import FLRW.Flow.Lipschitz

/-! A bounded physical solution satisfies the low-norm amplitude differential
equation. This argument does not assume a high-order composition theorem. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {s L γ : ℝ} {M : Model d} {a : Amplitude d} {u : Path d}
  {f : ℝ → RField d} {W : CField d}

def actualForce (M : Model d) (u : Path d) (y : ℝ) : RField d :=
  M.powerField (M.v u (time y)).1

theorem actualForce_spec (hb : ∀ t ≥ (0:ℝ), Bounded (M.v u t).1) :
    M.ForceOf u (M.actualForce u) :=
  fun _ hy => M.powerField_ae (hb _ (time_nonneg hy))

theorem actualForce_cont (hs : 1/2 ≤ s) (hu : (DataSpace d s).OnPath u)
    (hb : ∀ t ≥ (0:ℝ), Bounded (M.v u t).1 ∧ supNorm (M.v u t).1 ≤ L) :
    ContinuousOn (M.actualForce u) forwardTime := by
  have hv := (M.v_onPath_iff s u).mpr hu
  have h : ContinuousOn (fun t => (M.v u (time t)).1) forwardTime := (real_continuousOn (data_onPath_fst hv) (by linarith)).comp
    time_cont.continuousOn (show MapsTo time forwardTime forwardTime from fun _ hy => time_nonneg hy)
  intro t ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh := (tendsto_iff_norm_sub_tendsto_zero.mp (h t ht)).const_mul (M.p * L ^ M.k)
  rw [mul_zero] at hh
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact M.powerField_lipschitz (hb _ (time_nonneg hy)).1 (hb _ (time_nonneg hy)).2
    (hb _ (time_nonneg ht)).1 (hb _ (time_nonneg ht)).2

theorem slope_cont (M : Model d) (hf : ContinuousOn f forwardTime) :
    ContinuousOn (M.slope f) forwardTime := by
  have hP : ContinuousOn (fun y => (time y,f y)) forwardTime :=
    time_cont.continuousOn.prodMk hf
  have h := Continuous.comp_continuousOn M.source_joint hP
  exact M.logRate_cont.continuousOn.smul h

theorem FlowIntegral.deriv (hi : M.FlowIntegral a f) (hc : ContinuousOn f forwardTime)
    {y : ℝ} (hy : 0 < y) : HasDerivAt a (M.slope f y) y := by
  have h := M.slope_cont hc
  have hn := Ici_mem_nhds hy
  have hd := intervalIntegral.integral_hasDerivAt_right (forward_integrable h le_rfl hy.le)
    ⟨_,hn,h.aestronglyMeasurable measurableSet_Ici⟩
    (h.continuousAt hn)
  apply (hd.const_add (a 0)).congr_of_eventuallyEq
  filter_upwards [hn] with z hz
  rw [hi z hz,add_sub_cancel]

/-- Downgrade a solution constructed at order s to the competitor class. -/
theorem Solves.energy (hu : M.Solves s u) (hs : 1/2 ≤ s) : M.Solves (1/2) u :=
  ⟨data_onPath_mk
    (onPath_weaken (data_onPath_fst hu.1) (by linarith) le_rfl)
    (onPath_weaken (data_onPath_snd hu.1) (by linarith) le_rfl),hu.2⟩

theorem BackwardClass.equation (h : M.BackwardClass γ L W u a) :
    ContinuousOn a forwardTime ∧ M.ForceOf u (M.actualForce u) ∧
    ∀ y > (0:ℝ), HasDerivAt a (M.slope (M.actualForce u) y) y := by
  obtain ⟨hu,he,hb,_⟩ := h
  have ha := (he.paths (show (1:ℝ)/2 ≤ 1/2 from le_rfl)).mp hu.1
  have hf := actualForce_spec (fun t ht => (hb t ht).1)
  have hct := actualForce_cont le_rfl hu.1 hb
  have hi := (solves_iff_integral le_rfl he ha hf hct).mp hu
  exact ⟨field_continuousOn ha (by norm_num),hf,fun _ hy => hi.deriv hct hy⟩

end FLRW.Model
