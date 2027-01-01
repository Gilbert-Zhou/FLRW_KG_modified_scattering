import FLRW.Linear.Propagator

/-! Strong continuity in the original orders by dominated convergence in Fourier space. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace FLRW
variable {d : ℕ} {s t R : ℝ} {w : CField d}

theorem freqPair_sub (u v : Data d) :
    freqPair (u-v) =ᵐ[volume] freqPair u - freqPair v := by
  have h := (freqPair_add u ((-1:ℝ) • v)).trans
    (Filter.EventuallyEq.rfl.add (freqPair_smul (-1:ℝ) v))
  simpa only [neg_one_smul,sub_eq_add_neg] using h

theorem norm_sub_sq_le_twice {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖u-v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2).trans ?_
  nlinarith [sq_nonneg (‖u‖-‖v‖)]

theorem energyWeight_sub (ξ : Space d) (z z' : CPlane) :
    energyWeight ξ (z - z') ≤ 2 * (energyWeight ξ z + energyWeight ξ z') := by
  simp only [energyWeight,Prod.fst_sub,Prod.snd_sub]
  have hb := (bracket_pos ξ).le
  refine (add_le_add (mul_le_mul_of_nonneg_left (norm_sub_sq_le_twice z.1 z'.1) hb)
    (div_le_div_of_nonneg_right (norm_sub_sq_le_twice z.2 z'.2) hb)).trans_eq ?_
  ring

theorem energyWeight_continuous (ξ : Space d) : Continuous (energyWeight ξ) :=
  (continuous_const.mul (continuous_fst.norm.pow 2)).add
    ((continuous_snd.norm.pow 2).div_const _)

theorem energyWeight_meas {F : Space d → CPlane} (hF : AEStronglyMeasurable F volume) :
    AEStronglyMeasurable (fun ξ => energyWeight ξ (F ξ)) volume := by
  have hb := continuous_bracket.aestronglyMeasurable (μ := (volume : Measure (Space d)))
  simp only [energyWeight,div_eq_mul_inv]
  exact (hb.mul (hF.fst.norm.pow 2)).add
    ((hF.snd.norm.pow 2).mul (continuous_bracket.measurable.inv.aestronglyMeasurable))

theorem tendsto_scaled_sq_zero {X : Type*} {l : Filter X} {f g : X → ℝ}
    (h0 : ∀ᶠ x in l, 0 ≤ f x) (h : ∀ᶠ x in l, f x ^ 2 ≤ g x)
    (hg : Tendsto g l (𝓝 0)) : Tendsto f l (𝓝 0) := by
  have hsq := squeeze_zero' (Eventually.of_forall fun x => sq_nonneg (f x)) h hg
  have hlim := hsq.sqrt
  rw [sqrt_zero] at hlim
  exact hlim.congr' (h0.mono fun x hx => sqrt_sq hx)

namespace Model
variable (M : Model d)

def waveSymbol (w : CField d) (t : ℝ) (ξ : Space d) :=
  CPlane.lift (M.evolve t ξ) (ampPair w ξ)

theorem waveSymbol_continuous (w : CField d) (ξ : Space d) :
    ContinuousOn (fun y => M.waveSymbol w y ξ) forwardTime := by
  have hA := Volterra.time_slice M.evolve_continuous ξ
  exact (CPlane.lift_continuous.comp_continuousOn hA).clm_apply continuousOn_const

theorem waveSymbol_meas (w : CField d) (ht : 0 ≤ t) :
    AEStronglyMeasurable (M.waveSymbol w t) volume :=
  measurable_applySymbol (M.continuous_evolve ht) (freqPair_meas (unpack w))

theorem waveSymbol_bound (w : CField d) (ht : 0 ≤ t) (hR : t ≤ R) (ξ : Space d) :
    energyWeight ξ (M.waveSymbol w t ξ) ≤ M.localLower R * M.energyBound * quad (ampPair w ξ) := by
  rw [mul_assoc]
  exact (M.cost_local_lower ht hR ξ _).trans
    (mul_le_mul_of_nonneg_left (M.cost_evolve ht ξ _) (M.localLower_pos R).le)

def waveDifference (s : ℝ) (w : CField d) (t y : ℝ) (ξ : Space d) :=
  weight s 0 ξ ^ 2 * energyWeight ξ (M.waveSymbol w y ξ - M.waveSymbol w t ξ)

theorem waveDifference_bound (s : ℝ) (w : CField d) (ht : 0 ≤ t) (htR : t ≤ R)
    {y : ℝ} (hy : 0 ≤ y) (hyR : y ≤ R) (ξ : Space d) :
    ‖M.waveDifference s w t y ξ‖ ≤
      4 * (M.localLower R * M.energyBound) * pairDensity s 0 (unpack w) ξ := by
  rw [waveDifference,Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (sq_nonneg _) (energyWeight_nonneg _ _))]
  refine (mul_le_mul_of_nonneg_left ((energyWeight_sub ξ _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add (M.waveSymbol_bound w hy hyR ξ)
      (M.waveSymbol_bound w ht htR ξ)) (by norm_num))) (sq_nonneg _)).trans_eq ?_
  unfold pairDensity ampPair
  ring

theorem waveDifference_limit (hw : InH s 0 w) (ht : 0 ≤ t) :
    Tendsto (fun y => ∫ ξ, M.waveDifference s w t y ξ) (𝓝[forwardTime] t) (𝓝 0) := by
  let R := t+1
  have htR : t < R := by dsimp [R]; linarith
  have hlim : Tendsto (fun y => ∫ ξ, M.waveDifference s w t y ξ) (𝓝[forwardTime] t)
      (𝓝 (∫ _ : Space d, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ξ => 4 * (M.localLower R * M.energyBound) * pairDensity s 0 (unpack w) ξ)
        ?_ ?_ (hw.pair_integrable.const_mul _) ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact ((continuous_weight s 0).aestronglyMeasurable.pow 2).mul
        (energyWeight_meas ((M.waveSymbol_meas w hy).sub (M.waveSymbol_meas w ht)))
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds htR)]
        with y hy hyR
      exact Eventually.of_forall (M.waveDifference_bound s w ht htR.le hy (le_of_lt hyR))
    · filter_upwards with ξ
      have h : Tendsto (fun y => M.waveSymbol w y ξ) (𝓝[forwardTime] t) (𝓝 (M.waveSymbol w t ξ)) :=
        M.waveSymbol_continuous w ξ t ht
      have hh := (((energyWeight_continuous ξ).tendsto _).comp
        (h.sub (tendsto_const_nhds (x := M.waveSymbol w t ξ)))).const_mul (weight s 0 ξ ^ 2)
      simpa only [waveDifference,Function.comp_def,sub_self,show energyWeight ξ 0 = 0 by simp [energyWeight],
        mul_zero] using hh
  simpa only [integral_zero] using hlim

end Model
end FLRW
