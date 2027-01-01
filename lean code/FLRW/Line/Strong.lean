import FLRW.Line.Radii

/-! The directional maximal estimate, with exactly the constant of §2.3. -/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ} {q : ℝ}

def maxCost (q : ℝ) : ℝ := 2^q * (3*q/(q-1))

theorem maxCost_eq (q : ℝ) : maxCost q = 6*q*2^(q-1)/(q-1) := by
  rw [maxCost,rpow_sub (by norm_num : (0:ℝ) < 2),rpow_one]
  ring

theorem maxCost_pos (hq : 1 < q) : 0 < maxCost q := by
  have hq' := sub_pos.mpr hq
  have hq₀ := zero_lt_one.trans hq
  unfold maxCost
  positivity

theorem maxCost_ofReal (hq : 1 < q) : ENNReal.ofReal (maxCost q) =
    (2 : ℝ≥0∞)^q * (3 * ENNReal.ofReal q / ENNReal.ofReal (q-1)) := by
  have hq₀ := zero_lt_one.trans hq
  rw [maxCost,ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) hq₀.le,
    ENNReal.ofReal_div_of_pos (sub_pos.mpr hq),ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem centered_shift {f : ℝ → ℝ≥0∞} (hf : Measurable f) (x : ℝ) :
    centeredMaximal (fun t => f (x+t)) 0 = centeredMaximal f x := by
  unfold centeredMaximal intervalMaximal
  apply iSup_congr
  intro r
  have he : (fun z => x + z) ⁻¹' ball x r.val = ball 0 r.val := by
    ext t
    simp only [mem_preimage,mem_ball,dist_eq_norm_sub,add_sub_cancel_left,sub_zero]
  rw [Real.volume_ball,Real.volume_ball,←
    (measurePreserving_add_left volume x).setLIntegral_comp_preimage measurableSet_ball hf,he]

theorem dirMax_line (i : Fin (d+1)) {f : Space (d+1) → ℝ≥0∞} (hf : Measurable f)
    (y : Transverse d) (t : ℝ) :
    dirMax i f (lineAt i y t) = centeredMaximal (fun s => f (lineAt i y s)) t := by
  have h := centered_shift (hf.comp (lineAt_cont i y).measurable) t
  simpa only [dirMax,Function.comp_def,lineAt_shift] using h

theorem dirMax_strong (i : Fin d) {f : Space d → ℝ≥0∞} (hf : Measurable f)
    (hq : 1 < q) :
    (∫⁻ x, dirMax i f x ^ q) ≤ ENNReal.ofReal (maxCost q) * ∫⁻ x, f x ^ q := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [lineAt_integral i ((dirMax_meas i hf).pow_const q),
      lineAt_integral i (hf.pow_const q),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,maxCost_ofReal hq]
    apply lintegral_mono
    intro y
    simp_rw [dirMax_line i hf]
    exact Line.strong (fun r : Ioi (0:ℝ) => r.val) (fun r => r.2)
      (hf.comp (lineAt_cont i y).measurable) hq

end FLRW
