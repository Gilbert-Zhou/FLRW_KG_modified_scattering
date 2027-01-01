import PDE.Analysis.MeasureTheory.Maximal.Interval.Strong
import FLRW.Analysis.Modulus
open MeasureTheory Set
open scoped ENNReal
#check intervalMaximal
#check centeredMaximal
#check lowerSemicontinuous_intervalMaximal
#check lintegral_intervalMaximal_rpow_le
#check lintegral_ball_le_centeredMaximal
#check volume_preserving_piFinSuccAbove
#check PiLp.volume_preserving_ofLp
#check PiLp.volume_preserving_toLp
#print axioms intervalMaximal
#print axioms centeredMaximal
#print axioms lowerSemicontinuous_intervalMaximal
#print axioms lintegral_intervalMaximal_rpow_le
#print axioms lintegral_ball_le_centeredMaximal
#print axioms volume_preserving_piFinSuccAbove
#print axioms PiLp.volume_preserving_ofLp
#print axioms PiLp.volume_preserving_toLp
example {f : ℝ → ℝ≥0∞} (h : Measurable f) {q : ℝ} (hq : 1 < q) :
    (∫⁻ x, centeredMaximal f x ^ q) ≤
      (2 : ℝ≥0∞)^q * (4 * ENNReal.ofReal q / ENNReal.ofReal (q-1)) * ∫⁻ x, f x ^ q :=
  lintegral_intervalMaximal_rpow_le (fun r : Ioi (0:ℝ) => r.val) (fun r => r.2) h hq

example {d : ℕ} (i : Fin (d+1)) :
    MeasurePreserving (fun x : FLRW.Space (d+1) =>
      MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i x.ofLp) volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).comp (PiLp.volume_preserving_ofLp _)
