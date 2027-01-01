import PDE.Analysis.MeasureTheory.Maximal.Interval.Strong
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology
#check Vitali.exists_disjoint_subfamily_covering_enlargement
#check intervalMaximal_le_truncated_add
#check ae_intervalMaximal_lt_top
#check lintegral_rpow_eq_lintegral_superlevel
#check lintegral_rpow_eq_lintegral_truncated
#check intervalMaximal_iSup
#check intervalMaximal_mono
#print axioms Vitali.exists_disjoint_subfamily_covering_enlargement
#print axioms intervalMaximal_le_truncated_add
#print axioms ae_intervalMaximal_lt_top
#print axioms lintegral_rpow_eq_lintegral_superlevel
#print axioms lintegral_rpow_eq_lintegral_truncated
#print axioms intervalMaximal_iSup
#print axioms intervalMaximal_mono
example {p : ℝ} (hp : 1 < p) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hfin : ∀ᵐ x ∂volume, f x < ⊤) :
    (∫⁻ x, f x ^ p) = ENNReal.ofReal (p - 1) * ∫⁻ t in Ioi (0 : ℝ),
      (∫⁻ x in {x | ENNReal.ofReal t < f x}, f x) * ENNReal.ofReal (t ^ (p-2)) :=
  lintegral_rpow_eq_lintegral_truncated volume hf hfin hp
