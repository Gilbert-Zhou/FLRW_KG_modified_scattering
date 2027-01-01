import FLRW.Analysis.Difference
import FLRW.Analysis.LpDerivative
import PDE.Analysis.MeasureTheory.Lp.Fubini
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
open MeasureTheory Set Filter FLRW
open scoped ENNReal
#check MeasureTheory.memLp_prod_of_ae_eq_L2_sections
#check MeasureTheory.ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
#check MeasureTheory.L2.inner_indicatorConstLp_one
#check MeasureTheory.Measure.ae_ae_comm
#check IntervalIntegrable.ae_hasDerivAt_integral
#check MeasureTheory.Lp.coeFn_finsetSum
-- integral_inner is available at root, as recorded in Gaussian.log.
#check MeasureTheory.integrableOn_Lp_of_measure_ne_top
#print axioms MeasureTheory.memLp_prod_of_ae_eq_L2_sections
#print axioms MeasureTheory.ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
#print axioms MeasureTheory.L2.inner_indicatorConstLp_one
#print axioms MeasureTheory.Measure.ae_ae_comm
#print axioms IntervalIntegrable.ae_hasDerivAt_integral
#print axioms MeasureTheory.Lp.coeFn_finsetSum

#print axioms MeasureTheory.integrableOn_Lp_of_measure_ne_top

example {d : ℕ} (S : Set (Space d)) (hμ : volume S < ∞) (m : MeasurableSet S) (u : CField d) :
    inner ℂ (indicatorConstLp 2 m hμ.ne (1 : ℂ)) u = ∫ x in S, u x :=
  L2.inner_indicatorConstLp_one m hμ.ne u
example (f : ℝ → ℂ) (h : IntervalIntegrable f volume 0 1) :
    ∀ᵐ t, t ∈ Icc (0:ℝ) 1 → HasDerivAt (fun s => ∫ x in (0:ℝ)..s, f x) (f t) t := by
  filter_upwards [h.ae_hasDerivAt_integral] with t ht ht'
  rw [uIcc_of_le zero_le_one] at ht
  exact ht ht' 0 (left_mem_Icc.mpr zero_le_one)

example {d : ℕ} {μ : Measure ℝ} [IsFiniteMeasure μ] (u : CField d) (z : Space d) :
    MemLp (fun p : ℝ × Space d => u (p.2 + p.1 • z)) 2 (μ.prod volume) := by
  have hc : Continuous (fun t : ℝ => move (t • z) u) :=
    (move_continuous u).comp (continuous_id.smul (continuous_const (y:=z)))
  have hf : MemLp (fun t : ℝ => move (t • z) u) 2 μ :=
    (memLp_const (μ:=μ) (p:=2) ‖u‖).of_le hc.aestronglyMeasurable
      (.of_forall fun t => by rw [LinearIsometry.norm_map,norm_norm])
  have hm : Measurable (fun p : ℝ × Space d => p.2 + p.1 • z) :=
    (continuous_snd.add (continuous_fst.smul continuous_const)).measurable
  exact memLp_prod_of_ae_eq_L2_sections (U:=fun p : ℝ × Space d => u (p.2 + p.1 • z))
    hf ((Lp.stronglyMeasurable u).comp_measurable hm).aestronglyMeasurable
    (.of_forall fun t => (move_ae (t • z) u).symm)
