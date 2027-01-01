import FLRW.Direction.Shift
import PDE.Analysis.MeasureTheory.Lp.Fubini
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

noncomputable section
open Real MeasureTheory Filter Set Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ} {u v W : CField d} {G H : Fin d → CField d}
  {w : Space d → ℂ} {x z : Space d} {a b y t : ℝ}

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

lemma shift_joint (u : CField d) (z : Space d) :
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

lemma shift_fibres (u : CField d) (z : Space d) :
    ∀ᵐ x ∂volume, Integrable (fun t : ℝ => u (x+t • z)) μ := by
  have h := shift_joint (μ:=μ) u z
  have hs := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  filter_upwards [hs.prod_left_ae] with x hx
  have hm : StronglyMeasurable (fun t : ℝ => u (x+t • z)) :=
    (Lp.stronglyMeasurable u).comp_measurable (continuous_const.add
      (continuous_id.smul continuous_const)).measurable
  exact ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hx).integrable
    (by norm_num)

lemma shift_local (u : CField d) (z : Space d) {E : Set (Space d)} (he : volume E < ∞) :
    Integrable (fun p : ℝ × Space d => u (p.2 + p.1 • z))
      (μ.prod (volume.restrict E)) := by
  have : IsFiniteMeasure (volume.restrict E) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have h := (shift_joint (μ:=μ) u z).restrict (s:=univ ×ˢ E)
  rw [← Measure.prod_restrict,Measure.restrict_univ] at h
  exact h.integrable (by norm_num)

lemma integral_shift_ae (u : CField d) (z : Space d)
    (hi : Integrable (fun t : ℝ => move (t • z) u) μ) :
    ((∫ t, move (t • z) u ∂μ : CField d) : Space d → ℂ) =ᵐ[volume]
      fun x => ∫ t : ℝ, u (x+t • z) ∂μ := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · exact fun E _ he => integrableOn_Lp_of_measure_ne_top _ (by norm_num) he.ne
  · exact fun E _ he => (shift_local (μ:=μ) u z he).integral_prod_right
  intro E hm he
  rw [← L2.inner_indicatorConstLp_one hm he.ne,← integral_inner hi]
  have hc := shift_local (μ:=μ) u z he
  refine Eq.trans ?_ (integral_integral_swap (f:=fun t x => u (x+t • z)) hc)
  apply integral_congr_ae
  filter_upwards with t
  rw [L2.inner_indicatorConstLp_one]
  exact integral_congr_ae (ae_restrict_of_ae (move_ae (t • z) u))

end FLRW
