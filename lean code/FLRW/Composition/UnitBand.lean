import FLRW.Composition.Raise
import FLRW.Composition.ScaleCost

noncomputable section
open Real MeasureTheory Filter Set Topology
namespace FLRW.Model
open Smoothing Taylor Radial
variable {d : ℕ} {M : Model d} {D s b S γ A L t : ℝ}

lemma ScaleGap.band_unit (hg : M.ScaleGap D s b S γ) (hd : 0 < D)
    (ha : 0 ≤ A) (hl : 0 ≤ L) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 1 ≤ t → ∀ u : CField d,
      InBall (A*t^D) u → u ∈ ball d 1 → HBound b 0 u L →
        HBound S 0 (M.R (t*T) u) (C*t^S) := by
  obtain ⟨K,hK⟩ := phase_jet M hg.indices.pos hg.indices.small.le hg.below.le
  let B := (1+A)^(S-b) * L
  let U := 1+|M.κ| * |T|
  let Q := scaleCost S U B L
  have hb := hg.sub.1
  have hs := hg.indices.one
  have hB : 0 ≤ B := by unfold B; positivity
  have hU : 0 ≤ U := by unfold U; positivity
  have hQ : 0 ≤ Q := scaleCost_nn _ _ _ hl
  have hC : 0 ≤ scaledCost d S b γ K L := sqrt_nonneg _
  refine ⟨scaledCost d S b γ K L * Q,by positivity,?_⟩
  intro t ht u hR hball hu
  have ht0 := zero_lt_one.trans_le ht
  have hu' := hR.scale_bound ha ht hd.le (hg.sub.2.trans hg.above).le hu
  have hy : amp (-M.κ*(t*T)) ≤ U*t := by
    unfold U
    rw [amp,abs_mul,abs_neg,abs_mul,abs_of_pos ht0]
    linarith
  obtain ⟨hz,h1,h2,h3⟩ := scale_all hs hU hB ht (amp_pos _).le (hNorm_nonneg _ _ _) hl hy
    hu'.2 hg.first hg.second
  have hn := (norm_le_hNorm hu.1 (le_trans (by positivity) hb.le)).trans (hu.2.trans hz)
  obtain ⟨v,hv,hv'⟩ := (hK (t*T)).scaled hg.indices hu'.1 hball hu
    hg.strict0 hg.strict1 hn h1 h2 h3
  rw [hv.unique (show Acts _ u (M.R (t*T) u) from M.R_ae _ _)] at hv'
  rw [mul_assoc]
  exact hv'

end FLRW.Model
