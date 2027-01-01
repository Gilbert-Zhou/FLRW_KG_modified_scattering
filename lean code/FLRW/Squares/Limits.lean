import FLRW.Squares.Weighted
import FLRW.Analysis.HLimits

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
variable {d : ℕ} {s r A B C D K a b t : ℝ} {j : ℕ} {u v : CField d}
  {P : SquarePartition d} {ξ : Space d}
variable {U V W : ℕ → CField d} {F : ℕ → ℕ → CField d} {X : Type*} {l : Filter X}
variable {f : ℕ → CField d}

lemma SquarePartition.WeightBound.bands_bound (h : P.WeightBound s r C) (hu : InH s r u) :
    bandNorm s r (bands P u) ≤ C*hNorm s r u := by
  have hh := h.pos
  have hn := hNorm_nonneg s r u
  have ht := (h.decompose hu).2
  nlinarith [sq_nonneg ‖P.project 0 u‖,show 0 ≤ C*hNorm s r u by positivity]

lemma SquarePartition.WeightBound.h_bound (h : P.WeightBound s r C)
    (hu : BandFinite s r (bands P u)) :
    hNorm s r u ≤ 2*C*(‖u‖+bandNorm s r (bands P u)) := by
  have hb := bandNorm_nonneg s r (bands P u)
  have hh := h.pos
  apply le_of_sq_le_sq _ (by positivity)
  refine (h.compose hu).2.trans ?_
  have hp := pow_le_pow_left₀ (norm_nonneg _) (P.project_norm_le 0 u) 2
  refine (mul_le_mul_of_nonneg_left (add_le_add hp le_rfl) (by positivity : 0 ≤ 2*C^2)).trans ?_
  linarith only [show 0 ≤ C^2*‖u‖*bandNorm s r (bands P u) by positivity,
    sq_nonneg (C*‖u‖),sq_nonneg (C*bandNorm s r (bands P u))]

lemma HTendsto.bandTight (h : HTendsto s r f atTop u) (hf : ∀ n, InH s r (f n))
    (P : SquarePartition d) : BandTight s r (fun n => bands P (f n)) := by
  obtain ⟨C,hC⟩ := P.weights s r
  have hh := h.tends.const_mul C
  rw [mul_zero] at hh
  refine BandTight.of_limit (fun n => P.plancherel.mp (hf n)) (P.plancherel.mp h.atLimit)
    (squeeze_zero (fun n => bandNorm_nonneg _ _ _) (fun n => ?_) hh)
  rw [← bands_sub]
  exact hC.bands_bound ((hf n).sub h.atLimit)

lemma BandTight.h_limit (h : BandTight s r (fun n => bands P (f n)))
    (ht : Tendsto f atTop (𝓝 u)) : HTendsto s r f atTop u := by
  have hc (j : ℕ) (_ : 1 ≤ j) :
      Tendsto (fun n => bands P (f n) j) atTop (𝓝 (bands P u j)) :=
    ((P.op j).continuous.tendsto _).comp ht
  obtain ⟨hu,hg⟩ := h.limit hc
  obtain ⟨C,hC⟩ := P.weights s r
  have hh := ((tendsto_iff_norm_sub_tendsto_zero.mp ht).add hg).const_mul (2*C)
  rw [zero_add,mul_zero] at hh
  refine ⟨P.plancherel.mpr hu,.of_forall fun n => P.plancherel.mpr (h.finite n),
    squeeze_zero (fun _ => hNorm_nonneg _ _ _) (fun n => ?_) hh⟩
  rw [← bands_sub]
  exact hC.h_bound (by rw [bands_sub];exact (h.finite n).sub hu)

end FLRW
