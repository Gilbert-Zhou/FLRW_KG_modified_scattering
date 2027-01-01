import FLRW.Band.Multiplier
import FLRW.Band.Projected

noncomputable section
open Real Filter Topology Set MeasureTheory
open scoped ComplexConjugate
namespace FLRW
variable {d : ℕ} {C D H : ℝ} {f g : Space d → ℂ} {u v : CField d}

variable {j : ℕ}

def bandSet (d j : ℕ) := {ξ : Space d | freq j/4 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 4*freq j}

lemma bandSet_meas (d j : ℕ) : MeasurableSet (bandSet d j) :=
  (isClosed_le continuous_const continuous_norm |>.inter
    (isClosed_le continuous_norm continuous_const)).measurableSet

def bandMask (d j : ℕ) : Space d → ℂ := (bandSet d j).indicator (fun _ => 1)

def Q (d j : ℕ) : COp d := fm (bandMask d j)

lemma bandMask_bound (d j : ℕ) : MultBound (bandMask d j) 1 := by
  refine ⟨aestronglyMeasurable_const.indicator (bandSet_meas d j),?_⟩
  filter_upwards with ξ
  rw [bandMask,Set.indicator]
  split <;> simp

lemma Q_ae (j : ℕ) (u : CField d) :
    (FT (Q d j u) : Space d → ℂ) =ᵐ[volume] (bandSet d j).indicator (FT u) := by
  filter_upwards [(bandMask_bound d j).fm_ae u] with ξ hx
  rw [Q,hx,bandMask,Set.indicator,Set.indicator]
  split <;> simp

lemma Q_contraction (j : ℕ) (u : CField d) : ‖Q d j u‖ ≤ ‖u‖ :=
  ((bandMask_bound d j).fm_bound u).trans_eq (one_mul _)

lemma Q_idem (j : ℕ) (u : CField d) : Q d j (Q d j u) = Q d j u := by
  apply FT.injective
  apply Lp.ext
  filter_upwards [Q_ae j u,Q_ae j (Q d j u)] with ξ hu h
  rw [h,Set.indicator]
  split
  · rfl
  next h' => rw [hu,indicator_of_notMem h']

lemma Q_inner (j : ℕ) (u v : CField d) :
    inner ℂ (Q d j u) v = inner ℂ u (Q d j v) := by
  rw [← FT.inner_map_map,← FT.inner_map_map u (Q d j v),L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Q_ae j u,Q_ae j v] with ξ hu hv
  rw [hu,hv,Set.indicator,Set.indicator]
  split <;> simp

def OnBand (j : ℕ) (u : CField d) : Prop :=
  ∀ᵐ ξ ∂volume, ξ ∉ bandSet d j → FT u ξ = 0

lemma Q_onBand (j : ℕ) (u : CField d) : OnBand j (Q d j u) := by
  filter_upwards [Q_ae j u] with ξ h h'
  rw [h,indicator_of_notMem h']

lemma OnBand.fixed (h : OnBand j u) : Q d j u = u := by
  apply FT.injective
  apply Lp.ext
  filter_upwards [Q_ae j u,h] with ξ hu hx
  rw [hu,Set.indicator]
  split
  · rfl
  next h' => exact (hx h').symm

lemma SquarePartition.onBand (P : SquarePartition d) (hj : 1 ≤ j) (u : CField d) :
    OnBand j (P.project j u) := by
  filter_upwards [P.project_ae j u] with ξ hu hξ
  have he : ξ ∉ tsupport (P.symbol j) := by
    intro h
    obtain ⟨h1,h2⟩ := P.annulus j hj h
    exact hξ ⟨by linarith [freq_pos j],by linarith [freq_pos j]⟩
  rw [hu,image_eq_zero_of_notMem_tsupport he,zero_smul]

end FLRW
