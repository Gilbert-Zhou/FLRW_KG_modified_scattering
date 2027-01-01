import FLRW.Analysis.Translation
import FLRW.Analysis.SupNorm
import Mathlib.Analysis.Convex.Integral

/-! The spatial essential bound is closed in L². -/
noncomputable section
open Real MeasureTheory Filter Set Topology
namespace FLRW.Smoothing
variable {d : ℕ} {M : ℝ} {u : CField d}

def ball (d : ℕ) (M : ℝ) : Set (CField d) := {u | ∀ᵐ x ∂volume, ‖u x‖ ≤ M}

theorem ball_convex (d : ℕ) (M : ℝ) : Convex ℝ (ball d M) := by
  intro u hu v hv a b ha hb hab
  change ∀ᵐ x ∂volume, ‖(a • u + b • v) x‖ ≤ M
  filter_upwards [hu,hv,Lp.coeFn_smul a u,Lp.coeFn_smul b v,Lp.coeFn_add (a • u) (b • v)]
    with x hx hy h₁ h₂ h₃
  simp only [h₃,Pi.add_apply,h₁,h₂,Pi.smul_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)).trans_eq
    (by rw [← add_mul,hab,one_mul])

theorem ball_closed (d : ℕ) (M : ℝ) : IsClosed (ball d M) := by
  apply IsSeqClosed.isClosed
  intro u v hu ht
  obtain ⟨k,hk,hk'⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have he : ∀ᵐ x ∂volume, ∀ n, ‖u (k n) x‖ ≤ M := ae_all_iff.mpr fun _ => hu _
  change ∀ᵐ x ∂volume, ‖v x‖ ≤ M
  filter_upwards [he,hk'] with x hx hl
  exact le_of_tendsto hl.norm (.of_forall hx)

theorem ball_move (hu : u ∈ ball d M) (h : Space d) : move h u ∈ ball d M := by
  change ∀ᵐ x ∂volume, ‖move h u x‖ ≤ M
  filter_upwards [move_ae h u,(measurePreserving_add_right volume h).quasiMeasurePreserving.ae hu]
    with x he hx
  rw [he]
  exact hx

theorem ball_mean {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (hu : u ∈ ball d M) {F : X → Space d} (hf : Integrable (fun x => move (F x) u) μ) :
    (∫ x, move (F x) u ∂μ) ∈ ball d M :=
  (ball_convex d M).integral_mem (ball_closed d M) (.of_forall fun _ => ball_move hu _) hf

end FLRW.Smoothing
