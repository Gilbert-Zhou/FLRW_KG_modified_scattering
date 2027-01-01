import FLRW.Paralinear.Matrix
import FLRW.Partition.Commutator

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
open Taylor
variable {d : ℕ} {C L H τ θ b γ : ℝ} {u v : CField d}


def df (D : ℂ → Der) (u : CField d) := matrixOp (fun x => D (u x))

variable {D : ℂ → Der} {A : MatrixField d}

lemma derivative_matrix (hd : Continuous D) (hu : ∀ᵐ x ∂volume, ‖u x‖ ≤ L)
    (hb : ∀ z : ℂ, ‖z‖ ≤ L → ‖D z‖ ≤ C) : MatrixBound (fun x => D (u x)) C :=
  ⟨hd.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u),hu.mono fun x hx => hb _ hx⟩

lemma derivative_bounded (hd : Continuous D) (hu : Bounded u) :
    ∃ C, MatrixBound (fun x => D (u x)) C := by
  obtain ⟨C,hc⟩ := (isCompact_closedBall (0:ℂ) (supNorm u)).exists_bound_of_continuousOn
    hd.continuousOn
  exact ⟨C,derivative_matrix hd hu.ae_le (fun z hz => hc z (by simpa using hz))⟩

theorem df_ae (hd : Continuous D) (hu : Bounded u) (v : CField d) :
    (df D u v : Space d → ℂ) =ᵐ[volume] fun x => D (u x) (v x) :=
  (derivative_bounded hd hu).choose_spec.acts v

theorem df_diff (hd : Continuous D) (hu : Bounded u) (hv : Bounded v)
    (hh : ∀ᵐ x ∂volume, ‖D (u x) - D (v x)‖ ≤ H) (w : CField d) :
    ‖df D u w - df D v w‖ ≤ H * ‖w‖ :=
  (derivative_bounded hd hu).choose_spec.diff (derivative_bounded hd hv).choose_spec hh w

theorem MatrixBound.move_le (h : MatrixBound A C) (y : Space d)
    (hh : ∀ᵐ x ∂volume, ‖A (x+y)-A x‖ ≤ L) (v : CField d) :
    ‖move y (matrixOp A v) - matrixOp A (move y v)‖ ≤ L * ‖v‖ := by
  rw [← (move y).norm_map v]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [move_rep y (h.acts v).symm,h.acts (move y v),move_ae y v,hh,
    Lp.coeFn_sub (move y (matrixOp A v)) (matrixOp A (move y v))] with x ha hb hc hd he
  rw [he,Pi.sub_apply,ha,hb,hc]
  exact (A (x+y)-A x).le_of_opNorm_le hd _

theorem SquarePartition.comm_matrix (P : SquarePartition d) (ht : 0 ≤ τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : MatrixField d} {L H : ℝ}, MatrixBound A L → 0 ≤ H →
      (∀ y, ∀ᵐ x ∂volume, ‖A (x+y)-A x‖ ≤ H * ‖y‖^τ) → ∀ j (u : CField d),
      ‖P.project j (matrixOp A u) - matrixOp A (P.project j u)‖ ≤ C * freq j^(-τ) * H * ‖u‖ := by
  obtain ⟨C,hc,h⟩ := P.commutator_le ht
  exact ⟨C,hc,fun {_ _ _} ha hh hk j u => h j _ _ _ hh (fun y => ha.move_le y (hk y) u)⟩

end FLRW
