import FLRW.Paralinear.Spatial
import FLRW.Paralinear.Cutoffs

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
open Taylor
variable {d : ℕ} {C L H τ θ b γ : ℝ} {u v : CField d}

namespace DiscJet
open Smoothing
variable {F : ℂ → ℂ} {D : ℂ → Der} {f g : CField d} {r E U : ℝ}

theorem split_bound (P : SquarePartition d) (j : ℕ) (h : DiscJet F D θ L C H)
    (hu : u ∈ ball d L) (hv : v ∈ ball d L) (hr : u-v ∈ ball d r)
    (hf : Acts F u f) (hg : Acts F v g)
    (he : ‖P.project j (df D v (u-v)) - df D v (P.project j (u-v))‖ ≤ E)
    (hn : 0 ≤ r) (hU : ‖u-v‖ ≤ U) :
    ‖P.project j f - df D u (P.project j u)‖ ≤
      (‖P.project j g‖ + C * ‖P.project j v‖) + E + 2*(H*r^θ*U) := by
  let A := P.project j g - df D u (P.project j v)
  let B := P.project j (df D v (u-v)) - df D v (P.project j (u-v))
  let G := df D u (P.project j (u-v)) - df D v (P.project j (u-v))
  let R := P.project j (f-g-df D v (u-v))
  have ha : ‖A‖ ≤ ‖P.project j g‖ + C * ‖P.project j v‖ :=
    (norm_sub_le _ _).trans (add_le_add le_rfl (h.bound hu _))
  have hH := h.cost
  have hh := mul_le_mul_of_nonneg_left hU (show 0 ≤ H*r^θ by positivity)
  have hg' : ‖G‖ ≤ H*r^θ*U := (h.diff hu hv hr _).trans
    ((mul_le_mul_of_nonneg_left (P.project_norm_le j (u-v)) (by positivity)).trans hh)
  have hR : ‖R‖ ≤ H*r^θ*U := (P.project_norm_le _ _).trans
    ((h.residual hu hv hr hf hg).trans hh)
  have hx : P.project j f - df D u (P.project j u) = A + B + (R-G) := by
    simp only [A,B,R,G,P.project_sub,map_sub]
    abel
  rw [hx,two_mul]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ha he))
    ((norm_sub_le _ _).trans (add_le_add hR hg')))

end DiscJet
end FLRW
