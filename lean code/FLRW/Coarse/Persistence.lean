import FLRW.Coarse.Bound
import FLRW.Evolution.Global

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t τ : ℝ}
  {U : LowConstants} {W u v : CField d} {P : SquarePartition d} {j : ℕ}
  {a : Amplitude d}

variable {x R : ℝ}

namespace ComparisonData
variable (q : M.ComparisonData P s b η U)

lemma compact_bound (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size)
    (hk : M.BandBounds P s b η U.poly 1 K) (hη : 0 < η) (hi : InH s r (a 0)) (hr : 0 ≤ R) :
    ∃ L, 0 ≤ L ∧ ∀ y ∈ Icc 0 R, HBound s r (a y) L := by
  have hv := P.plancherel.mp hi
  have hd := h.nonneg
  have hc := q.coarseCost_pos hk.pos
  obtain ⟨C,hC⟩ := P.weights s r
  obtain ⟨D,hD⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=R)).exists_bound_of_continuousOn
    (h.traj.continuous.mono Icc_subset_Ici_self)
  let A := q.coarseCost K*(1+R)
  let B := q.coarseCost K*(1+R)^M.paraOrder*δ^M.p
  let L := 2*C*(D+(2*A*bandNorm s r (bands P (a 0))+2*B*marginNorm η r))
  refine ⟨max 0 L,le_max_left _ _,?_⟩
  intro y hy
  have hm := q.compact_major h hs hk hη hy r
  have hf := hm.finite hη hv
  have hn := hm.norm hη (by positivity) (by positivity) hv
  exact ⟨P.plancherel.mpr hf,(hC.h_bound hf).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (hD y hy) hn) (mul_pos two_pos hC.pos).le).trans (le_max_right _ _))⟩

theorem high_trajectory (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size)
    (hk : M.BandBounds P s b η U.poly 1 K) (hη : 0 < η) (hi : InH s r (a 0))
    (hr : M.Regular s) (hβ : 1 ≤ M.β) (hb : Suborder d s b) :
    M.Trajectory s r forwardTime a := by
  have ht : ∀ y ≥ (0:ℝ), ∃ R, 0 ≤ R ∧
      ∀ x ∈ Icc (0:ℝ) y, ∀ v, M.Trajectory s r (Icc 0 x) v →
        v 0 = a 0 → HBound s r (v x) R := by
    intro y hy
    obtain ⟨L,hl,hL⟩ := q.compact_bound h hs hk hη hi hy
    refine ⟨L,hl,?_⟩
    intro x hx v hv he
    have he' := (hv.lower hb 0).unique (h.traj.mono Icc_subset_Ici_self ordConnected_Icc)
      hβ (left_mem_Icc.mpr hx.1) he (right_mem_Icc.mpr hx.1)
    rw [he']
    exact hL x hx
  obtain ⟨v,hv,he⟩ := global_trajectory hr hβ hi ht
  exact hv.congr ((hv.lower hb 0).unique h.traj hβ (show (0:ℝ) ≤ 0 from le_rfl) he).symm

end ComparisonData
end FLRW.Model
