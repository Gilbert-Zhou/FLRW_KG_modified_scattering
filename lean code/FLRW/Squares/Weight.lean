import FLRW.Dyadic.Limit
import FLRW.Partition.Project

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
variable {d : ℕ} {s r A B C D K a b t : ℝ} {j : ℕ} {u v : CField d}
  {P : SquarePartition d} {ξ : Space d}

namespace Dyadic

theorem W_local (s r : ℝ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → y ≤ K*x → x ≤ K*y →
      W s r y ≤ C * W s r x := by
  let a := |s|+1
  have ha : 0 < a := by unfold a;positivity
  obtain ⟨C,hc,hC⟩ := upper (show s < a by unfold a;linarith [le_abs_self s]) r
  obtain ⟨D,hd,hD⟩ := lower (show -a < s by unfold a;linarith [neg_le_abs s]) r
  simp only [neg_neg] at hD
  refine ⟨(C+D)*K^a,by positivity,?_⟩
  intro x y hx hy h1 h2
  have hx0 := zero_lt_one.trans_le hx
  have hy0 := zero_lt_one.trans_le hy
  have hw := (W_pos hx s r).le
  rcases le_total x y with h|h
  · refine (hC _ _ hx h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_right hd.le) ?_ (by positivity) (by positivity)) hw)
    exact rpow_le_rpow (by positivity) ((div_le_iff₀ hx0).mpr h1) ha.le
  refine (hD _ _ hy h).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (le_add_of_nonneg_left hc.le) ?_ (by positivity) (by positivity)) hw)
  exact rpow_le_rpow (by positivity) ((div_le_iff₀ hy0).mpr h2) ha.le

end Dyadic
end FLRW
