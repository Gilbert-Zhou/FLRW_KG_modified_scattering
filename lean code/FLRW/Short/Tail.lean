import FLRW.Short.Endpoint

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s r C R y : ℝ} {a : Amplitude d} {u v : CField d}
  {E : Set ℝ}

lemma Fixed.final_expr (ha : M.Fixed s r R forwardTime univ v a)
    (h : M.Window s r C R forwardTime) (y : ℝ) :
    a y = v - ∫ t in Ioi y, M.cropped forwardTime a t := by
  rw [ha.eq y,anchored_terminal (h.strong ha.cont ha.bound).low]

lemma Window.tail_bound (h : M.Window s r C R forwardTime) (hβ : 1 < M.β)
    (ha : M.Fixed s r R forwardTime univ v a) (hy : 0 ≤ y) :
    HBound s r (a y-v) (C / (M.β-1) * R^M.p * M.fade y) := by
  rw [ha.final_expr h y,sub_right_comm,sub_self,zero_sub]
  have hi := ((h.strong ha.cont ha.bound).restrict (Ioi y)).bound
    (h.integrable.mul_const R).integrableOn (.of_forall (h.bound ha.bound))
  refine hi.neg.mono (le_of_eq ?_)
  rw [integral_mul_const]
  unfold windowCost
  rw [integral_mul_const]
  have he : EqOn (forwardTime.indicator M.fade) M.fade (Ioi y) :=
    fun _ ht => indicator_of_mem (show (0:ℝ) ≤ _ from hy.trans (le_of_lt ht)) _
  rw [setIntegral_congr_fun measurableSet_Ioi he,fade_tail hβ,
    show M.p = M.k + 1 by unfold k; ring,Real.rpow_add_of_nonneg h.rad M.k_pos.le zero_le_one,
    Real.rpow_one]
  ring

def shortConst (M : Model d) (C : ℝ) := C / (M.β-1) * (2:ℝ)^M.p

lemma shortConst_pos (hc : 0 < C) (hβ : 1 < M.β) : 0 < M.shortConst C := by
  have := sub_pos.mpr hβ
  unfold shortConst
  positivity

theorem Window.tail (h : M.Window s r C R forwardTime) (hβ : 1 < M.β)
    (ha : M.Fixed s r R forwardTime E u a) (hu : HBound s r u (R/2)) (hy : 0 ≤ y) :
    HBound s r (a y-M.endAt forwardTime E univ u a)
      (M.shortConst C * hNorm s r u ^ M.p * M.fade y) := by
  have ht := (h.tight ha hu).reanchor univ
  have hi := (h.shrink (ht.bound 0).nonneg (by linarith [hu.2])).tail_bound hβ ht hy
  rwa [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (hNorm_nonneg _ _ _),
    ← mul_assoc,← shortConst] at hi

end FLRW.Model
