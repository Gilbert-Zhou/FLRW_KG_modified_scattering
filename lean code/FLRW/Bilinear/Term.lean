import FLRW.Bilinear.Mean

noncomputable section
open Real MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace FLRW.Bilinear
open Taylor
variable {d : ℕ} {i : Fin d} {f g b : Space d → ℂ} {u : CField d}
  {x : Space d} {z S ρ e K A B D I L a p : ℝ} {v w j k : ℂ}
  {T : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℂ}

lemma Bounds.fixed (h : Bounds T e K) (hwv : ‖w‖ ≤ ‖v‖) (hv : ‖v‖ ≤ 1)
    (hz : w = 0 → j = 0)
    (hs : ‖v-w‖ ≤ |z| * ‖j‖ + 2*|z|^2*D) :
    ‖(T v-T w) j j‖ ≤ 12*K*budget e ‖w‖ ‖j‖ D z := by
  by_cases hj : j = 0
  · simp [hj,budget,size]
  have hw := norm_pos_iff.mpr (mt hz hj)
  have hb := norm_pos_iff.mpr hj
  have hC := h.change hw hwv hv (fun ht => hs.trans (taylor_step hw hb ht))
  exact (le_apply _ _ _).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC hb.le) hb.le).trans_eq (by unfold budget size;ring))

lemma Bounds.moving (h : Bounds T e K)
    (ha : A ≤ ‖v‖) (hv : ‖v‖ ≤ 1) (hA : 0 ≤ A) (hb : 0 ≤ B)
    (hz : A = 0 → B = 0) (hj : ‖j‖ ≤ B) (hk : ‖k‖ ≤ B) (hs : ‖k-j‖ ≤ 2*|z| * D) :
    ‖T v (k-j) k‖+‖T v j (k-j)‖ ≤ 4*K*budget e A B D z := by
  rcases hb.eq_or_lt with he|hb
  · have h₁ := norm_le_zero_iff.mp (hj.trans_eq he.symm)
    have h₂ := norm_le_zero_iff.mp (hk.trans_eq he.symm)
    simp [h₁,h₂,← he,budget,size]
  have hp := lt_of_le_of_ne hA (fun e => hb.ne' (hz e.symm))
  have hδ := step_abs (A:=A) hb ((norm_sub_le k j).trans (by linarith)) hs
  have ht := h.smaller hp ha hv
  have hnn := h.nonneg
  calc
    _ ≤ ‖T v‖*‖k-j‖*‖k‖+‖T v‖*‖j‖*‖k-j‖ := add_le_add (le_apply _ _ _) (le_apply _ _ _)
    _ ≤ ‖T v‖*‖k-j‖*B+‖T v‖*B*‖k-j‖ := by gcongr
    _ = 2*B*(‖T v‖*‖k-j‖) := by ring
    _ ≤ 2*B*((K*A^(e-1))*(2*B*min 1 (|z| * speed A B D))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul ht hδ (norm_nonneg _) (by positivity)) (by positivity)
    _ = _ := by unfold budget size;ring

lemma split_term (v w k j : ℂ) (T : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℂ) :
    ‖T v k k - T w j j‖ ≤ ‖(T v-T w) j j‖ +
      (‖T v (k-j) k‖ + ‖T v j (k-j)‖) := by
  have h₀ : T v k k - T w j j =
    (T v-T w) j j + (T v (k-j) k + T v j (k-j)) := by
    simp only [sub_apply,map_sub]
    abel
  rw [h₀]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))

end FLRW.Bilinear
