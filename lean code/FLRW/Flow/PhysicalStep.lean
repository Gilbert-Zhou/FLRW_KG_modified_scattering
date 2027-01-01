import FLRW.Flow.PhysicalRate

/-! Real displacement and the complex trace. No velocity estimate is
used above the admissible velocity endpoint. -/
noncomputable section
open Real Set
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s r t A B η : ℝ} {X Y : CField d} {D : Data d}

def freeCost (M : Model d) := √2 * M.posConstant + M.m⁻¹ * (√2 * M.velConstant)

theorem pos_le_cost (M : Model d) : √2 * M.posConstant ≤ M.freeCost :=
  le_add_of_nonneg_right (mul_nonneg (inv_pos.mpr M.mass).le
    (mul_nonneg (sqrt_nonneg _) M.velConstant_nonneg))

theorem freeCost_nonneg (M : Model d) : 0 ≤ M.freeCost :=
  (mul_nonneg (sqrt_nonneg _) M.posConstant_nonneg).trans M.pos_le_cost

theorem Spectral.linear_errors (h : M.Spectral t X D) (ht : 0 ≤ t)
    (hs : 0 < s) (hr : r ∈ Icc 0 s) (hη : 0 ≤ η) (hA : 0 ≤ A)
    (hx : HBound s 0 X (A * exp (η * ell t))) :
    let E := T t ^ (-M.ρ s r + 3*η)
    HBound r 0 (complexify (D.1 - M.C₀ t X)) (√2 * M.posConstant * A * E) ∧
    (r ≤ s - 1/2 →
      HBound r 0 (complexify (D.2 - M.D₀ t X)) (√2 * M.velConstant * A * E)) := by
  have ha : 0 ≤ min (s-r) 2 := le_min (sub_nonneg.mpr hr.2) (by norm_num)
  have ha' := min_le_right (s-r) (2:ℝ)
  have h' := hx.1.weaken (by linarith [min_le_left (s-r) (2:ℝ)] : r + min (s-r) 2 ≤ s) le_rfl
  refine ⟨(h.position_estimate ht ha ha' h'.1).mono
    (M.scale_error hs hr ht hη hA (mul_nonneg (sqrt_nonneg _) M.posConstant_nonneg)
      (h'.2.trans hx.2)),fun hv => ?_⟩
  have hal : 1/2 ≤ min (s-r) 2 := le_min (by linarith) (by norm_num)
  exact (h.velocity_estimate ht hal ha' h'.1).mono
    (M.scale_error hs hr ht hη hA (mul_nonneg (sqrt_nonneg _) M.velConstant_nonneg)
      (h'.2.trans hx.2))

theorem Spectral.physical_step (h : M.Spectral t X D) (ht : 0 ≤ t)
    (hs : 0 < s) (hr : r ∈ Icc 0 s) (hη : 0 ≤ η) (hA : 0 ≤ A)
    (hx : HBound s 0 X (A * exp (η * ell t)))
    (hy : HBound r 0 (X-Y) (B * T t ^ (-M.ρ s r + 3*η))) :
    let E := (M.freeCost * A + B) * T t ^ (-M.ρ s r + 3*η)
    HBound r 0 (complexify (D.1 - M.C₀ t Y)) E ∧
    (r ≤ s - 1/2 → HBound r 0 (M.Z t D - Y) E) := by
  obtain ⟨hp,hv⟩ := h.linear_errors ht hs hr hη hA hx
  constructor
  · have h1 := hp.add (M.free_HBound t hy)
    rw [← map_add,show M.C₀ t (X-Y) = M.C₀ t X - M.C₀ t Y by
      rw [C₀,C₀,C₀,smul_sub,map_sub],sub_add_sub_cancel] at h1
    apply h1.mono
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right M.pos_le_cost hA) (rpow_nonneg (T_pos ht).le _)) le_rfl
  · intro hr'
    have h2 := M.Z_HBound (E := D-(M.C₀ t X,M.D₀ t X)) t hp (hv hr')
    rw [M.Z_sub,M.Z_free] at h2
    have h3 := h2.add hy
    rw [sub_add_sub_cancel] at h3
    exact h3.mono (by unfold freeCost; exact le_of_eq (by ring))

end FLRW.Model
