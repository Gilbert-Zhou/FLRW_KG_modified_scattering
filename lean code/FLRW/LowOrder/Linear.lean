import FLRW.LowOrder.Polynomial

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}


lemma disp_free (hs : M.Regular b) (hb : Suborder d b r) (he : M.Rate b r η)
    (hy : 0 ≤ y) (ha : 0 ≤ A) (hu : HBound b 0 u (A*exp (η*y))) :
    Bounded (M.disp y u-M.C₀ (time y) u) ∧ supNorm (M.disp y u-M.C₀ (time y) u) ≤
      M.obsCost r*A * exp (-M.margin b r*y) := by
  have ht := time_nonneg hy
  have h := M.linearData_spec ht (hu.1.half (hs.half M))
  have h1 := (h.linear_errors ht (hs.pos M) ⟨(hs.lower hb).pos M |>.le,hb.2.le⟩ he.1.le ha
    (by rw [ell_time]; exact hu)).1
  rw [T_rpow_eq ht,ell_time] at h1
  have h2 : exp ((-M.ρ b r+3*η)*y) ≤ exp (-M.margin b r*y) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [he.margin_le (hs.pos M) le_rfl]) hy)
  have h3 := M.posConstant_nonneg
  obtain ⟨hc,hc'⟩ := (h1.mono (mul_le_mul_of_nonneg_left h2 (by positivity))).real_sup hb.1
  exact ⟨hc,hc'.trans_eq (by unfold obsCost; ring)⟩

lemma disp_poly_free (hs : M.Regular b) (ha : 0 < A) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ {u : CField d} {y δ : ℝ}, 0 ≤ y → 0 ≤ δ →
      HBound b 0 u (A*δ*(1+y)^3) → Bounded (M.disp y u-M.C₀ (time y) u) ∧
        supNorm (M.disp y u-M.C₀ (time y) u) ≤ C*δ*exp (-c*y) := by
  obtain ⟨r,hr,hb⟩ := exists_between hs.1
  obtain ⟨η,he⟩ := M.exists_rate hs (show Suborder d b r from ⟨hr,hb⟩)
  obtain ⟨B,hB,h⟩ := cubic_exp_bound he.1
  refine ⟨M.obsCost r*(A*B),M.margin b r,mul_nonneg (M.obsCost_nonneg _) (by positivity),
    he.margin_pos,?_⟩
  intro u y δ hy hd hu
  have hx := hu.mono ((mul_le_mul_of_nonneg_left (h y hy) (mul_nonneg ha.le hd)).trans_eq
    (show A*δ*(B*exp (η*y)) = (A*B*δ)*exp (η*y) by ring))
  simpa only [mul_assoc] using disp_free hs ⟨hr,hb⟩ he hy (by positivity : 0 ≤ A*B*δ) hx

end FLRW.Model
