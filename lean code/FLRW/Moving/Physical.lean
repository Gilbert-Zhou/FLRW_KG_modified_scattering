import FLRW.Moving.Three

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t τ : ℝ}
  {U : LowConstants} {W u v : CField d} {P : SquarePartition d} {j : ℕ}
  {a : Amplitude d}

variable {x R : ℝ}
variable {p : Path d}

lemma v_linear (he : M.AmplitudeOf p a) (hy : 0 ≤ y) :
    M.linearData (time y) (a y) = M.v p (time y) := by
  obtain ⟨hw,hs⟩ := (linearAt_iff (time_nonneg hy)).mp (he y hy)
  exact (M.linearData_spec (time_nonneg hy) hw).unique_data hs

lemma LowBounds.physical_errors (h : M.LowBounds b U δ a W) (he : M.AmplitudeOf p a) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ y ≥ (0:ℝ),
      ‖(M.v p (time y)).1-M.C₀ (time y) (a y)‖ ≤ K*exp (-c*y) ∧
      ‖(M.v p (time y)).2-M.D₀ (time y) (a y)‖ ≤ K*exp (-c*y) := by
  have hs := h.traj.regular.pos M
  have hr := M.ρ_pos hs hs
  let ε := M.ρ b 0 / 6
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨B,hb,hB⟩ := cubic_exp_bound hε
  have hu := U.poly_pos
  let A := U.poly*B
  have ha : 0 < A := mul_pos hu hb
  let D := √2 * M.posConstant * A
  let F := √2 * M.velConstant * A
  have hd : 0 ≤ D := mul_nonneg (mul_nonneg (sqrt_nonneg _) M.posConstant_nonneg) ha.le
  have hf : 0 ≤ F := mul_nonneg (mul_nonneg (sqrt_nonneg _) M.velConstant_nonneg) ha.le
  refine ⟨M.ρ b 0 - 3*ε,1+D+F,by unfold ε; linarith,by positivity,?_⟩
  intro y hy
  have ht := time_nonneg hy
  have hp := (h.poly.amplitude y hy).mono (show U.poly*δ*(1+y)^3 ≤
      A*exp (ε*ell (time y)) by
    rw [ell_time]
    refine (mul_le_mul (mul_le_of_le_one_right hu.le h.unit) (hB y hy)
      (by positivity) hu.le).trans_eq ?_
    rw [← mul_assoc])
  have hlin := M.linearData_spec ht (hp.1.half (h.traj.regular.half M))
  rw [v_linear he hy] at hlin
  have H := hlin.linear_errors ht hs ⟨le_rfl,hs.le⟩ hε.le ha.le hp
  have h1 := H.1.2
  have h2 := (H.2 (by linarith [h.traj.regular.half M])).2
  rw [T_rpow_eq ht,ell_time,hNorm_basic,norm_complexify,show -M.ρ b 0+3*ε =
    -(M.ρ b 0-3*ε) by ring] at h1 h2
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right (show D ≤ 1+D+F by linarith) (exp_pos _).le),
    h2.trans (mul_le_mul_of_nonneg_right (show F ≤ 1+D+F by linarith) (exp_pos _).le)⟩

def positionError (M : Model d) (p : Path d) (W : CField d) (y : ℝ) : CField d :=
  complexify ((M.v p (time y)).1-M.C₀ (time y) (M.R y W))

lemma LowBounds.position_decay (h : M.LowBounds b U δ a W) (he : M.AmplitudeOf p a) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ {y : ℝ}, 0 ≤ y →
      ‖M.positionError p W y‖ ≤ K*exp (-c*y) := by
  obtain ⟨c,K,hc,hk,hp⟩ := h.physical_errors he
  refine ⟨min c U.decay,K+U.err,lt_min hc U.decay_pos,add_pos hk U.err_pos,?_⟩
  intro y hy
  have hh := M.free_L2 (time y) (a y-M.R y W)
  rw [C₀,smul_sub,map_sub] at hh
  have h1 := (hh.trans (h.error y hy)).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right U.err_pos.le (rpow_le_one h.nonneg h.unit M.p_pos.le))
    (exp_pos _).le)
  rw [positionError,norm_complexify,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (M.C₀ (time y) (a y)) _).trans (add_le_add
    ((hp y hy).1.trans (mul_le_mul_of_nonneg_left ?_ hk.le))
    (h1.trans (mul_le_mul_of_nonneg_left ?_ U.err_pos.le)))
  · exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hy)
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hy)

end FLRW.Model
