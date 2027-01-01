import FLRW.Average.Harmonic
import FLRW.Evolution.Estimate
import FLRW.Flow.PhysicalStep

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} (M : Model d) {s L y : ℝ} {x : CField d}

lemma disp_error (hy : 0 ≤ y) (hs : 0 < s) (hh : 1/2 < s) (hx : InH s 0 x) :
    ‖M.disp y x - M.C₀ (time y) x‖ ≤ √2 * M.posConstant * hNorm s 0 x * exp (-M.ρ s 0*y) := by
  have h := M.linearData_spec (time_nonneg hy) (hx.half hh)
  have hi := (h.linear_errors (time_nonneg hy) hs (show (0:ℝ) ∈ Icc 0 s from ⟨le_rfl,hs.le⟩)
    (η := 0) le_rfl (hNorm_nonneg _ _ _) (by simpa using hx.bound)).1.2
  simpa only [disp,hNorm_basic,norm_complexify,T_rpow_eq (time_nonneg hy),ell_time,
    mul_zero,add_zero] using hi

lemma force_error_low (hy : 0 ≤ y) (hs : 0 < s) {F : RField d}
    (hx : InH s 0 (complexify F)) :
    ‖M.source (time y) F - M.G₀ (time y) F‖ ≤
      √2 * M.forceConstant * exp (-M.ρ s 0*y) * hNorm s 0 (complexify F) := by
  have ht := time_nonneg hy
  have h1 := hx.weaken (by rw [zero_add]; exact min_le_left _ _ :
    0+min s 2 ≤ s) le_rfl
  have h2 := ((M.source_spec ht F).force_estimate ht
    (le_min hs.le (by norm_num)) (min_le_right s 2) h1.1).2
  have hn := M.forceConstant_nonneg
  rw [hNorm_basic,T_rpow_eq ht,ell_time] at h2
  simp only [ρ,zero_div,sub_zero,mul_one,neg_mul]
  simp only [neg_mul] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left h1.2 (by positivity))

theorem critical_defect (hs : M.Regular s) (hp : M.p = M.pc) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 ≤ y → ∀ x : CField d, InH s 0 x →
    ∀ L : ℝ, Bounded x → supNorm x ≤ L → Bounded (M.disp y x) → supNorm (M.disp y x) ≤ L →
    ‖M.rhs y x - M.fastField (M.m*time y) x‖ ≤
      C * L^M.k * exp (-M.ρ s 0*y) * hNorm s 0 x := by
  obtain ⟨P,hp',hP⟩ := M.power_log (hs.comp M) 0
  have hK := M.posConstant_nonneg
  have hG := M.forceConstant_nonneg
  have hm := M.mass
  have hpp := M.p_pos
  let C := |M.lam| * (√M.energyBound / M.m * M.p * (√2 * M.posConstant) +
    √2 * M.forceConstant * P)
  have hn : 0 ≤ C := by unfold C; positivity
  refine ⟨C+1,by positivity,?_⟩
  intro t ht u hu A hb ha hv hv'
  have hA := (supNorm_nonneg _).trans ha
  let τ := time t
  let F := M.powerField (M.C₀ τ u)
  have ht' := time_nonneg ht
  have hi := M.free_sup τ hb
  have hF := M.free_HBound τ hu.bound
  have hj := hP _ _ hi.1 (hi.2.trans ha) hF.1
  have he := M.force_error_low ht (hs.pos M) hj.1
  have h1 := hj.2.trans (mul_le_mul_of_nonneg_left hF.2 (by positivity))
  have h2 := he.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have h3 := M.powerField_lipschitz hv hv' hi.1 (hi.2.trans ha)
  have h4 := h3.trans (mul_le_mul_of_nonneg_left
    (M.disp_error ht (hs.pos M) (hs.half M) hu) (by positivity))
  have h5 := (M.source_spec ht' (M.forcing t u-F)).force_L2 ht'
  have h6 := h5.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
  rw [rhs,M.critical_rate hp,M.fastField_eq _ hb,← smul_sub,norm_smul,Real.norm_eq_abs]
  have h7 := norm_sub_le_norm_sub_add_norm_sub (M.source τ (M.forcing t u)) (M.source τ F) (M.G₀ τ F)
  rw [← source_sub] at h7
  refine (mul_le_mul_of_nonneg_left (h7.trans (add_le_add h6 h2)) (abs_nonneg _)).trans ?_
  have hN := hNorm_nonneg s 0 u
  calc
    _ = C * A^M.k * exp (-M.ρ s 0*t) * hNorm s 0 u := by unfold C; ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right zero_le_one

end FLRW.Model
