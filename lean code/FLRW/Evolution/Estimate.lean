import FLRW.Evolution.Field

/-! Uniform strong and weak estimates in eq:lip. -/
noncomputable section
open Real MeasureTheory Filter Set Topology
namespace FLRW.Model
variable {d : ℕ} (M : Model d) {s r L y : ℝ} {x z : CField d}

lemma Regular.half (hs : M.Regular s) : 1/2 < s := by linarith [hs.one_lt M]

theorem disp_sup (hs : M.Regular s) (r : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (y : ℝ), 0 ≤ y → ∀ x : CField d, InH s r x →
      Bounded (M.disp y x) ∧ supNorm (M.disp y x) ≤ K * hNorm s r x := by
  obtain ⟨b,hb,hb'⟩ := exists_between hs.1
  obtain ⟨C,hc,hC⟩ := weight_dominated (d := d) hb' 0 r
  let K := embeddingConst d b * C * √M.energyBound
  refine ⟨max 1 K,le_max_left _ _,?_⟩
  intro t ht w hw
  have h := M.disp_bound (hs.half M) ht hw
  have hi := h.1.compare hc.le hC
  obtain ⟨hm,hbnd⟩ := hi.1.bounded hb
  obtain ⟨hB,hS⟩ := hm.of_complexify
  refine ⟨hB,?_⟩
  have h1 := hi.2.trans (mul_le_mul_of_nonneg_left h.2 hc.le)
  refine (hS.trans (hbnd.trans (mul_le_mul_of_nonneg_left h1
    (embeddingConst_nonneg _ _)))).trans ?_
  simp only [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right 1 K) (hNorm_nonneg _ _ _)

theorem rhs_lipschitz (hy : 0 ≤ y) (hx : InH (1/2) 0 x) (hz : InH (1/2) 0 z)
    (hb : Bounded (M.disp y x)) (hl : supNorm (M.disp y x) ≤ L)
    (hb' : Bounded (M.disp y z)) (hl' : supNorm (M.disp y z) ≤ L) :
    ‖M.rhs y x-M.rhs y z‖ ≤ M.fade y * M.lipFactor * L^M.k * ‖x-z‖ := by
  have hL := (supNorm_nonneg _).trans hl
  have ht := time_nonneg hy
  have h₁ := (M.source_spec ht (M.forcing y x-M.forcing y z)).force_L2 ht
  have h₂ := M.powerField_lipschitz hb hl hb' hl'
  have hp := M.p_pos
  have hm := M.mass
  rw [rhs,rhs,← smul_sub,← source_sub,norm_smul,Real.norm_eq_abs,abs_logRate]
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (M.disp_sub hy hx hz) (by positivity))
  have h₄ := h₁.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))
  have hf := M.fade_pos y
  exact (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ |M.lam| * M.fade y)).trans_eq
    (by unfold lipFactor; ring)

theorem rhs_bound (hs : M.Regular s) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 ≤ y → ∀ x : CField d, InH s r x →
    ∀ L : ℝ, Bounded (M.disp y x) → supNorm (M.disp y x) ≤ L →
      HBound s r (M.rhs y x) (M.fade y * C * L^M.k * hNorm s r x) := by
  obtain ⟨C,hc,hC⟩ := M.power_log (hs.comp M) r
  have hp := M.energyBound_pos
  have hlam := abs_pos.mpr M.coupling
  have hm := M.mass
  refine ⟨|M.lam| * (√M.energyBound / M.m) * C * √M.energyBound,by positivity,?_⟩
  intro y hy x hx L hb hl
  have hL := (supNorm_nonneg _).trans hl
  have he := M.disp_bound (hs.half M) hy hx
  have h₁ := hC _ _ hb hl he.1
  have h₂ := (M.source_spec (time_nonneg hy) (M.forcing y x)).force (time_nonneg hy) h₁.1
  refine ⟨h₂.1.real_smul _,?_⟩
  rw [rhs,hNorm_real_smul h₂.1,abs_logRate]
  have h₃ := h₁.2.trans (mul_le_mul_of_nonneg_left he.2 (by positivity))
  have h₄ := h₂.2.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))
  have hf := M.fade_pos y
  exact (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ |M.lam| * M.fade y)).trans_eq
    (by ring)

end FLRW.Model
