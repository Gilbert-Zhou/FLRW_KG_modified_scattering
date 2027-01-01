import FLRW.Evolution.Trajectory

/-! Uniform restart on any sufficiently short time window with prescribed trace
at its left endpoint, its right endpoint, or any interior point. -/
noncomputable section
open Real Filter Set Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s r C R l b x : ℝ} {u : CField d}

lemma fade_short (hb : 1 ≤ M.β) (hl : 0 ≤ l) (hlb : l ≤ b) :
    (∫ t in Icc l b, M.fade t) ≤ b-l := by
  have h := setIntegral_mono_on (μ := volume) (M.fade_cont.integrableOn_Icc (a := l) (b := b))
    (continuous_const (y := (1:ℝ))).integrableOn_Icc measurableSet_Icc
    (fun t ht => fade_le hb (hl.trans ht.1))
  simpa only [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hlb,
    intervalIntegral.integral_const,smul_eq_mul,mul_one] using h

theorem RhsControl.local_window (hc : M.RhsControl s r C) (hb : 1 ≤ M.β) (hr : 0 ≤ R) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ l b, 0 ≤ l → l ≤ b → b-l ≤ τ → M.Window s r C R (Icc l b) := by
  have hp := hc.pos
  have hq : 0 ≤ C*R^M.k := by positivity
  refine ⟨(1/4)/(1+C*R^M.k),by positivity,?_⟩
  intro l b hl hlb hlen
  refine ⟨hc,hr,fun _ hy => hl.trans hy.1,measurableSet_Icc,M.fade_cont.integrableOn_Icc,?_⟩
  refine (mul_le_mul_of_nonneg_right (fade_short hb hl hlb) hq).trans ?_
  have hh := (le_div_iff₀ (by positivity : 0 < 1+C*R^M.k)).mp hlen
  linarith

theorem Window.restart (h : M.Window s r C R (Icc l b)) (_hx : x ∈ Icc l b)
    (hu : HBound s r u (R/2)) : ∃ a, M.Trajectory s r (Icc l b) a ∧ a x = u ∧
      ∀ y ∈ Icc l b, HBound s r (a y) R := by
  obtain ⟨a,ha⟩ := h.fixed (Iic x) hu
  exact ⟨a,ha.traj h hu.1 ordConnected_Icc,ha.initial,fun y _ => ha.bound y⟩

theorem local_solution (M : Model d) (hs : M.Regular s) (hb : 1 ≤ M.β) (r : ℝ)
    (hr : 0 ≤ R) : ∃ τ : ℝ, 0 < τ ∧ ∀ l b x, 0 ≤ l → x ∈ Icc l b → b-l ≤ τ →
    ∀ u : CField d, HBound s r u R → ∃ a, M.Trajectory s r (Icc l b) a ∧ a x = u ∧
      ∀ y ∈ Icc l b, HBound s r (a y) (2*R) := by
  obtain ⟨C,hc⟩ := M.rhs_control hs r
  obtain ⟨τ,ht,h⟩ := hc.local_window hb (show 0 ≤ 2*R by positivity)
  refine ⟨τ,ht,fun l b x hl hx hlen u hu => ?_⟩
  exact (h l b hl (hx.1.trans hx.2) hlen).restart hx (hu.mono (by linarith))

end FLRW.Model
