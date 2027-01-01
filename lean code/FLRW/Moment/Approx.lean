import FLRW.Moment.Small

noncomputable section
open Real MeasureTheory Filter Set Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ} {u v W : CField d} {G H : Fin d → CField d}
  {w : Space d → ℂ} {x z : Space d} {a b y t : ℝ}

namespace Model
variable {s r b η δ μ r' : ℝ} {M : Model d} {U : LowConstants} {g : Amplitude d}
variable {C D K L : ℝ} {V : Space d → Space d}
open scoped FourierTransform ContDiff
variable {φ : Space d → ℂ} {A B : Amplitude d}
variable {R ε : ℝ} {ξ : Space d}

def ViaTests (F H : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ᶠ y : ℝ in atTop, |F y-H R| ≤ ε

lemma ViaTests.upper {F H : ℝ → ℝ} (h : ViaTests F H) :
    ∃ C : ℝ, ∀ᶠ R : ℝ in atTop, H R ≤ C := by
  obtain ⟨t,ht⟩ := (h 1 one_pos).exists
  refine ⟨H t+2,?_⟩
  filter_upwards [h 1 one_pos] with R hR
  obtain ⟨y,hy,hy'⟩ := (hR.and ht).exists
  linarith [(abs_le.mp hy).1,(abs_le.mp hy').2]

lemma ViaTests.limit {F H : ℝ → ℝ} (h : ViaTests F H) (hl : Tendsto H atTop (𝓝 C)) :
    Tendsto F atTop (𝓝 C) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨R,hr,hr'⟩ := ((h _ (half_pos he)).and
    (Metric.tendsto_nhds.mp hl _ (half_pos he))).exists
  filter_upwards [hr] with y hy
  rw [Real.dist_eq] at hr'
  rw [Real.dist_eq]
  exact (abs_sub_le _ (H R) _).trans_lt (by linarith)

def cutMoment (M : Model d) (W : CField d) (G : Fin d → CField d) (μ R : ℝ) :=
  ∫ x, powerTest μ R (-(M.Gamma W G x))*‖W x‖^2

lemma LowBounds.viaTests (h : M.LowBounds b U δ g W) (hg : WeakGradient W G)
    (hw : Rep W w) (ht : TightDensity μ r g) :
    ViaTests (fun y => (hNorm μ r (g y)/growthFactor μ r y)^2) (M.cutMoment W G μ) := by
  intro ε he
  filter_upwards [h.smallGap ht _ (half_pos he),eventually_gt_atTop (0:ℝ)] with R hr hp
  have hh := h.real_test hg hw (powerTest_smooth hp μ) (powerTest_compact hp μ)
  filter_upwards [hr,Metric.tendsto_nhds.mp hh _ (half_pos he),
    eventually_ge_atTop (1:ℝ)] with y h₁ h₂ hy
  have hi := ht.1 y hy
  rw [Real.dist_eq] at h₂
  rw [← bDensity_mass hi,cutMoment]
  refine (abs_sub_le _ (∫ ξ, powerTest μ R (rescaled y ξ)*‖FT (g y) ξ‖^2) _).trans ?_
  have ha := abs_integral_le_integral_abs (μ:=volume)
    (f:=fun ξ => bDensity μ r y (g y) ξ - powerTest μ R (rescaled y ξ)*‖FT (g y) ξ‖^2)
  rw [integral_sub (bDensity_integrable hi y) (power_integrable hp μ (rescaled_meas y) _)] at ha
  simp_rw [gapDensity_eq] at h₁
  exact (add_le_add (ha.trans h₁) h₂.le).trans_eq (add_halves ε)

end Model
end FLRW
