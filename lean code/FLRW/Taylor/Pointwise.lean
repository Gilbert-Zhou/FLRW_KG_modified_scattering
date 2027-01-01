import FLRW.Taylor.Scale

/-! Pointwise composition bounds before integration. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Taylor
variable {d : ℕ} {i : Fin d} {f g b : Space d → ℂ} {u : CField d}
  {F : ℂ → ℂ} {D : ℂ → Der} {K Y γ : ℝ} {x : Space d}

def pure (γ Y : ℝ) (f g : Space d → ℂ) (x : Space d) (z : ℝ) :=
  splitPow 3 (1+γ) ‖f x‖ (|z| * (6*Y*‖g x‖))

def mixed (γ Y : ℝ) (i : Fin d) (g b : Space d → ℂ) (x : Space d) (z : ℝ) :=
  splitPow (2+γ) 0 1 (|z| * rate Y i g b x)

lemma pure_eq (γ Y : ℝ) (f g : Space d → ℂ) (x : Space d) (z : ℝ) :
    pureCost γ Y (f x) (z • g x) = pure γ Y f g x z := by
  rw [pureCost,pure,norm_smul,Real.norm_eq_abs]
  congr 1
  ring

lemma sample_points (hf : ∀ y, ‖f y‖ ≤ 1) (i : Fin d) (x : Space d) (z : ℝ) :
    Samples (f x) (increment i z f x) (increment i (2*z) f x) (increment i (3*z) f x) := by
  constructor
  · apply hf
  all_goals rw [increment,add_sub_cancel]; apply hf

lemma triple_along (F : ℂ → ℂ) (i : Fin d) (f : Space d → ℂ) (x : Space d) (z : ℝ) :
    along F (f x) (increment i z f x) (increment i (2*z) f x) (increment i (3*z) f x) =
      triple i (F ∘ f) x z := by
  simp only [along,increment,add_sub_cancel,stencil,triple_eq,Function.comp_apply]

lemma Jet.low_point (h : Jet γ K Y F D) (hf : ∀ y, ‖f y‖ ≤ 1)
    (i : Fin d) (g : Space d → ℂ) (x : Space d) (z : ℝ) :
    ‖triple i (F ∘ f) x z‖ ≤ 14*K*(Y*‖triple i f x z‖ + pure γ Y f g x z +
      Y*(‖remainder i f g 1 x z‖ + ‖remainder i f g 2 x z‖ + ‖remainder i f g 3 x z‖)) := by
  have he := h.low_bound (sample_points hf i x z) (z • g x)
  rw [triple_along,pure_eq,lowError,smul_smul,smul_smul,combine,← triple_eq] at he
  simpa only [remainder,one_mul] using he

lemma Jet.high_point (h : Jet γ K Y F D) (hd : LineData i u f g b)
    (hf : ∀ y, ‖f y‖ ≤ 1) (hx : dirMax i (fun w => ENNReal.ofReal ‖b w‖) x < ⊤) (z : ℝ) :
    ‖triple i (F ∘ f) x z‖ ≤ 14*K*(Y*‖triple i f x z‖ + pure γ Y f g x z +
      mixed γ Y i g b x z) := by
  have hp := h.scale_pos
  have hn := rate_nn hp.le i g b x
  have he : Y * (6 * ‖z • g x‖) ≤ |z| * rate Y i g b x := by
    rw [norm_smul,Real.norm_eq_abs,rate,mul_add]
    apply le_add_of_le_of_nonneg (le_of_eq (by ring)) (by positivity)
  have h1 := rate_estimate hd hx hp (show |(1:ℝ)| ≤ 3 by norm_num) z
  rw [one_mul,one_smul] at h1
  have ha := h.high_bound (sample_points hf i x z) (by positivity : 0 ≤ |z| * rate Y i g b x)
    he h1 (rate_estimate hd hx hp (by norm_num) z) (rate_estimate hd hx hp (by norm_num) z)
  rw [triple_along,pure_eq,combine,← triple_eq] at ha
  exact ha

end FLRW.Taylor
