import FLRW.Moment.Ratio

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

lemma radialRoot_zero (ht : 0 < t) : radialRoot (0,0) t = t := by
  simp [radialRoot,Real.sqrt_sq ht.le]

lemma radialRatio_zero (ht : 0 < t) (μ r : ℝ) : radialRatio μ r (0,0) t = t ^ μ := by
  simp [radialRatio,radialRoot_zero ht]

lemma radialRatio_cont (ht : 0 < t) (μ r : ℝ) :
    ContinuousAt (fun p : (ℝ × ℝ) × ℝ => radialRatio μ r p.1 p.2) ((0,0),t) := by
  have hh : ContinuousAt (fun p : (ℝ × ℝ) × ℝ => radialRoot p.1 p.2) ((0,0),t) := by
    unfold radialRoot
    fun_prop
  have hn : radialRoot (0,0) t ≠ 0 := (radialRoot_zero ht).trans_ne ht.ne'
  exact (hh.rpow_const (Or.inl hn)).mul ((continuousAt_const.add
    (continuousAt_fst.snd.mul (hh.log hn))).rpow_const (Or.inl (by simp)))

theorem weight_uniform (ha : 0 < a) (b μ r : ℝ) (hε : 0 < ε) :
    ∀ᶠ y in atTop, ∀ ξ : Space d, ‖rescaled y ξ‖ ∈ Icc a b →
      |bWeight μ r y ξ^2 - (‖rescaled y ξ‖^μ)^2| ≤ ε := by
  have he : ∀ᶠ p in 𝓝 ((0:ℝ),(0:ℝ)), ∀ t ∈ Icc a b,
      |radialRatio μ r p t ^ 2 - (t^μ)^2| ≤ ε := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hp := ha.trans_le ht.1
    have h := (((radialRatio_cont hp μ r).pow 2).sub
      ((continuousAt_snd.rpow_const (p:=μ) (Or.inl hp.ne')).pow 2)).abs
    exact ((h.tendsto.eventually (gt_mem_nhds (by simpa [radialRatio_zero hp] using hε)))).mono
      (fun _ hu => le_of_lt hu)
  filter_upwards [perturb_limit.eventually he,eventually_ge_atTop (1:ℝ)] with y hy hy1 ξ hξ
  rw [weight_ratio hy1]
  exact hy _ hξ

end Model
end FLRW
