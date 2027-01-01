import FLRW.Push.Pair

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

lemma conjugation_norm (u : CField d) : ‖conjugation u‖ = ‖u‖ := by
  have he : ∀ᵐ x ∂volume, ‖conjugation u x‖ = ‖u x‖ := by
    filter_upwards [conjugation_ae u] with x hx
    rw [hx,Complex.norm_conj]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.ge))

lemma cross_ft (u : CField d) (V : Space d → Space d) (φ : Space d → ℂ) :
    testPair φ V (FT (conjugation u)) (FT u) =
      ∫ ξ, φ (V ξ)*(FT u ξ * FT u (-ξ)) := by
  apply integral_congr_ae
  filter_upwards [FT_conjugation_ae u] with ξ hξ
  rw [hξ,conj_inner]

theorem LowBounds.cross_test (h : M.LowBounds b U δ g W) (hg : WeakGradient W G)
    (hw : Rep W w) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (h0 : φ 0 = 0) :
    Tendsto (fun y : ℝ => ∫ ξ, φ (rescaled y ξ) * (FT (g y) ξ * FT (g y) (-ξ)))
      atTop (𝓝 0) := by
  have hh : Tendsto (fun y => ‖conjugation (g y)-conjugation (M.R y W)‖) atTop (𝓝 0) := by
    simp only [← map_sub,conjugation_norm]
    exact h.free_limit
  have hb := h.test_comparison hg hw (A:=fun y => conjugation (g y))
    (B:=fun y => conjugation (M.R y W))
    (fun y hy => (conjugation_norm _).trans_le (h.mass_bound (zero_le_one.trans hy))) hh
    (fun y _ => ((conjugation_norm _).trans (M.R_norm y W)).le) hs hc
  simp only [cross_ft,cross_rotation] at hb
  simpa only [sub_add_cancel,add_zero] using
    hb.add (M.cross_push hg hw hs.continuous hc h0).vanishes

def crossForm (q : Space d → ℝ) (u : CField d) :=
  ∫ ξ, (q ξ:ℂ)*(FT u ξ * FT u (-ξ))

lemma LowBounds.ring_test (h : M.LowBounds b U δ g W) (hg : WeakGradient W G)
    (hw : Rep W w) (hR : 0 < R) (μ : ℝ) :
    Tendsto (fun y => crossForm (fun ξ => powerTest μ R (rescaled y ξ)) (g y)) atTop (𝓝 0) := by
  have hz : powerTest μ R (0 : Space d) = 0 := by
    rw [powerTest,ringMask_inner hR (by rw [norm_zero]; positivity),zero_mul]
  have hh := h.cross_test hg hw (φ:=fun x => (powerTest μ R x : ℂ)) (test_smooth (powerTest_smooth hR μ))
    (test_support (powerTest_compact hR μ)) (by simp [hz])
  unfold crossForm
  exact hh

end Model
end FLRW
