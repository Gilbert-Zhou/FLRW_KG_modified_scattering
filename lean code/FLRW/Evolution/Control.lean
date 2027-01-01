import FLRW.Evolution.Estimate

noncomputable section
open Real Filter Set Topology
namespace FLRW.Model
variable {d : ℕ} (M : Model d) {s r : ℝ}

/-- Uniform estimates on every Sobolev ball, including the logarithmic weights. -/
structure RhsControl (s r C : ℝ) : Prop where
  regular : M.Regular s
  pos : 0 < C
  bound : ∀ {R y : ℝ}, 0 ≤ y → ∀ {x : CField d}, HBound s r x R →
    HBound s r (M.rhs y x) (M.fade y * (C * R^M.k) * R)
  lip : ∀ {R y : ℝ}, 0 ≤ y → ∀ {x z : CField d}, HBound s r x R → HBound s r z R →
    ‖M.rhs y x-M.rhs y z‖ ≤ M.fade y * (C * R^M.k) * ‖x-z‖

theorem rhs_control (hs : M.Regular s) (r : ℝ) : ∃ C, M.RhsControl s r C := by
  obtain ⟨K,hk,hK⟩ := M.disp_sup hs r
  obtain ⟨B,hb,hB⟩ := M.rhs_bound hs r
  have hp := zero_lt_one.trans_le hk
  let D := max B M.lipFactor
  have hD : 0 < D := hb.trans_le (le_max_left _ _)
  refine ⟨D*K^M.k,hs,by positivity,?_,?_⟩
  · intro R y hy x hx
    have hu := hK y hy x hx.1
    have hL := hu.2.trans (mul_le_mul_of_nonneg_left hx.2 hp.le)
    refine (hB y hy x hx.1 _ hu.1 hL).mono ?_
    have hR := hx.nonneg
    have hf := M.fade_pos y
    rw [Real.mul_rpow hp.le hR]
    calc
      _ ≤ M.fade y * D * (K^M.k * R^M.k) * R := by
        have hBD : B ≤ D := le_max_left _ _
        have hn := hNorm_nonneg s r x
        have hm := hx.2
        gcongr
      _ = _ := by ring
  · intro R y hy x z hx hz
    have hu := hK y hy x hx.1
    have hv := hK y hy z hz.1
    have hL := hu.2.trans (mul_le_mul_of_nonneg_left hx.2 hp.le)
    have hL' := hv.2.trans (mul_le_mul_of_nonneg_left hz.2 hp.le)
    have h := M.rhs_lipschitz hy (hx.1.half (hs.half M)) (hz.1.half (hs.half M))
      hu.1 hL hv.1 hL'
    have hR := hx.nonneg
    have hf := M.fade_pos y
    rw [Real.mul_rpow hp.le hR] at h
    refine h.trans ?_
    calc
      _ ≤ M.fade y * D * (K^M.k * R^M.k) * ‖x-z‖ := by
        have hLD : M.lipFactor ≤ D := le_max_right _ _
        gcongr
      _ = _ := by ring

end FLRW.Model
