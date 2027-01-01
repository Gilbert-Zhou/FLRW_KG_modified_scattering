import FLRW.LongRange.NonlinearPair

/-! A common limit argument for finite times and comparison at infinity. -/
noncomputable section
open Real MeasureTheory Filter Set Topology
namespace FLRW
variable {d : ℕ} {q C s : ℝ} {u v : ℝ → RField d} {l : Filter ℝ} {B : ℝ → ℝ}

def QSmall (q : ℝ) (u : ℝ → RField d) (l : Filter ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in l, QBound q (u t) ε

theorem QSmall.of_bound (hb : Tendsto B l (𝓝 0))
    (hu : ∀ᶠ t in l, QBound q (u t) (B t)) : QSmall q u l := by
  intro ε he
  filter_upwards [hu,hb.eventually (gt_mem_nhds he)] with t ht hy
  exact ht.mono (le_of_lt hy)

theorem QSmall.add (hu : QSmall q u l) (hv : QSmall q v l) (hq : 1 ≤ q) :
    QSmall q (fun t => u t + v t) l := by
  intro ε he
  filter_upwards [hu _ (half_pos he),hv _ (half_pos he)] with t h1 h2
  exact (h1.add h2 hq).mono (by linarith)

theorem QSmall.of_sobolev (hq : 2 ≤ q) (hs : dimensionLoss d q < s)
    (hb : Tendsto B l (𝓝 0))
    (hu : ∀ᶠ t in l, HBound s 0 (complexify (u t)) (B t)) :
    QSmall q u l := by
  have h := hb.const_mul (sobolevFactor d s q)
  rw [mul_zero] at h
  apply QSmall.of_bound h
  filter_upwards [hu] with t ht
  exact (ht.1.sobolev hq hs).real.mono (mul_le_mul_of_nonneg_left ht.2 (sobolevFactor_nonneg hs))

theorem QSmall.of_L2 (hu : Tendsto (fun t => ‖u t‖) l (𝓝 0)) : QSmall 2 u l := by
  apply QSmall.of_bound hu
  filter_upwards with t
  unfold QBound
  rw [← toReal_eLpNorm]
  norm_num [Lp.memLp, Lp.norm_def]

theorem Probe.tendsto_difference (ψ : Probe d) (M : Model d)
    (hv : ∀ᶠ t in l, QBound M.testExponent (v t) C)
    (hu : QSmall M.testExponent (fun t => u t - v t) l) :
    Tendsto (fun t => ψ.nonlinear M (u t) - ψ.nonlinear M (v t)) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have hl : Tendsto (fun x : ℝ => ψ.nonlinFactor M C * x) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero] using hi.const_mul (ψ.nonlinFactor M C)
  have hpos : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  have hsm : ∀ᶠ x in 𝓝[>] (0:ℝ), x < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨ε,⟨he,he'⟩,h⟩ := ((hpos.and hsm).and (hl.eventually (gt_mem_nhds hδ))).exists
  filter_upwards [hv,hu ε he] with t ht hd
  rw [dist_zero_right,Real.norm_eq_abs]
  exact (ψ.nonlinear_difference M ht hd he (le_of_lt he')).trans_lt h

end FLRW
