import FLRW.Evolution.Trajectory
import FLRW.Analysis.InterpolateLimit

/-! The exact finite-time source map gains half a derivative. We spend one quarter
to absorb arbitrary log weights, and still have room to interpolate from L². -/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} (M : Model d) {s r R y : ℝ}

theorem rhs_gain (hs : M.Regular s) (r R B : ℝ) :
    ∃ D : ℝ, ∀ t ∈ Icc (0:ℝ) B, ∀ x : CField d, HBound s r x R →
      HBound (s+1/4) 0 (M.rhs t x) D := by
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (M.logRate_cont.continuousOn (s := Icc 0 B))
  obtain ⟨K,hk,hK⟩ := M.disp_sup hs r
  obtain ⟨P,hp,hP⟩ := M.power_log (hs.comp M) r
  obtain ⟨C,hc,hC⟩ := weight_dominated (d := d) (show s+1/4-1/2 < s by linarith) 0 r
  refine ⟨|A| * (M.backwardBound (time B)*(C*(P*(K*R)^M.k*(√M.energyBound*R)))),?_⟩
  intro t ht x hx
  have hL := hK t ht.1 x hx.1
  have hl := hL.2.trans (mul_le_mul_of_nonneg_left hx.2 (zero_le_one.trans hk))
  have hd := M.disp_bound (hs.half M) ht.1 hx.1
  have hF := hP _ _ hL.1 hl hd.1
  have hi := hF.1.compare hc.le hC
  have hT : time t ≤ time B := sub_le_sub (exp_le_exp.mpr ht.2) le_rfl
  have hg := M.source_gain (s := s+1/4) (time_nonneg ht.1) hT hi.1
  have hj : |M.logRate t| ≤ |A| := by simpa only [Real.norm_eq_abs] using (hA _ ht).trans (le_abs_self _)
  have hr := hx.nonneg
  have hkr := zero_lt_one.trans_le hk
  have h1 := hd.2.trans (mul_le_mul_of_nonneg_left hx.2 (sqrt_nonneg _))
  have h2 := hF.2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have h3 := hi.2.trans (mul_le_mul_of_nonneg_left h2 hc.le)
  have h4 := hg.2.trans (mul_le_mul_of_nonneg_left h3 (M.backwardBound_pos _).le)
  refine ⟨hg.1.real_smul _,?_⟩
  rw [rhs,forcing,hNorm_real_smul hg.1]
  exact mul_le_mul hj h4 (hNorm_nonneg _ _ _) (abs_nonneg _)

theorem rhs_strong (hs : M.Regular s) {X : Type*} {l : Filter X}
    {U : X → CField d} {Y : X → ℝ} {x : CField d}
    (hy : 0 ≤ y) (ht : Tendsto Y l (𝓝[forwardTime] y))
    (hx : HBound s r x R) (hi : ∀ᶠ z in l, HBound s r (U z) R) (hu : Tendsto U l (𝓝 x)) :
    HTendsto s r (fun z => M.rhs (Y z) (U z)) l (M.rhs y x) := by
  obtain ⟨D,hD⟩ := M.rhs_gain hs r R (y+1)
  have h1 : y < y+1 := lt_add_one _
  refine HTendsto.of_L2 (hs.pos M).le (show s < s+1/4 by linarith) _
    (hD _ ⟨hy,h1.le⟩ x hx) ?_ (M.rhs_limit hs hy ht hx hi hu)
  filter_upwards [hi,ht.eventually self_mem_nhdsWithin,
    (ht.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds h1)] with z hz ht' hy'
  exact hD _ ⟨ht',le_of_lt hy'⟩ _ hz

end FLRW.Model
