import FLRW.Composition.LogRotation
import FLRW.Composition.LogPower

noncomputable section
open Real Filter Set Topology MeasureTheory
namespace FLRW.Model
open Smoothing FLRW.Dyadic
variable {d : ℕ} {s r A t : ℝ} {u : CField d} (M : Model d)
  {X : Type*} {l : Filter X} {U : X → CField d} {T : X → ℝ}

theorem R_limit_L2 (ht : Tendsto T l (𝓝 t)) (h : Tendsto U l (𝓝 u))
    (hu : Bounded u) (ha : supNorm u ≤ A)
    (he : ∀ᶠ x in l, Bounded (U x) ∧ supNorm (U x) ≤ A) :
    Tendsto (fun x => M.R (T x) (U x)) l (𝓝 (M.R t u)) := by
  have hn := tendsto_iff_norm_sub_tendsto_zero.mp h
  have hl := (((ht.abs.const_mul (|M.κ| * M.k)).mul_const (A^M.k)).const_add 1).mul hn
  rw [mul_zero] at hl
  have hd : Tendsto (fun x => M.R (T x) (U x) - M.R (T x) u) l (𝓝 0) := by
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (.of_forall fun _ => norm_nonneg _) (he.mono fun x hx =>
        M.R_lipschitz (T x) hx.1 hx.2 hu ha) hl)
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using hd.add (((M.R_continuous hu).tendsto _).comp ht)

theorem R_limit_ball (hs : M.CompOrder s) (ht : Tendsto T l (𝓝 t))
    (h : HTendsto s r U l u) (hu : Bounded u) (ha : supNorm u ≤ A)
    (he : ∀ᶠ x in l, Bounded (U x) ∧ supNorm (U x) ≤ A) :
    HTendsto s r (fun x => M.R (T x) (U x)) l (M.R t u) := by
  obtain ⟨a,ha',ho,ha4⟩ := hs.higher
  obtain ⟨C,hc,hC⟩ := M.rotation_damped ho ha4
  have hA := (supNorm_nonneg _).trans ha
  have hp := zero_lt_one.trans hs.1
  have hm (y : ℝ) (hy : |y| ≤ 1+|t|) (w : CField d) (hw : Bounded w) (h' : supNorm w ≤ A) :
      Damped a (C*M.rotFactor (1+|t|) A) w (M.R y w) :=
    (hC y A hA _ (hw.in_ball h')).mono (mul_le_mul_of_nonneg_left (M.rotFactor_le hA hy) hc.le)
  refine Damped.limit hp ha' (mul_nonneg hc.le (M.rotFactor_pos _ hA).le) h
    (M.R_limit_L2 ht (h.L2 hp) hu ha he) (hm t (by linarith) _ hu ha) ?_
  filter_upwards [he,ht.abs.eventually (gt_mem_nhds (show |t| < 1+|t| by linarith))]
    with x hx hy
  exact hm _ hy.le _ hx.1 hx.2

theorem R_limit (hs : M.Regular s) (ht : Tendsto T l (𝓝 t))
    (h : HTendsto s r U l u) : HTendsto s r (fun x => M.R (T x) (U x)) l (M.R t u) := by
  obtain ⟨A,_,hu,ha,he⟩ := h.bounded hs.1
  exact M.R_limit_ball (hs.comp M) ht h hu ha he

end FLRW.Model
