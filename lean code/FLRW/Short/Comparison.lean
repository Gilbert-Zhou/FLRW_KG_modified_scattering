import FLRW.Short.Tail
import FLRW.Short.Velocity
import FLRW.Evolution.WellPosed

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s C R : ℝ} {a : Amplitude d} {u v : CField d}
  {E : Set ℝ} {D : Data d}

def shortLinear (M : Model d) (v : CField d) := M.recoverPath (fun _ => v)

lemma shortLinear_amp (M : Model d) (hs : 1/2 ≤ s) (hv : InH s 0 v) :
    M.AmplitudeOf (M.shortLinear v) (fun _ => v) := by
  apply M.recoverPath_amplitude hs
  refine ⟨fun _ _ => hv,?_⟩
  intro t _
  change Tendsto (fun _ => hNorm s 0 (v-v)) _ _
  simp only [sub_self,hNorm_zero]
  exact tendsto_const_nhds

theorem Window.comparison (h : M.Window s 0 C R forwardTime) (hβ : 1 < M.β)
    (ha : M.Fixed s 0 R forwardTime E u a) (hu : HBound s 0 u (R/2))
    (hv : v = M.endAt forwardTime E univ u a) :
    M.PhysicalLinear s (M.shortLinear v) ∧ M.PhysicalLinear (1/2) (M.shortLinear v) ∧
    M.shortLinear v 0 = M.initialData v ∧
    Compares (M.v (M.recoverPath a)) (M.v (M.shortLinear v)) ∧
    (∀ l : Path d, M.PhysicalLinear (1/2) l →
      Compares (M.v (M.recoverPath a)) (M.v l) → EqOn l (M.shortLinear v) forwardTime) ∧
    ∀ t ≥ (0:ℝ), let e := M.v (M.recoverPath a) t - M.v (M.shortLinear v) t
                 M.InAction s 0 t e ∧ M.action s 0 t e ≤
                   √M.energyBound * (M.shortConst C * hNorm s 0 u ^ M.p * M.fade (ell t)) := by
  subst v
  let W := M.endAt forwardTime E univ u a
  have hw := (h.endpoint ha hu univ).1
  have hs := (h.ctl.regular.half M).le
  have hl := M.recoverPath_linear le_rfl (hw.mono hs le_rfl)
  have he := M.shortLinear_amp hs hw
  have hh := M.recoverPath_amplitude hs (ha.traj h hu.1 ordConnected_Ici).path
  have hc : Compares (M.v (M.recoverPath a)) (M.v (M.shortLinear W)) := by
    have ht := ((fade_tends hβ).comp tendsto_ell).const_mul (M.shortConst C * hNorm s 0 u ^ M.p)
    have ht' := ht.const_mul (√M.energyBound+M.velocityConst)
    rw [mul_zero,mul_zero] at ht'
    apply squeeze_zero' (.of_forall fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) _ ht'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht0
    have hb := h.tail hβ ha hu (ell_nonneg ht0)
    exact (((hh.spectral _ ht0).sub (he.spectral _ ht0)).L2_both ht0 hs hb.1).trans
      (mul_le_mul_of_nonneg_left hb.2 (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)))
  refine ⟨M.recoverPath_linear hs hw,hl,he.trace.2,hc,
    fun _ hl' hc' => comparison_unique hl' hl hc' hc,?_⟩
  intro t ht
  have hb := h.tail hβ ha hu (ell_nonneg ht)
  have hS := (hh.spectral _ ht).sub (he.spectral _ ht)
  exact ⟨hS.inAction ht hb.1,(hS.action_le ht hb.1).trans
    (mul_le_mul_of_nonneg_left hb.2 (sqrt_nonneg _))⟩

end FLRW.Model
