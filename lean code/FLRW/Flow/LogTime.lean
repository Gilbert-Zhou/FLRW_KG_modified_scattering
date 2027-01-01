import FLRW.Flow.Paths
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Logarithmic reparametrization of a signed Bochner primitive. -/
noncomputable section
open Set MeasureTheory Filter Real
namespace FLRW
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u g : ℝ → E} {x y : ℝ}

omit [NormedSpace ℝ E] in
theorem forward_integrable (hg : ContinuousOn g forwardTime) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IntervalIntegrable g volume x y :=
  (hg.mono (ordConnected_Ici.uIcc_subset hx hy)).intervalIntegrable

theorem primitive_iff_origin (hu : ContinuousOn u forwardTime) (hg : ContinuousOn g forwardTime) :
    PrimitiveOn forwardTime u g ↔ ∀ y ≥ (0:ℝ), (∫ t in (0:ℝ)..y, g t) = u y - u 0 := by
  refine ⟨fun h _ hy => h.eqn (show (0:ℝ) ≤ 0 from le_rfl) hy, fun h =>
    ⟨hu,fun _ _ hx hy => forward_integrable hg hx hy,?_⟩⟩
  intro x y hx hy
  have hxy := intervalIntegral.integral_add_adjacent_intervals
    (forward_integrable hg le_rfl hx) (forward_integrable hg hx hy)
  rw [h x hx,h y hy] at hxy
  rw [eq_sub_of_add_eq' hxy]
  abel

theorem primitive_log_iff (hu : ContinuousOn u forwardTime) (hg : ContinuousOn g forwardTime) :
    PrimitiveOn forwardTime u g ↔
      ∀ y ≥ (0:ℝ), (∫ z in (0:ℝ)..y, exp z • g (time z)) = u (time y) - u 0 := by
  have eq (y : ℝ) (hy : 0 ≤ y) :
      (∫ z in (0:ℝ)..y, exp z • g (time z)) = ∫ t in (0:ℝ)..time y, g t := by
    have hmap : time '' uIcc 0 y ⊆ forwardTime := by
      rw [uIcc_of_le hy]
      rintro _ ⟨z,hz,rfl⟩
      exact time_nonneg hz.1
    simpa only [Function.comp_apply,time_zero] using
      intervalIntegral.integral_deriv_smul_comp' (fun z _ => hasDerivAt_time z)
        continuous_exp.continuousOn (hg.mono hmap)
  rw [primitive_iff_origin hu hg]
  refine ⟨fun h y hy => (eq y hy).trans (h _ (time_nonneg hy)),?_⟩
  intro h t ht
  simpa only [eq _ (ell_nonneg ht),time_ell ht] using h (ell t) (ell_nonneg ht)

namespace Model
variable {d : ℕ} (M : Model d)

def logRate (y : ℝ) : ℝ := M.lam * exp ((1-M.β)*y)
def physicalRate (t : ℝ) : ℝ := M.lam * T t ^ (-M.β)

theorem logRate_cont : Continuous M.logRate := by unfold logRate; fun_prop

theorem physicalRate_cont : ContinuousOn M.physicalRate forwardTime :=
  fun _ ht => ((hasDerivAt_weight (-M.β) ht).const_mul M.lam).continuousAt.continuousWithinAt

theorem logRate_eq (z : ℝ) : exp z * M.physicalRate (time z) = M.logRate z := by
  rw [physicalRate,logRate,T_time,← Real.exp_mul, mul_left_comm,← Real.exp_add]
  congr 2
  ring

theorem critical_rate (hp : M.p = M.pc) (z : ℝ) : M.logRate z = M.lam := by
  simp [logRate,M.β_eq_one_iff.mpr hp]

def logForce (f : ℝ → RField d) (y : ℝ) := M.source (time y) (f y)
def slope (f : ℝ → RField d) (y : ℝ) := M.logRate y • M.logForce f y
def weightedForce (f : ℝ → RField d) (t : ℝ) := M.physicalRate t • f (ell t)

theorem slope_eq (f : ℝ → RField d) (y : ℝ) :
    exp y • M.source (time y) (M.weightedForce f (time y)) = M.slope f y := by
  rw [weightedForce,source_smul,smul_smul,logRate_eq,ell_time]
  rfl

theorem logForce_onPath {s : ℝ} (hs : 1/2 ≤ s) {f : ℝ → RField d}
    (hf : (H d (s-1/2) 0).OnPath (fun y => complexify (f y))) :
    (H d s 0).OnPath (M.logForce f) := by
  have h := M.source_onPath hs (F := fun t => f (ell t))
    (hf.reparam ell_cont (fun _ ht => ell_nonneg ht))
  refine (h.reparam time_cont.continuousOn (fun _ hy => time_nonneg hy)).congr ?_
  intro y _
  simp only [logForce,ell_time]

theorem slope_onPath {s : ℝ} (hs : 1/2 ≤ s) {f : ℝ → RField d}
    (hf : (H d (s-1/2) 0).OnPath (fun y => complexify (f y))) :
    (H d s 0).OnPath (M.slope f) :=
  onPath_smul (M.logForce_onPath hs hf) M.logRate_cont.continuousOn

end Model
end FLRW
