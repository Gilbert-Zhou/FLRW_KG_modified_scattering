import FLRW.Linear.VolterraLimit
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Mul

/-! Terminal fundamental matrix and its adjoint equation for the inverse. -/
noncomputable section
open Set Filter Topology Real
namespace FLRW.Volterra

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : ℝ × X → E →L[ℝ] E} {C : ℝ} {t : ℝ}

def left (A : ℝ × X → E →L[ℝ] E) (z : ℝ × X) :=
  ContinuousLinearMap.compL ℝ E E E (A z)

def right (A : ℝ × X → E →L[ℝ] E) (z : ℝ × X) :=
  -((ContinuousLinearMap.compL ℝ E E E).flip (A z))

def J (A : ℝ × X → E →L[ℝ] E) :=
  solution (left A) (ContinuousLinearMap.id ℝ E)

def K (A : ℝ × X → E →L[ℝ] E) :=
  solution (right A) (ContinuousLinearMap.id ℝ E)

section Symmetry
variable [TopologicalSpace X] [FirstCountableTopology X] [CompleteSpace E]

theorem J_eq_of_eq {x y : X} (h : ∀ s ≥ (0 : ℝ), A (s,x) = A (s,y)) (ht : 0 ≤ t) :
    J A (t,x) = J A (t,y) :=
  solution_eq_of_eq _ (fun s hs => by simp only [left, h s hs]) ht

theorem K_eq_of_eq {x y : X} (h : ∀ s ≥ (0 : ℝ), A (s,x) = A (s,y)) (ht : 0 ≤ t) :
    K A (t,x) = K A (t,y) :=
  solution_eq_of_eq _ (fun s hs => by simp only [right, h s hs]) ht

end Symmetry

theorem const_of_zero {u : ℝ → E} (hu : ∀ s ≥ (0 : ℝ), HasDerivWithinAt u 0 (Ici 0) s)
    {s : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : u s = u t := by
  have h := (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) (C := 0) hu (fun _ _ => by simp) ht hs
  simpa [sub_eq_zero] using h

theorem limit_clm {f : ℝ → E →L[ℝ] E} {L : E →L[ℝ] E} {g : ℝ → E} {b : E}
    (hf : Tendsto f atTop (𝓝 L)) (hg : Tendsto g atTop (𝓝 b)) :
    Tendsto (fun s => f s (g s)) atTop (𝓝 (L b)) :=
  (show Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) from
    continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp (hf.prodMk_nhds hg)

variable [TopologicalSpace X]
namespace Controlled
variable (h : Controlled A C)
include h

theorem left_controlled : Controlled (left A) C where
  nonneg := h.nonneg
  continuous := (ContinuousLinearMap.compL ℝ E E E).continuous.comp_continuousOn h.continuous
  bound s hs x := by
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (A (s,x))) ?_).trans
      (h.bound s hs x)
    exact fun P => (A (s,x)).opNorm_comp_le P

theorem right_controlled : Controlled (right A) C where
  nonneg := h.nonneg
  continuous := ((ContinuousLinearMap.compL ℝ E E E).flip.continuous.comp_continuousOn
    h.continuous).neg
  bound s hs x := by
    unfold right
    rw [norm_neg]
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (A (s,x))) ?_).trans
      (h.bound s hs x)
    intro P
    rw [mul_comm]
    exact P.opNorm_comp_le _

variable [CompleteSpace E] [FirstCountableTopology X]

theorem J_continuous : ContinuousOn (J A) (halfStrip X) :=
  h.left_controlled.solution_continuous _

theorem K_continuous : ContinuousOn (K A) (halfStrip X) :=
  h.right_controlled.solution_continuous _

theorem J_bound (ht : 0 ≤ t) (x : X) : ‖J A (t,x)‖ ≤ exp C :=
  (h.left_controlled.solution_bound _ ht x).trans (mul_le_of_le_one_right (exp_pos C).le
    ContinuousLinearMap.norm_id_le)

theorem K_bound (ht : 0 ≤ t) (x : X) : ‖K A (t,x)‖ ≤ exp C :=
  (h.right_controlled.solution_bound _ ht x).trans (mul_le_of_le_one_right (exp_pos C).le
    ContinuousLinearMap.norm_id_le)

theorem J_error (ht : 0 ≤ t) (x : X) :
    ‖J A (t,x) - ContinuousLinearMap.id ℝ E‖ ≤ C * exp C * (T t)⁻¹ :=
  (h.left_controlled.solution_error _ ht x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (exp_pos C).le
      ContinuousLinearMap.norm_id_le) h.nonneg) (inv_nonneg.mpr (T_pos ht).le))

theorem K_error (ht : 0 ≤ t) (x : X) :
    ‖K A (t,x) - ContinuousLinearMap.id ℝ E‖ ≤ C * exp C * (T t)⁻¹ :=
  (h.right_controlled.solution_error _ ht x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (exp_pos C).le
      ContinuousLinearMap.norm_id_le) h.nonneg) (inv_nonneg.mpr (T_pos ht).le))

theorem J_limit (x : X) :
    Tendsto (fun s => J A (s,x)) atTop (𝓝 (ContinuousLinearMap.id ℝ E)) :=
  h.left_controlled.solution_limit _ x

theorem K_limit (x : X) :
    Tendsto (fun s => K A (s,x)) atTop (𝓝 (ContinuousLinearMap.id ℝ E)) :=
  h.right_controlled.solution_limit _ x

theorem J_deriv (ht : 0 ≤ t) (x : X) :
    HasDerivWithinAt (fun s => J A (s,x)) ((A (t,x)).comp (J A (t,x))) (Ici 0) t :=
  h.left_controlled.solution_deriv _ ht x

theorem K_deriv (ht : 0 ≤ t) (x : X) :
    HasDerivWithinAt (fun s => K A (s,x)) (-((K A (t,x)).comp (A (t,x)))) (Ici 0) t :=
  h.right_controlled.solution_deriv _ ht x

theorem J_apply_deriv (ht : 0 ≤ t) (x : X) (b : E) :
    HasDerivWithinAt (fun s => J A (s,x) b) (A (t,x) (J A (t,x) b)) (Ici 0) t := by
  simpa using (h.J_deriv ht x).clm_apply (hasDerivWithinAt_const t (Ici 0) b)

theorem terminal_value (x : X) (u : ℝ → E) (b : E)
    (hd : ∀ s ≥ (0:ℝ), HasDerivWithinAt u (A (s,x) (u s)) (Ici 0) s)
    (hl : Tendsto u atTop (𝓝 b)) (ht : 0 ≤ t) : K A (t,x) (u t) = b := by
  have hc : ∀ s ≥ (0:ℝ), HasDerivWithinAt (fun y => K A (y,x) (u y)) 0 (Ici 0) s := by
    intro s hs
    simpa using (h.K_deriv hs x).clm_apply (hd s hs)
  have hlim : Tendsto (fun s => K A (s,x) (u s)) atTop (𝓝 (K A (t,x) (u t))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
    exact const_of_zero hc ht hs
  exact tendsto_nhds_unique hlim (limit_clm (h.K_limit x) hl)

theorem K_J (ht : 0 ≤ t) (x : X) (b : E) : K A (t,x) (J A (t,x) b) = b :=
  h.terminal_value x (fun s => J A (s,x) b) b (fun _ hs => h.J_apply_deriv hs x b)
    (limit_clm (h.J_limit x) tendsto_const_nhds) ht

variable [FiniteDimensional ℝ E]

theorem J_K (ht : 0 ≤ t) (x : X) (b : E) : J A (t,x) (K A (t,x) b) = b := by
  have hi : Function.Injective (J A (t,x)).toLinearMap :=
    Function.LeftInverse.injective (h.K_J ht x)
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective hi b
  change J A (t,x) y = b at hy
  rw [← hy,h.K_J ht x]

theorem terminal_unique (x : X) (u : ℝ → E) (b : E)
    (hd : ∀ s ≥ (0:ℝ), HasDerivWithinAt u (A (s,x) (u s)) (Ici 0) s)
    (hl : Tendsto u atTop (𝓝 b)) (ht : 0 ≤ t) : u t = J A (t,x) b := by
  rw [← h.terminal_value x u b hd hl ht,h.J_K ht x]

end Controlled
end FLRW.Volterra
