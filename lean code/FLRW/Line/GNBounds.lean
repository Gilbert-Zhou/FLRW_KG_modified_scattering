import FLRW.Line.Optimize

/-! Directional Gagliardo–Nirenberg estimates before taking roots. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace FLRW
variable {d n : ℕ} {i : Fin d} {ρ M q : ℝ} {g f b : Space d → ℂ} {u : CField d}
  {V : Fin d → CField d}

def PowerBound {E : Type*} [NormedAddCommGroup E] (p : ℝ) (g : Space d → E) (C : ℝ) : Prop :=
  Integrable (fun x => ‖g x‖^p) ∧ (∫ x, ‖g x‖^p) ≤ C

theorem PowerBound.mono {E : Type*} [NormedAddCommGroup E] {p C D : ℝ}
    {a : Space d → E} (h : PowerBound p a C) (hc : C ≤ D) : PowerBound p a D :=
  ⟨h.1,h.2.trans hc⟩

theorem PureDerivs.gn_step (h : PureDerivs n u V) (hn : 0 < n) (hp : 0 < ρ) (hr : ρ < 1)
    (hu : InH (n+ρ) 0 u) (hv : Rep (V i) g) (hq : 2 < q) (he : ((n:ℝ)+ρ)*2 = n*q)
    (hm : 0 ≤ M) (hf : ∀ x, Integrable (squareStep ρ i g x) → ∀ z > (0:ℝ),
      z^n * ‖g x‖ ≤ 24*M + 12*z^((n:ℝ)+ρ)*√(squareTotal ρ i g x)) :
    PowerBound q g ((48^q * diffConst ρ) * M^(q-2) * dirEnergy (n+ρ) i u) := by
  have hi := (h.diff_characterization hp hr).mp hu i
  obtain ⟨ha,hI,he'⟩ := hv.square hi
  have hh : ∀ᵐ x ∂volume, ‖g x‖^q ≤ 48^q * M^(q-2) * squareTotal ρ i g x := by
    filter_upwards [ha] with x hx
    apply taylor_optimize (by positivity : (0:ℝ) < n) he hq (norm_nonneg _) hm
      (squareTotal_nonneg _ _ _ _)
    simpa only [Real.rpow_natCast] using hf x hx
  have hu' := hI.const_mul (48^q * M^(q-2))
  have hI' : Integrable (fun x => ‖g x‖^q) := by
    have hc := hv.1.norm.rpow_const (p := q) (fun _ => Or.inr (by linarith))
    refine hu'.mono' hc.aestronglyMeasurable ?_
    filter_upwards [hh] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact hx
  refine ⟨hI',(integral_mono_ae hI' hu' hh).trans_eq ?_⟩
  rw [integral_const_mul,he',h.diff_integral hp hr hi]
  ring

theorem LineDeriv.gn_low (h : LineDeriv i f g) (hf : ∀ y, ‖f y‖ ≤ M) (hp : 0 < ρ)
    (hr : ρ < 1) (hu : InH (1+ρ) 0 u) (hu' : PureDerivs 1 u V) (hg : Rep (V i) g) :
    PowerBound (2*(1+ρ)) g ((48^(2*(1+ρ)) * diffConst ρ) *
      M^(2*(1+ρ)-2) * dirEnergy (1+ρ) i u) := by
  have hm := (norm_nonneg _).trans (hf 0)
  have hlo := hu'.gn_step (M := M) (q := 2*(1+ρ)) (by decide) hp hr (by simpa using hu)
    hg (by linarith) (by norm_num; ring) hm
  norm_num at hlo
  apply hlo
  intro x hx z hz
  have hk := h.first_bound hg.1 hf hp.le hx hz
  have ha := mul_nonneg (rpow_pos_of_pos hz (1+ρ)).le (sqrt_nonneg (squareTotal ρ i g x))
  linarith

theorem LineDeriv.gn_high (h : LineDeriv i f g) (hg : Continuous g)
    (h' : LineDeriv i g b) (hf : ∀ y, ‖f y‖ ≤ M) (hp : 0 < ρ) (hr : ρ < 1)
    (hu : InH (2+ρ) 0 u) (hu' : PureDerivs 2 u V) (hb : Rep (V i) b) :
    PowerBound (2+ρ) b ((48^(2+ρ) * diffConst ρ) *
      M^(2+ρ-2) * dirEnergy (2+ρ) i u) := by
  have hm := (norm_nonneg _).trans (hf 0)
  have hk := hu'.gn_step (M := M) (q := 2+ρ) (by decide) hp hr (by simpa using hu)
    hb (by linarith) (by norm_num; ring) hm
  simp only [Nat.cast_ofNat] at hk
  apply hk
  intro x hx z hz
  exact h.second_bound hg h' hb.1 hf hp.le hx hz

end FLRW
