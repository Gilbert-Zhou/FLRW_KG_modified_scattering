import FLRW.Flow.Power
import FLRW.Flow.Uniform
import FLRW.ScatteringDefinitions

/-! The low-norm Lipschitz estimate uses the actual inverse evolution. -/
noncomputable section
open Real Set MeasureTheory Filter
namespace FLRW.Model
variable {d : ℕ} {L : ℝ} {U V F : RField d} (M : Model d)

open Classical in
def powerField (u : RField d) : RField d :=
  if h : Bounded u then (M.N_mem h).toLp _ else 0

theorem powerField_ae (hu : Bounded U) :
    (M.powerField U : Space d → ℝ) =ᵐ[volume] fun x => M.N (U x) := by
  rw [powerField,dite_eq_left hu]
  exact (M.N_mem hu).coeFn_toLp

theorem powerField_norm (hu : Bounded U) (hu' : supNorm U ≤ L) :
    ‖M.powerField U‖ ≤ L ^ M.k * ‖U‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [M.powerField_ae hu,hu.ae_le] with x hx hx'
  rw [hx,Real.norm_eq_abs,Real.norm_eq_abs]
  exact M.N_bound ((le_of_eq (Real.norm_eq_abs _).symm).trans (hx'.trans hu'))

theorem N_diff_norm (hu : Bounded U) (hu' : supNorm U ≤ L)
    (hv : Bounded V) (hv' : supNorm V ≤ L)
    (hF : ∀ᵐ x ∂volume, F x = M.N (U x) - M.N (V x)) :
    ‖F‖ ≤ M.p * L ^ M.k * ‖U - V‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hF,hu.ae_le,hv.ae_le,Lp.coeFn_sub U V] with x hx hx' hx'' h
  simp only [Real.norm_eq_abs] at hx' hx''
  rw [hx,h,Pi.sub_apply,Real.norm_eq_abs,Real.norm_eq_abs]
  exact M.N_lipschitz (hx'.trans hu') (hx''.trans hv')

theorem powerField_lipschitz (hu : Bounded U) (hu' : supNorm U ≤ L)
    (hv : Bounded V) (hv' : supNorm V ≤ L) :
    ‖M.powerField U - M.powerField V‖ ≤ M.p * L ^ M.k * ‖U - V‖ := by
  apply M.N_diff_norm hu hu' hv hv'
  exact (Lp.coeFn_sub _ _).trans ((M.powerField_ae hu).sub (M.powerField_ae hv))

def lipFactor : ℝ := |M.lam| * (√M.energyBound / M.m) * M.p * √M.energyBound

theorem lipFactor_pos : 0 < M.lipFactor :=
  mul_pos (mul_pos (mul_pos (abs_pos.mpr M.coupling)
    (div_pos (sqrt_pos.mpr M.energyBound_pos) M.mass)) M.p_pos) (sqrt_pos.mpr M.energyBound_pos)

theorem lipConstant : M.LipConstant M.lipFactor := by
  intro t ht L hL a b G D E F ha hb hu hu' hv hv' hF hG
  have hd := ((linearAt_iff ht).mp ha).2.sub ((linearAt_iff ht).mp hb).2
  have hg := ((linearAt_iff ht).mp hG).2.force_L2 ht
  have hp : ‖D.1-E.1‖ ≤ √M.energyBound * ‖a-b‖ := hd.position_L2 ht
  have h := M.N_diff_norm hu hu' hv hv' hF
  have hm := M.mass
  have hp' := M.p_pos
  rw [norm_smul,Real.norm_eq_abs,lipFactor]
  calc
    _ ≤ |M.lam| * (√M.energyBound / M.m *
        (M.p * L ^ M.k * (√M.energyBound * ‖a-b‖))) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine hg.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact h.trans (mul_le_mul_of_nonneg_left hp (by positivity))
    _ = _ := by ring

end FLRW.Model
