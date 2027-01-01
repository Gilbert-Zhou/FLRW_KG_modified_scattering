import FLRW.Composition.Power
import FLRW.Flow.Lipschitz

noncomputable section
open Real MeasureTheory Filter Set Topology
namespace FLRW
variable {d : ℕ} {S A : ℝ} {u : RField d}

lemma Bounded.complexify (hu : Bounded u) :
    Bounded (FLRW.complexify u) ∧ supNorm (FLRW.complexify u) ≤ supNorm u := by
  refine bounded_of_ae ?_ (supNorm_nonneg _)
  filter_upwards [complexify_ae u,hu.ae_le] with x hx he
  rw [hx,Complex.norm_real]
  exact he

namespace Model
variable (M : Model d)

lemma power_acts (hu : Bounded u) :
    Acts M.polarPower (complexify u) (complexify (M.powerField u)) := by
  unfold Acts
  filter_upwards [complexify_ae u,complexify_ae (M.powerField u),M.powerField_ae hu]
    with x ha hb he
  rw [hb,ha,he,polarPower,N,Complex.norm_real,Real.norm_eq_abs,Complex.real_smul,
    Complex.ofReal_mul]

theorem power_tame (hs : M.CompOrder S) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : RField d) (A : ℝ), Bounded u → supNorm u ≤ A →
      InH S 0 (complexify u) →
      HBound S 0 (complexify (M.powerField u)) (C * A^M.k * hNorm S 0 (complexify u)) := by
  obtain ⟨C,hc,hC⟩ := M.polar_tame hs
  refine ⟨1+C,by positivity,?_⟩
  intro u A hu ha hi
  have hp := (supNorm_nonneg _).trans ha
  obtain ⟨v,hv,hb⟩ := hC _ _ hp hi (hu.complexify.1.in_ball (hu.complexify.2.trans ha))
  rw [hv.unique (M.power_acts hu)] at hb
  have hm := hNorm_nonneg S 0 (complexify u)
  exact hb.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (by positivity)) hm)

end Model
end FLRW
