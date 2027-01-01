import FLRW.Critical.ForwardBootstrap
import FLRW.Evolution.Global

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s P C L l t x y A b r η : ℝ} {a : Amplitude d} {I : Set ℝ}

variable (E : M.CriticalEstimates s b η) {u v W : CField d} {D δ K z : ℝ}
namespace CriticalEstimates

include E in
lemma beta : 1 ≤ M.β := (M.β_eq_one_iff.mpr E.control.critical).ge

variable {E}

lemma Forward.top (h : E.Forward L δ forwardTime a) : TopControl s η δ a :=
  fun _ hy => h.high hy

theorem forward_global (h : E.small L) (hδ : E.fwdPeak*δ < L) (hu : HBound s 0 u δ) :
    ∃ a, E.Forward L δ forwardTime a ∧ a 0 = u := by
  have hj {t : ℝ} (ht : 0 ≤ t) {v : Amplitude d}
      (hv : M.Trajectory s 0 (Icc 0 t) v) (hi : v 0 = u) :
      E.Forward L δ (Icc 0 t) v :=
    forward_bootstrap h hδ ht hv (by rw [hi]; exact hu.2)
  have hb (y : ℝ) (_ : 0 ≤ y) : ∃ R, 0 ≤ R ∧
      ∀ x ∈ Icc (0:ℝ) y, ∀ a, M.Trajectory s 0 (Icc 0 x) a →
        a 0 = u → HBound s 0 (a x) R := by
    refine ⟨δ*exp (η*y),mul_nonneg hu.nonneg (exp_pos _).le,?_⟩
    intro x hx v hv hi
    exact ((hj hx.1 hv hi).high (right_mem_Icc.mpr hx.1)).mono
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 E.pos.le))
        hu.nonneg)
  obtain ⟨a,ha,hi⟩ := global_trajectory E.regular E.beta hu.1 hb
  refine ⟨a,⟨h,ha,show (0:ℝ) ≤ 0 from le_rfl,⟨?_⟩,by rw [hi]; exact hu.2⟩,hi⟩
  intro y hy
  have ht := ha.mono (show Icc 0 y ⊆ forwardTime from fun _ hz => hz.1) ordConnected_Icc
  exact (hj hy ht hi).peak.atTime (right_mem_Icc.mpr hy)

end CriticalEstimates
end FLRW.Model
