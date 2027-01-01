import FLRW.Branch.Transfer

noncomputable section
open Real MeasureTheory Filter Set Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ} {u v W : CField d} {G H : Fin d → CField d}
  {w : Space d → ℂ} {x z : Space d} {a b y t : ℝ}

namespace Model
variable {s r b η δ μ r' : ℝ} {M : Model d} {U : LowConstants} {g : Amplitude d}
variable {C D K L : ℝ} {V : Space d → Space d}
open scoped FourierTransform ContDiff
variable {φ : Space d → ℂ} {A B : Amplitude d}
variable {R ε : ℝ} {ξ : Space d}
variable {p : Path d} {c : ℝ → ℂ}
variable {X Y : Data d}

lemma TightDensity.outer (ht : TightDensity μ r g) : HighTail μ r g := by
  intro ε he
  filter_upwards [ht.2 _ (pow_pos he 2)] with R hr
  filter_upwards [hr,eventually_ge_atTop (1:ℝ)] with y hy hy1
  apply le_of_sq_le_sq _ he.le
  rw [← bDensity_set (ball_meas _ _).compl (ht.1 y hy1)]
  exact hy.2

lemma clip_step (hu : InH μ r u) (hr : 0 ≤ R) (hy : 1 ≤ y) :
    HBound (μ+1) r (clip (R*y) u) ((1+R)*y*hNorm μ r u) := by
  have hy0 := zero_le_one.trans hy
  refine piece_compare (ball_meas d (R*y)) hu (by positivity) ?_
  intro ξ hξ
  have hh := weight_add μ r 1 0 ξ
  rw [add_zero,weight_noLog,rpow_one] at hh
  rw [hh,mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (weight_pos _ _ _).le
  rw [add_mul,one_mul]
  exact (bracket_le_add _).trans (add_le_add hy hξ)

def projError (M : Model d) (t : ℝ) (u : CField d) (X : Data d) :=
  complexify (X.1 - M.C₀ t u)

lemma projError_add (M : Model d) (t : ℝ) (u v : CField d) (X Y : Data d) :
    M.projError t v Y + M.projError t (u-v) (X-Y) = M.projError t u X := by
  simp only [projError,C₀,smul_sub,Prod.fst_sub,map_sub]
  abel

lemma Spectral.position_zero (he : M.Spectral t u X) (ht : 0 ≤ t) (hu : InH μ r u) :
    HBound μ r (M.projError t u X) (√2*M.posConstant*hNorm μ r u) := by
  have hi := he.position_estimate (b:=μ) (a:=0) ht le_rfl (by norm_num)
    (show InH (μ+0) r u by simpa using hu)
  simpa only [projError,add_zero,mul_zero,rpow_zero,mul_one] using hi

lemma Spectral.position_low (he : M.Spectral (time y) (clip (R*y) u) Y) (hy : 1 ≤ y)
    (hr : 0 ≤ R) (hu : InH μ r u) :
    HBound μ r (M.projError (time y) (clip (R*y) u) Y)
      (√2*M.posConstant*((1+R)*(y*exp (-M.ν*y))*hNorm μ r u)) := by
  have ht := time_nonneg (zero_le_one.trans hy)
  have hc := clip_step hu hr hy
  have h := he.position_estimate ht zero_le_one (by norm_num) hc.1
  rw [T_rpow_eq ht,ell_time,mul_one] at h
  have hp := M.posConstant_nonneg
  exact h.mono ((mul_le_mul_of_nonneg_left hc.2 (by positivity)).trans_eq (by ring))

end Model
end FLRW
