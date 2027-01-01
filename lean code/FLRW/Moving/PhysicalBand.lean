import FLRW.Moving.Physical

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t τ : ℝ}
  {U : LowConstants} {W u v : CField d} {P : SquarePartition d} {j : ℕ}
  {a : Amplitude d}

variable {x R : ℝ}
variable {p : Path d}

lemma project_free (M : Model d) (P : SquarePartition d) (j : ℕ) (t : ℝ) (u : CField d) :
    P.project j (complexify (M.C₀ t u)) = complexify (M.C₀ t (P.project j u)) := by
  have h : realPart (P.project j (M.carrierWave t • u)) = P.realProj j (M.C₀ t u) :=
    congrArg Prod.fst (P.unpack_project j (M.carrierWave t • u))
  rw [← P.realProj_eq,← h,P.project_smul]
  rfl

lemma LowBounds.position_project (h : M.LowBounds b U δ a W) (he : M.AmplitudeOf p a)
    (P : SquarePartition d) (hj : 1 ≤ j) (hy : 0 ≤ y) :
    ‖P.project j (M.positionError p W y)‖ ≤
      M.obsFactor*‖P.project j (a y)‖ + ‖P.project j (M.R y W)‖ := by
  have hu := (h.traj.mem hy).half (h.traj.regular.half M)
  rw [positionError,← amplitude_disp he hy,map_sub,P.project_sub,
    ← P.realProj_eq,P.project_disp j hy hu,M.project_free]
  have hx := Real.sqrt_le_sqrt (M.bandGain_le j y)
  rw [sqrt_one] at hx
  have hh := (h.z_observe P hj hy).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right M.obsFactor_pos.le hx) (norm_nonneg _))
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_complexify];exact hh
  rw [norm_complexify]
  exact M.free_L2 _ _

namespace ComparisonData
variable (q : M.ComparisonData P s b η U)

lemma uniform_G (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {j : ℕ}, 1 ≤ j → ∀ {y}, 0 ≤ y →
      ‖P.project j (a y-M.R y W)‖ ≤ C*logScale j*M.bandSize P s η δ a j := by
  obtain ⟨C,hc,hC⟩ := q.near_G h hs hη
  refine ⟨C+U.err,add_pos hc U.err_pos,?_⟩
  intro j hj y hy
  have hg := M.bandSize_nn P s η h.nonneg a j
  have hl := logScale_pos j
  rcases le_total y (bandEnd q.A j) with ht|ht
  · exact (hC hj ⟨hy,ht⟩).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right U.err_pos.le) hl.le) hg)
  have h1 := (P.project_norm_le j _).trans (q.after_error h ht)
  exact h1.trans (mul_le_mul ((le_add_of_nonneg_left hc.le).trans
    (le_mul_of_one_le_right (add_pos hc U.err_pos).le (logScale_one j)))
    ((M.bandTail_antitone s h.nonneg j (show η ≤ 3*η by linarith)).trans
      (M.tail_le_size P s η δ a j)) (M.bandTail_nn _ _ h.nonneg _)
    (mul_pos (add_pos hc U.err_pos) hl).le)

lemma extended_rotation (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size)
    (hp : M.BandParameters s b₁ b S γ ζ η) (ha : q.A ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {j : ℕ}, 1 ≤ j → ∀ {y}, y ∈ Icc 0 (bandEnd A j) →
      ‖P.project j (M.R y W)‖ ≤ C*logScale j*M.bandSize P s η δ a j := by
  have ha' := q.Apos.trans_le ha
  obtain ⟨D,hD⟩ := hp.lin P ha'.le U.poly_pos
  have he := hD.cost
  have hk := q.chainCost_pos
  refine ⟨D+q.chainCost*(1+A),by positivity,?_⟩
  intro j hj y hy
  have hg := M.bandSize_nn P s η h.nonneg a j
  have h1 := (h.terminal_rotation hD (q.scale.trans ha) hj hy).trans
    (mul_le_mul (le_mul_of_one_le_right he.le (logScale_one j))
      ((M.bandTail_antitone s h.nonneg j (by linarith [hp.eta] : η ≤ 3*η)).trans
        (M.tail_le_size P s η δ a j)) (M.bandTail_nn _ _ h.nonneg _)
      (mul_pos he (logScale_pos _)).le)
  have ht : |y-M.transition j| ≤ bandEnd A j := by
    rw [abs_le]
    constructor <;> linarith [hy.1,hy.2,M.transition_nn j,end_ge (q.scale.trans ha) j]
  have h2 := (q.chain h hs hj y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (band_window_log ha'.le ht) hk.le) hg)
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  unfold chainCost
  ring

end ComparisonData
end FLRW.Model
