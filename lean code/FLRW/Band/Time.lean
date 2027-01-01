import FLRW.Paralinear.Bounds
import FLRW.LowOrder.Bounds

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}


lemma logFreq_nn (j : ℕ) : 0 ≤ log (freq j) := log_nonneg (freq_one j)

lemma transition_eq (M : Model d) (j : ℕ) :
    M.transition j = (2/M.σ) * log (freq j) := by rw [transition,div_mul_eq_mul_div]

lemma transition_nn (M : Model d) (j : ℕ) : 0 ≤ M.transition j :=
  div_nonneg (mul_nonneg (by norm_num) (logFreq_nn j)) M.σ_pos.le

def firstTime (M : Model d) (j : ℕ) := log (freq j)/M.α

lemma firstTime_nn (M : Model d) (j : ℕ) : 0 ≤ M.firstTime j :=
  div_nonneg (logFreq_nn j) M.α_pos.le

lemma firstTime_le (M : Model d) (j : ℕ) : M.firstTime j ≤ M.transition j := by
  rw [firstTime,transition,div_le_div_iff₀ M.α_pos M.σ_pos,σ]
  linarith [logFreq_nn j]

def bandEnd (A : ℝ) (j : ℕ) := A*log (freq j)

lemma end_ge (ha : 2/M.σ ≤ A) (j : ℕ) : M.transition j ≤ bandEnd A j := by
  rw [transition_eq]
  exact mul_le_mul_of_nonneg_right ha (logFreq_nn _)

lemma bandEnd_nn (ha : 0 ≤ A) (j : ℕ) : 0 ≤ bandEnd A j := mul_nonneg ha (logFreq_nn _)

lemma scale_power (ha : 0 ≤ A) (he : 0 < η) (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ j, (1+bandEnd A j)^r ≤ C * freq j^η := by
  obtain ⟨C,hc,h⟩ := logWeight_le_power he r
  refine ⟨(1+A)^r*C,by positivity,?_⟩
  intro j
  have h0 := logFreq_nn j
  have h1 : 1+bandEnd A j ≤ (1+A)*(1+log (freq j)) := by
    unfold bandEnd
    linarith
  refine (rpow_le_rpow (add_nonneg zero_le_one (bandEnd_nn ha _)) h1 hr).trans ?_
  rw [mul_rpow (by positivity) (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _ (freq_one j)) (by positivity)

lemma BandParameters.eta (h : M.BandParameters s b₁ b S γ ζ η) : 0 < η := h.2.2.2.2.2.2.2.2.2.1

def bandTail (M : Model d) (s η δ : ℝ) (j : ℕ) := δ^M.p * freq j^(-(s+η))

lemma bandTail_nn (M : Model d) (s η : ℝ) (hd : 0 ≤ δ) (j : ℕ) : 0 ≤ M.bandTail s η δ j :=
  mul_nonneg (rpow_nonneg hd _) (rpow_nonneg (freq_pos _).le _)

lemma bandError_end (M : Model d) (s : ℝ) (hk : 0 < K) (ha : 0 ≤ A) (he : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ j, ∀ δ ≥ (0:ℝ), M.bandError s η K δ (1+bandEnd A j) j ≤
      C * M.bandTail s (3*η) δ j := by
  obtain ⟨D,hd,h⟩ := scale_power ha he M.paraOrder_pos.le
  refine ⟨K*D,by positivity,?_⟩
  intro j x hx
  have hf := freq_pos j
  unfold bandError bandTail
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h j)
    (by positivity : 0 ≤ K*x^M.p)) (by positivity)).trans_eq ?_
  rw [show -(s+3*η) = η+ -(s+4*η) by ring,rpow_add hf]
  ring

end FLRW.Model
