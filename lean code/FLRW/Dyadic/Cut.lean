import FLRW.Dyadic.Moderate

/-! A family of weighted high-pass norms.
Low frequencies are damped by a power strictly larger than s. -/
noncomputable section
open Real Set Filter Topology
namespace FLRW.Dyadic
variable {s r a δ x : ℝ} {j n : ℕ}

def cut (a : ℝ) (j : ℕ) (x : ℝ) := min 1 ((x/freq j)^a)
def item (s r a : ℝ) (j : ℕ) (x : ℝ) := bandWeight s r j * cut a j x

lemma cut_nn (hx : 0 ≤ x) (a : ℝ) (j : ℕ) : 0 ≤ cut a j x :=
  le_min zero_le_one (rpow_nonneg (div_nonneg hx (freq_pos _).le) _)
lemma cut_le (x a : ℝ) (j : ℕ) : cut a j x ≤ 1 := min_le_left _ _
lemma item_nn (hx : 0 ≤ x) (s r a : ℝ) (j : ℕ) : 0 ≤ item s r a j x :=
  mul_nonneg (bandWeight_pos _ _ _).le (cut_nn hx _ _)

lemma cut_full (ha : 0 ≤ a) (hx : freq j ≤ x) : cut a j x = 1 :=
  min_eq_left (one_le_rpow ((one_le_div (freq_pos _)).mpr hx) ha)

lemma low (hd : 0 < δ) (hs : δ < s) (r a : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (n j : ℕ), freq n ≤ x → j ≤ n →
      item s r a j x ≤ C * W s r x * ((2:ℝ)^(-δ))^(n-j) := by
  obtain ⟨C,hC,h⟩ := lower hs r
  refine ⟨C,hC,?_⟩
  intro x n j hx hj
  have ht : freq j ≤ x := (freq_mono hj).trans hx
  have hW := W_pos ((freq_one _).trans ht) s r
  have hi := rpow_le_rpow_of_nonpos (div_pos (freq_pos n) (freq_pos j))
    (div_le_div_of_nonneg_right hx (freq_pos _).le) (neg_nonpos.mpr hd.le)
  rw [freq_quot hj,freq_rpow] at hi
  exact (mul_le_of_le_one_right (bandWeight_pos s r j).le (cut_le x a j)).trans
    ((h _ _ (freq_one _) ht).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hi hC.le) hW.le).trans_eq (mul_right_comm _ _ _)))

lemma high (hd : 0 < δ) (hs : s < a-δ) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (n j : ℕ), 1 ≤ x → x ≤ freq n → n ≤ j →
      item s r a j x ≤ C * W s r x * ((2:ℝ)^(-δ))^(j-n) := by
  obtain ⟨C,hC,h⟩ := upper hs r
  refine ⟨C,hC,?_⟩
  intro x n j hx hn hj
  have ht := hn.trans (freq_mono hj)
  have hW := W_pos hx s r
  have hx0 := zero_lt_one.trans_le hx
  have hj0 := freq_pos j
  have hi := rpow_le_rpow_of_nonpos (div_pos hj0 (freq_pos n))
    (div_le_div_of_nonneg_left hj0.le hx0 hn) (neg_nonpos.mpr hd.le)
  rw [freq_quot hj,freq_rpow] at hi
  calc
    _ ≤ C * (freq j/x)^(a-δ) * W s r x * (x/freq j)^a :=
      mul_le_mul (h _ _ hx ht) (min_le_right _ _) (cut_nn hx0.le a j) (by positivity)
    _ = C * W s r x * (freq j/x)^(-δ) := by
      rw [show x/freq j = (freq j/x)⁻¹ by rw [inv_div],inv_rpow (by positivity),
        ← rpow_neg (by positivity),mul_right_comm C _ (W _ _ _),mul_assoc,
        ← rpow_add (by positivity),show a-δ+ -a = -δ by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)

end FLRW.Dyadic
