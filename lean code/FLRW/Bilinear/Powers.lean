import FLRW.Bilinear.Holder

noncomputable section
open Real MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace FLRW.Bilinear
open Taylor
variable {d : ℕ} {i : Fin d} {f g b : Space d → ℂ} {u : CField d}
  {x : Space d} {z S ρ e K A B D I L a p : ℝ} {v w j k : ℂ}
  {T : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℂ}

/-- S = 2 + ρ. The exponent of the singular weight is twice
a = 1 - e + ρ in the notation of the manuscript. -/
def index (S e : ℝ) := 2*(S-(1+e))
def zeroFrac (S : ℝ) := (S-2)/(S-1)
def mixFrac (S ρ : ℝ) := 2*ρ/S

structure Range (S ρ e : ℝ) : Prop where
  order : S = 2+ρ
  frac : 0 ≤ ρ
  small : ρ < 1/2
  exp : e ∈ Icc (0:ℝ) 1
  gap : 1-e+ρ < 1/2

lemma Range.high (h : Range S ρ e) : 2 ≤ S := by linarith [h.order,h.frac]
lemma Range.upper (h : Range S ρ e) : S < 3 := by linarith [h.order,h.small]
lemma Range.singular (h : Range S ρ e) : index S e ∈ Ico (0:ℝ) 1 := by
  unfold index
  constructor <;> linarith [h.high,h.order,h.exp.2,h.gap]

lemma Range.zero_order (h : Range S ρ e) : zeroFrac S ∈ Icc (0:ℝ) 1 := by
  have h₁ : 0 < S-1 := by linarith [h.high]
  exact ⟨div_nonneg (sub_nonneg.mpr h.high) h₁.le,(div_le_one h₁).mpr (by linarith)⟩

lemma Range.mix_order (h : Range S ρ e) : mixFrac S ρ ∈ Icc (0:ℝ) 1 := by
  have hp : 0 < S := by linarith [h.high]
  exact ⟨div_nonneg (by linarith [h.frac]) hp.le,(div_le_one hp).mpr (by linarith [h.small,h.high])⟩

lemma Range.zero_exponents (h : Range S ρ e) :
    -(index S e)*(1-zeroFrac S) ≤ (e-1)*2 ∧ 2*S*(1-zeroFrac S)+2*zeroFrac S = 4 := by
  have h₁ : 0 < S-1 := by linarith [h.high]
  unfold index zeroFrac
  constructor
  · field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr h.high) h.exp.1]
  field_simp
  ring

lemma Range.mix_exponents (h : Range S ρ e) :
    -(index S e)*(1-mixFrac S ρ) ≤ (e-1)*2 ∧
      2*S*(1-mixFrac S ρ) = 4-2*ρ ∧ S*mixFrac S ρ = 2*ρ := by
  have hp : 0 < S := by linarith [h.high]
  have hi := mul_le_mul_of_nonneg_left (h.singular.2.le.trans (show (1:ℝ) ≤ S by linarith [h.high]))
    h.frac
  unfold mixFrac
  constructor
  · field_simp
    unfold index at *
    rw [h.order] at *
    linarith
  constructor <;> field_simp <;> rw [h.order] <;> ring

end FLRW.Bilinear
