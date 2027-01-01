import FLRW.Scaled.Combine

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t τ : ℝ}
  {U : LowConstants} {W u v : CField d} {P : SquarePartition d} {j : ℕ}
  {a : Amplitude d}

variable {x R : ℝ}
variable {B α ρ μ r' ξ₀ T₀ Z : ℝ} {ξ : Space d} {p : Path d} {f : Amplitude d}

lemma major_to_bound (P : SquarePartition d) (hi : InH s r v) (he : 0 < ε)
    (hc : 0 < C) (hd : 0 < D) (hk : 0 < K) :
    ∃ L : ℝ, 0 < L ∧ ∀ {u : CField d} {X : ℝ}, 0 ≤ X → ‖u‖ ≤ K*X →
      (∀ j, 1 ≤ j → ‖P.project j u‖ ≤ C*X*‖P.project j v‖+D*X*freq j^(-(s+ε))) →
      HBound s r u (L*X) := by
  obtain ⟨A,hA⟩ := P.weights s r
  have hb := bandNorm_nonneg s r (bands P v)
  have hm : 0 ≤ marginNorm ε r := sqrt_nonneg _
  have ha := hA.pos
  refine ⟨2*A*(K+(2*C*bandNorm s r (bands P v)+2*D*marginNorm ε r)),by positivity,?_⟩
  intro u X hx hu hu'
  have h := major_approximation r hu'
  have hf := h.finite he (P.plancherel.mp hi)
  have hn := h.norm he (by positivity) (by positivity) (P.plancherel.mp hi)
  refine ⟨P.plancherel.mpr hf,(hA.h_bound hf).trans
    ((mul_le_mul_of_nonneg_left (add_le_add hu hn) (by positivity : 0 ≤ 2*A)).trans_eq ?_)⟩
  ring

def SmoothApprox (s r : ℝ) (a : Amplitude d) : Prop :=
  ∃ S ε C L : ℝ, ∃ f : Amplitude d, s < S ∧ 0 < ε ∧ 0 < C ∧ 0 < L ∧
    ∀ y ≥ (1:ℝ), HBound S 0 (f y) (C*y^S) ∧ HBound s r (a y-f y) (L*y^(s-ε))

lemma smooth_criterion (h0 : 1 < s) (hη : 0 < η) (hi : InH s r (a 0)) (hδ : 0 ≤ δ)
    (hc : 0 < C) (hk : 0 < K) (hd : 0 < D) (hS : s < S)
    (hB : 2 ≤ B) (ho : M.paraOrder ≤ B*(η/2))
    (h1 : ∀ y ≥ (1:ℝ), ∀ j, 1 ≤ j → ‖P.project j (a y)‖ ≤ C*(1+y)*‖P.project j (a 0)‖ +
      C*(1+y)^M.paraOrder*M.bandTail s η δ j)
    (h2 : ∀ y ≥ (1:ℝ), HBound S 0 (f y) (D*y^S) ∧
      ‖a y-f y‖ ≤ K*y^(-(B*(s+η)))) : SmoothApprox s r a := by
  let ε := min (s-1) (min (η/2) ((S-s)/3))
  have he : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  obtain ⟨he₁,he₂,he₃⟩ : ε ≤ s-1 ∧ ε ≤ η/2 ∧ ε ≤ (S-s)/3 := by
    unfold ε
    exact ⟨min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨A,hA⟩ := P.weights S 0
  have ha := hA.pos
  obtain ⟨L,hl,hL⟩ := major_to_bound P hi he (mul_pos two_pos hc)
    (show 0 < K+C*δ^M.p*2^M.paraOrder+A*D by positivity) hk
  refine ⟨S,ε,D,L,f,hS,he,hd,hl,?_⟩
  intro y hy
  have h' := (h2 y hy).1
  have h'' := (h2 y hy).2
  have hy' := zero_lt_one.trans_le hy
  have hn : -(B*(s+η)) ≤ s-ε := by nlinarith
  refine ⟨h',hL (by positivity) (h''.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hy hn) hk.le)) ?_⟩
  intro j hj
  have hb := (project_high hA hj h'.1).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h'.2 ha.le)
      (rpow_nonneg (freq_pos _).le _))
  rw [← mul_assoc A D] at hb
  exact approximation_band h0 hη hB ho he (by linarith) he₂ (by linarith)
    hc hk (mul_pos ha hd) hδ hy (h1 y hy j hj) hb h''

namespace ComparisonData
variable (q : M.ComparisonData P s b η U)

theorem smooth (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size)
    (hp : M.BandParameters s b₁ b S γ ζ η) (hr : M.Regular s)
    (hi : InH s r (a 0)) (hw : InH s r' W) : SmoothApprox s r a := by
  obtain ⟨K,hk⟩ := hp.paralinear P U.poly_pos zero_le_one
  let Z := max 2 (M.paraOrder / (η/2))
  have hZ : 2 ≤ Z := le_max_left _ _
  have ho : M.paraOrder ≤ Z*(η/2) := (div_le_iff₀ (half_pos hp.eta)).mp (le_max_right _ _)
  obtain ⟨T,D,L,f,hT,hD,hL,hf⟩ := h.smooth_model hr hw
    (show 0 < Z*(s+η) from mul_pos (by linarith) (add_pos (hr.pos M) hp.eta))
  exact smooth_criterion (P:=P) (δ:=δ) (hr.one_lt M) hp.eta hi h.nonneg
    (q.coarseCost_pos hk.pos) hL hD hT hZ ho
    (fun y hy _ hj => q.coarse h hs hj hk hp.eta (by linarith)) hf

end ComparisonData
end FLRW.Model
