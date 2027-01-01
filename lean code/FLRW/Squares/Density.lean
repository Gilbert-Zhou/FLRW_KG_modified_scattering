import FLRW.Squares.Support

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
variable {d : ℕ} {s r A B C D K a b t : ℝ} {j : ℕ} {u v : CField d}
  {P : SquarePartition d} {ξ : Space d}

namespace SquarePartition
variable (P : SquarePartition d)

def full (s r : ℝ) (u : CField d) (j : ℕ) :=
  bandWeight s r j ^ 2 * ‖P.project j u‖ ^ 2

def density (s r : ℝ) (u : CField d) (j : ℕ) (ξ : Space d) :=
  bandWeight s r j ^ 2 * (P.symbol j ξ)^2 * ‖FT u ξ‖ ^ 2

lemma series (s r : ℝ) (u : CField d) :
    SpectralSeries (P.full s r u) (P.density s r u) := by
  have he (j : ℕ) : P.density s r u j =ᵐ[volume]
      fun ξ => bandWeight s r j ^ 2 * ‖FT (P.project j u) ξ‖ ^ 2 := by
    filter_upwards [P.project_ae j u] with ξ hx
    simp only [density,hx,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_assoc]
  refine ⟨fun _ _ => by unfold density; positivity,fun j =>
    ((lp_sq_integrable _).const_mul _).congr (he j).symm,?_⟩
  intro j
  rw [integral_congr_ae (he j),integral_const_mul,← lp_two_sq,FT.norm_map,full]

lemma full_succ (s r : ℝ) (u : CField d) (n : ℕ) :
    P.full s r u (n+1) = bandTerm s r (fun j => P.project j u) n := rfl

lemma full_zero (s r : ℝ) (u : CField d) : P.full s r u 0 = ‖P.project 0 u‖^2 := by
  simp [full,bandWeight,logScale,freq_zero]

end SquarePartition
end FLRW
