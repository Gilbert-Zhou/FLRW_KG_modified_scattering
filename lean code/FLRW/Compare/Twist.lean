import FLRW.Compare.Pairs

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {x t D : ℝ} {ξ : Space d}
open Plane
variable {O : ROp d} {θ : Space d → ℝ} {F : RField d} {X₀ : Data d}

def twistPos (M : Model d) (t ϕ : ℝ) (ξ : Space d) :=
  (M.rootRatio t ξ)⁻¹ • M.actionForward t ξ - rot (M.m*t+ϕ)

def twistForce (M : Model d) (t ϕ : ℝ) (ξ : Space d) :=
  (M.rootProduct t ξ)⁻¹ • M.terminal t ξ - M.m⁻¹ • rot (-(M.m*t+ϕ))

lemma twistPos_lift (M : Model d) (ht : 0 ≤ t) (ϕ : ℝ) (ξ : Space d) (z : CPlane) :
    (CPlane.lift (M.twistPos t ϕ ξ) z).1 =
      (CPlane.lift (M.evolve t ξ) z).1 - (CPlane.lift (rot (M.m*t+ϕ)) z).1 := by
  have hh := posError_lift (M:=M) ht ξ z
  rw [posError,CPlane.lift_sub,Prod.fst_sub] at hh
  rw [twistPos,CPlane.lift_sub,Prod.fst_sub,sub_left_inj.mp hh]

lemma twistForce_lift (M : Model d) (t ϕ : ℝ) (ξ : Space d) (z : ℂ) :
    CPlane.lift (M.twistForce t ϕ ξ) (0,z) =
      CPlane.lift (M.identify t ξ) (0,z) -
        M.m⁻¹ • CPlane.lift (rot (-(M.m*t+ϕ))) (0,z) := by
  have hh := M.forceError_lift t ξ z
  rw [forceError,CPlane.lift_sub,CPlane.lift_smul M.m⁻¹] at hh
  rw [twistForce,CPlane.lift_sub,CPlane.lift_smul M.m⁻¹,sub_left_inj.mp hh]

theorem Spectral.twist_pos (h : M.Spectral t u X₀) (ht : 0 ≤ t) (hO : PairRot O θ) :
    ∀ᵐ ξ ∂volume, FT (complexify (X₀.1 - M.C₀ t (O u))) ξ =
      (CPlane.lift (M.twistPos t (θ ξ) ξ) (ampPair u ξ)).1 := by
  filter_upwards [h,FT_sub_ae X₀.1 (M.C₀ t (O u)),M.free_pos t (O u),hO.pair u]
    with ξ hξ h1 h2 h3
  unfold applySymbol at hξ
  rw [h1,h2,h3,lift_plus,M.twistPos_lift ht,← hξ]
  rfl

theorem Spectral.twist_force (h : M.Spectral t u (0,F)) (ht : 0 ≤ t) (hO : PairRot O θ) :
    ∀ᵐ ξ ∂volume, ampPair (O u - M.G₀ t F) ξ =
      CPlane.lift ((rot (θ ξ)).comp (M.twistForce t (θ ξ) ξ)) (freqPair (0,F) ξ) := by
  filter_upwards [h.inverse ht,ampPair_sub (O u) (M.G₀ t F),M.free_force t F,hO.pair u,
    Lp.coeFn_zero ℂ 2 (volume : Measure (Space d))]
    with ξ hξ h1 h2 h3 h0
  rw [h1, Pi.sub_apply,h3,hξ,h2,applySymbol,CPlane.lift_comp]
  simp only [freqPair,map_zero,h0,Pi.zero_apply,M.twistForce_lift,map_sub,map_smul,
    lift_plus,show θ ξ + -(M.m*t+θ ξ) = -(M.m*t) by ring]

end FLRW.Model
