import FLRW.Branch.Real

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

lemma real_imag (u : CField d) : realPart (Complex.I • u) = -imagPart u := by
  apply Lp.ext
  filter_upwards [realPart_ae (Complex.I • u),imagPart_ae u,Lp.coeFn_smul Complex.I u,
    Lp.coeFn_neg (imagPart u)] with x h1 h2 h3 h4
  rw [h1,h4,h3,Pi.neg_apply,Pi.smul_apply,h2]
  simp

lemma D₀_as_real (M : Model d) (t : ℝ) (u : CField d) :
    complexify (M.D₀ t u) = M.m • complexify (realPart ((Complex.I*M.carrierWave t) • u)) := by
  rw [mul_smul,real_imag,D₀,neg_smul,map_neg,map_neg,map_smul,smul_neg]

lemma D₀_mem (M : Model d) (t : ℝ) (hu : InH μ r u) :
    InH μ r (complexify (M.D₀ t u)) := by
  rw [M.D₀_as_real]
  exact (hu.smul _).bound.re.1.real_smul _

theorem LowBounds.C₀_limit (h : M.LowBounds b U δ g W) (hg : WeakGradient W G)
    (hw : Rep W w) (ht : TightDensity μ r g) (hμ : 0 < μ) :
    Tendsto (fun y => hNorm μ r (complexify (M.C₀ (time y) (g y)))/growthFactor μ r y)
      atTop (𝓝 (M.moment W G μ / √2)) :=
  h.real_limit hg hw ht hμ (c:=fun y => M.carrierWave (time y)) (fun _ => M.carrier_norm _)

theorem LowBounds.D₀_limit (h : M.LowBounds b U δ g W) (hg : WeakGradient W G)
    (hw : Rep W w) (ht : TightDensity μ r g) (hμ : 0 < μ) :
    Tendsto (fun y => hNorm μ r (complexify (M.D₀ (time y) (g y)))/growthFactor μ r y)
      atTop (𝓝 (M.m*M.moment W G μ / √2)) := by
  have hl := (h.real_limit hg hw ht hμ (c:=fun y => Complex.I*M.carrierWave (time y))
    (fun y => by rw [norm_mul,Complex.norm_I,M.carrier_norm,one_mul])).const_mul M.m
  rw [mul_div_assoc]
  refine hl.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
  rw [M.D₀_as_real,hNorm_real_smul ((ht.1 y hy).smul _).bound.re.1,
    abs_of_pos M.mass,mul_div_assoc]

end Model
end FLRW
