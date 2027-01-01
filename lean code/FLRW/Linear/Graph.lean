import FLRW.Linear.Cost

/-! A real-linear graph of the exact symbol, before identification with the weak flow. -/
noncomputable section
open MeasureTheory Set
namespace FLRW
variable {d : ℕ}

theorem freqPair_add (u v : Data d) :
    freqPair (u+v) =ᵐ[volume] freqPair u + freqPair v := by
  filter_upwards [Lp.coeFn_add (FT (complexify u.1)) (FT (complexify v.1)),
    Lp.coeFn_add (FT (complexify u.2)) (FT (complexify v.2))] with ξ h1 h2
  simp only [freqPair,Prod.fst_add,Prod.snd_add,map_add,h1,h2,Pi.add_apply,Prod.mk_add_mk]

theorem FT_real_smul (a : ℝ) (w : CField d) :
    FT (a • w) = a • FT w := (FT.restrictScalars ℝ).map_smul a w

theorem freqPair_smul (a : ℝ) (u : Data d) :
    freqPair (a • u) =ᵐ[volume] a • freqPair u := by
  filter_upwards [Lp.coeFn_smul a (FT (complexify u.1)),
    Lp.coeFn_smul a (FT (complexify u.2))] with ξ h1 h2
  simp only [freqPair,Prod.smul_fst,Prod.smul_snd,map_smul,FT_real_smul,h1,h2,Pi.smul_apply,
    Prod.smul_mk]

theorem ampPair_add (w v : CField d) :
    ampPair (w+v) =ᵐ[volume] ampPair w + ampPair v := by
  simp only [ampPair,unpack_add]
  exact freqPair_add _ _

theorem ampPair_smul (a : ℝ) (w : CField d) :
    ampPair (a • w) =ᵐ[volume] a • ampPair w := by
  simp only [ampPair,unpack_smul]
  exact freqPair_smul _ _

theorem pairDensity_meas (s r : ℝ) (u : Data d) :
    AEStronglyMeasurable (pairDensity s r u) volume :=
  ((continuous_weight s r).aestronglyMeasurable.pow 2).mul
    (((freqPair_meas u).fst.norm.pow 2).add ((freqPair_meas u).snd.norm.pow 2))

namespace Model

def Spectral (M : Model d) (t : ℝ) (w : CField d) (u : Data d) : Prop :=
  freqPair u =ᵐ[volume] applySymbol (M.evolve t) (ampPair w)

variable {M : Model d} {t s r : ℝ} {w v : CField d} {u x : Data d}

theorem Spectral.inverse (h : M.Spectral t w u) (ht : 0 ≤ t) :
    ampPair w =ᵐ[volume] applySymbol (M.identify t) (freqPair u) := by
  filter_upwards [h] with ξ hξ
  rw [applySymbol,hξ,applySymbol,CPlane.lift_cancel (M.identify_evolve ht ξ)]

theorem spectral_of_inverse (ht : 0 ≤ t)
    (h : ampPair w =ᵐ[volume] applySymbol (M.identify t) (freqPair u)) : M.Spectral t w u := by
  filter_upwards [h] with ξ hξ
  rw [applySymbol,hξ,applySymbol,CPlane.lift_cancel (M.evolve_identify ht ξ)]

theorem Spectral.unique_data (h : M.Spectral t w u) (h' : M.Spectral t w x) : u = x :=
  freqPair_ext (h.trans (Filter.EventuallyEq.symm h'))

theorem Spectral.unique_amp (h : M.Spectral t w u) (h' : M.Spectral t v u) (ht : 0 ≤ t) :
    w = v := ampPair_ext ((h.inverse ht).trans (h'.inverse ht).symm)

theorem Spectral.add (h : M.Spectral t w u) (h' : M.Spectral t v x) :
    M.Spectral t (w+v) (u+x) := by
  filter_upwards [freqPair_add u x,ampPair_add w v,h,h'] with ξ h1 h2 h3 h4
  simp only [applySymbol,h1,h2,Pi.add_apply,h3,h4,map_add]

theorem Spectral.smul (h : M.Spectral t w u) (a : ℝ) : M.Spectral t (a • w) (a • u) := by
  filter_upwards [freqPair_smul a u,ampPair_smul a w,h] with ξ h1 h2 h3
  simp only [applySymbol,h1,h2,Pi.smul_apply,h3,map_smul]

theorem Spectral.sub (h : M.Spectral t w u) (h' : M.Spectral t v x) :
    M.Spectral t (w-v) (u-x) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (h'.smul (-1))

theorem Spectral.density_le (h : M.Spectral t w u) (ht : 0 ≤ t) (s r : ℝ) :
    ∀ᵐ ξ ∂volume, M.actionDensity s r t u ξ ≤ M.energyBound * pairDensity s r (unpack w) ξ := by
  filter_upwards [h] with ξ hξ
  rw [M.actionDensity_eq,hξ,pairDensity,mul_left_comm M.energyBound]
  exact mul_le_mul_of_nonneg_left (M.cost_evolve ht ξ _) (sq_nonneg _)

theorem Spectral.pair_le (h : M.Spectral t w u) (ht : 0 ≤ t) (s r : ℝ) :
    ∀ᵐ ξ ∂volume, pairDensity s r (unpack w) ξ ≤ M.energyBound * M.actionDensity s r t u ξ := by
  filter_upwards [h.inverse ht] with ξ hξ
  change weight s r ξ ^ 2 * quad (ampPair w ξ) ≤ _
  rw [hξ,M.actionDensity_eq,mul_left_comm M.energyBound]
  exact mul_le_mul_of_nonneg_left (M.quad_identify ht ξ _) (sq_nonneg _)

end Model
end FLRW
