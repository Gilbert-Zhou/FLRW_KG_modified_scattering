import FLRW.Line.OneGN
import FLRW.Analysis.FiniteLp

/-! The comparison with the true L² norm of |Dᵢ|^S f, including zero norms. -/
noncomputable section
open Real MeasureTheory Filter Topology
namespace FLRW
variable {d : ℕ} {i : Fin d} {S M q C : ℝ} {u v : CField d} {g : Space d → ℂ}

def dirSymbol (S : ℝ) (i : Fin d) (u : CField d) (ξ : Space d) :=
  (|ξ i|^S : ℝ) • FT u ξ

theorem dirSymbol_sq (S : ℝ) (i : Fin d) (u : CField d) (ξ : Space d) :
    ‖dirSymbol S i u ξ‖^2 = dirDensity S i u ξ := by
  rw [dirSymbol,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← Real.rpow_mul_natCast
    (abs_nonneg _),dirDensity,Nat.cast_ofNat,mul_comm S]

theorem InH.dirSymbol_mem (hu : InH S 0 u) (hs : 0 ≤ S) (i : Fin d) :
    MemLp (dirSymbol S i u) 2 volume := by
  have hc : Continuous (fun ξ : Space d => |ξ i|^S) :=
    (PiLp.continuous_apply _ _ i).abs.rpow_const (fun _ => Or.inr hs)
  have hm : AEStronglyMeasurable (dirSymbol S i u) volume :=
    hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
  rw [memLp_two_iff_integrable_sq_norm hm]
  simp_rw [dirSymbol_sq]
  exact (hu.direction hs i).1

def absD (hu : InH S 0 u) (hs : 0 ≤ S) (i : Fin d) :=
  FT.symm ((hu.dirSymbol_mem hs i).toLp _)

theorem absD_spec (hu : InH S 0 u) (hs : 0 ≤ S) (i : Fin d) :
    FT (absD hu hs i) =ᵐ[volume] dirSymbol S i u := by
  rw [absD,FT.apply_symm_apply]
  exact (hu.dirSymbol_mem hs i).coeFn_toLp

theorem absD_energy (hu : InH S 0 u) (hs : 0 ≤ S) (i : Fin d) :
    ‖absD hu hs i‖^2 = dirEnergy S i u := by
  rw [← FT.norm_map (absD hu hs i),lp_two_sq,dirEnergy]
  apply integral_congr_ae
  filter_upwards [absD_spec hu hs i] with ξ hx
  rw [hx,dirSymbol_sq]

theorem absD_le (hu : InH S 0 u) (hs : 0 ≤ S) (i : Fin d) :
    ‖absD hu hs i‖ ≤ hNorm S 0 u := by
  apply le_of_sq_le_sq _ (hNorm_nonneg _ _ _)
  rw [absD_energy]
  exact (hu.direction hs i).2

theorem PowerBound.gn_norm (h : PowerBound q g (C * M^(q-2) * dirEnergy S i u))
    (hg : Rep v g) (hu : InH S 0 u) (hs : 0 ≤ S) (hm : 0 ≤ M) (hq : 0 < q) (hc : 0 ≤ C) :
    QBound q v (C^(1/q) * M^(1-2/q) * ‖absD hu hs i‖^(2/q)) := by
  have he : (fun x => ‖g x‖ ^ q) =ᵐ[volume] fun x => ‖v x‖ ^ q :=
    hg.2.mono fun x hx => by simp only [hx]
  apply QBound.of_integral hq (by positivity) (h.1.congr he)
  rw [← integral_congr_ae he]
  refine h.2.trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hc,← Real.rpow_mul hm,← Real.rpow_mul (norm_nonneg _),
    div_mul_cancel₀ _ hq.ne',div_mul_cancel₀ _ hq.ne',sub_mul,one_mul,div_mul_cancel₀ _ hq.ne',
    rpow_one,rpow_two,absD_energy]

end FLRW
