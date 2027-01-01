import FLRW.LowOrder.Tracking

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}


structure LowConstants where
  peak : ℝ
  poly : ℝ
  err : ℝ
  decay : ℝ
  tr : ℝ
  rate : ℝ
  peak_pos : 0 < peak
  poly_pos : 0 < poly
  err_pos : 0 < err
  decay_pos : 0 < decay
  tr_pos : 0 < tr
  rate_pos : 0 < rate

structure LowBounds (M : Model d) (b : ℝ) (U : LowConstants) (δ : ℝ) (a : Amplitude d)
    (W : CField d) : Prop where
  nonneg : 0 ≤ δ
  unit : δ ≤ 1
  critical : M.p = M.pc
  traj : M.Trajectory b 0 forwardTime a
  peak : M.PeakOn (U.peak*δ) forwardTime a
  poly : M.LowPolynomial b U.poly δ a W
  error : ∀ y ≥ (0:ℝ), ‖a y-M.R y W‖ ≤ U.err * δ^M.p * exp (-U.decay*y)
  track : M.Tracked U.tr U.rate δ a W

namespace CriticalEstimates
variable {E : M.CriticalEstimates s b η} {F G : CField d → Amplitude d} {S : CField d → CField d}

theorem low_bounds (size : E.Sizing K ε) :
    ∃ U : LowConstants, ∀ {δ : ℝ} {a : Amplitude d} {W : CField d},
      δ ∈ Icc 0 ε → M.Trajectory b 0 forwardTime a → E.Ends K δ a W → M.LowBounds b U δ a W := by
  obtain ⟨A,ha,hA⟩ := E.polynomial
  obtain ⟨C,c,hc,hc',hC⟩ := E.tracked ha
  have h0 := E.rate.margin_pos.trans_le (E.rate.margin_le E.spos E.bpos.le)
  refine ⟨⟨K,A,E.pairCost K,M.ρ s 0-3*η,C,c,size.Kpos,ha,E.pair_pos size.one,h0,hc,hc'⟩,?_⟩
  intro δ a W hd ht h
  have hu := (size.atSize hd).1
  have hp := hA size.one hd.1 hu h
  exact ⟨hd.1,(le_mul_of_one_le_left hd.1 size.one).trans hu,E.control.critical,ht,h.peak,
    hp,fun _ hy => h.low_L2 size.one hd.1 hy,hC size.one hd.1 hu h hp⟩

theorem both_bounds (h : E.Direct K ε F S) (g : E.Reverse K ε G) :
    ∃ U : LowConstants, ∀ u ∈ input d s ε, M.LowBounds b U (hNorm s 0 u) (F u) (S u) ∧
      M.LowBounds b U (hNorm s 0 u) (G u) u := by
  obtain ⟨U,hU⟩ := low_bounds h.size
  refine ⟨U,?_⟩
  intro u hu
  have h1 := (h.atInput u hu).1
  have h2 := g.atInput u hu
  have hd : hNorm s 0 u ∈ Icc 0 ε := ⟨hNorm_nonneg _ _ _,(input_bound hu).2⟩
  exact ⟨hU hd (h1.path.traj.lower E.sub 0) h1.ends,hU hd h2.traj h2.ends⟩

end CriticalEstimates
end FLRW.Model
