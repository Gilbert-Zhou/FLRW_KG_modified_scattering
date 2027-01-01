import FLRW.Critical.Estimates

noncomputable section
open Real Set Filter Topology
namespace FLRW
variable {d : ℕ} {M : Model d} {s b L y C D A η : ℝ} {u v : CField d}

theorem HBound.sup (h : HBound b 0 u A) (hb : (d:ℝ)/2 < b) :
    Bounded u ∧ supNorm u ≤ embeddingConst d b * A := by
  obtain ⟨hi,hn⟩ := h.1.bounded hb
  exact ⟨hi,hn.trans (mul_le_mul_of_nonneg_left h.2 (embeddingConst_nonneg _ _))⟩

theorem HBound.real_sup {x : RField d} (h : HBound b 0 (complexify x) A)
    (hb : (d:ℝ)/2 < b) : Bounded x ∧ supNorm x ≤ embeddingConst d b * A := by
  obtain ⟨hi,hn⟩ := h.sup hb
  exact ⟨hi.of_complexify.1,hi.of_complexify.2.trans hn⟩

namespace Model

def obsCost (M : Model d) (b : ℝ) := embeddingConst d b * (√2 * M.posConstant)

lemma obsCost_nonneg (M : Model d) (b : ℝ) : 0 ≤ M.obsCost b :=
  mul_nonneg (embeddingConst_nonneg _ _) (mul_nonneg (sqrt_nonneg _) M.posConstant_nonneg)

theorem peaks_linear (hs : M.Regular s) (hb : Suborder d s b) (hr : M.Rate s b η)
    (hy : 0 ≤ y) (ha : 0 ≤ A) (hu : HBound s 0 u (A*exp (η*y))) (h : supNorm u ≤ L) :
    M.Peaks (L+M.obsCost b*A) y u := by
  have ht := time_nonneg hy
  have hh := M.linearData_spec ht (hu.1.half (hs.half M))
  have h1 := (hh.linear_errors ht (hs.pos M) ⟨(hs.lower hb).pos M |>.le,hb.2.le⟩
    hr.1.le ha (by rw [ell_time]; exact hu)).1
  rw [T_rpow_eq ht,ell_time] at h1
  have h2 : exp ((-M.ρ s b+3*η)*y) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [hr.1,hr.2]) hy)
  have h3 := M.posConstant_nonneg
  obtain ⟨hc,hc'⟩ := (h1.mono (mul_le_of_le_one_right (by positivity) h2)).real_sup hb.1
  have hu' := (hu.1.bounded hs.1).1
  obtain ⟨hf,hf'⟩ := M.free_sup (time y) hu'
  have hh' := hc.add hf
  rw [sub_add_cancel] at hh'
  refine ⟨hu',h.trans (le_add_of_nonneg_right (mul_nonneg (M.obsCost_nonneg _) ha)),hh'.1,?_⟩
  exact hh'.2.trans ((add_le_add hc' (hf'.trans h)).trans_eq (by unfold obsCost; ring))

theorem disp_sub_bound (M : Model d) (hs : 1/2 < b) (hy : 0 ≤ y)
    (hu : InH b 0 u) (hv : InH b 0 v) (h : HBound b 0 (u-v) D) :
    HBound b 0 (complexify (M.disp y u-M.disp y v)) (√M.energyBound * D) := by
  have ht := time_nonneg hy
  have hh := ((M.linearData_spec ht (hu.half hs)).sub
    (M.linearData_spec ht (hv.half hs))).position ht h.1
  exact hh.mono (mul_le_mul_of_nonneg_left h.2 (sqrt_nonneg _))

def changeCost (M : Model d) (b : ℝ) := embeddingConst d b * (1+√M.energyBound)

lemma changeCost_nonneg (M : Model d) (b : ℝ) : 0 ≤ M.changeCost b :=
  mul_nonneg (embeddingConst_nonneg _ _) (by positivity)

theorem Peaks.perturb (h : M.Peaks L y v) (hs : M.Regular b) (hy : 0 ≤ y)
    (hv : InH b 0 v) (hu : HBound b 0 (u-v) D) :
    M.Peaks (L+M.changeCost b*D) y u := by
  have hu' := hu.1.add hv
  rw [sub_add_cancel] at hu'
  obtain ⟨hi,hn⟩ := hu.sup hs.1
  obtain ⟨hj,hm⟩ := (M.disp_sub_bound (hs.half M) hy hu' hv hu).real_sup hs.1
  have h1 := hi.add h.amp
  have h2 := hj.add h.disp
  rw [sub_add_cancel] at h1 h2
  have h3 := embeddingConst_nonneg d b
  have h4 := hu.nonneg
  refine ⟨h1.1,h1.2.trans ((add_le_add hn h.amp_le).trans ?_),h2.1,
    h2.2.trans ((add_le_add hm h.disp_le).trans ?_)⟩
  · unfold changeCost
    linarith only [mul_nonneg (mul_nonneg h3 (sqrt_nonneg M.energyBound)) h4]
  · unfold changeCost
    linarith only [mul_nonneg h3 h4]

end Model
end FLRW
