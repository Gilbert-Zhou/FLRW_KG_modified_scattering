import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Parameters from (1.1), (1.5), (1.7), (5.1). No scattering assumptions. -/
noncomputable section
open Real
namespace FLRW

structure Model (d : ℕ) where
  α : ℝ
  m : ℝ
  p : ℝ
  lam : ℝ
  dimension : 2 ≤ d
  expansion : 1 / 2 < α
  mass : 0 < m
  power : 1 < p
  coupling : lam ≠ 0

variable {d : ℕ}

def T (t : ℝ) : ℝ := 1 + t
def ell (t : ℝ) : ℝ := log (T t)
def time (y : ℝ) : ℝ := exp y - 1

namespace Model

variable (M : Model d)

def h : ℝ := d * M.α / 2
def q : ℝ := M.h * (1 - M.h)
def k : ℝ := M.p - 1
def β : ℝ := M.h * M.k
def pc : ℝ := 1 + 2 / (d * M.α)
def ν : ℝ := min (M.α - 1/2) (1/2)
def σ : ℝ := 2 * M.α - 1
def θ : ℝ := min M.k 1
def ρ (s r : ℝ) : ℝ := M.ν * min s 2 * (1 - r / s)
def N (z : ℝ) : ℝ := |z| ^ M.k * z
def κ : ℝ := 2 * M.lam / (π * M.m) *
  ∫ u in (0:ℝ)..π/2, (cos u) ^ (M.p + 1)

def Regular (s : ℝ) : Prop := (d : ℝ) / 2 < s ∧ s < min (5/2) (M.p + 1/2)
def Suborder (d : ℕ) (s b : ℝ) : Prop := (d : ℝ) / 2 < b ∧ b < s
def Rate (s b η : ℝ) : Prop := 0 < η ∧ η < M.ρ s b / 10

/-- The two strict margins in (5.1), with the independent auxiliary η. -/
def BandParameters (s b₁ b s' γ ζ η : ℝ) : Prop :=
  s < s' ∧ s' < min (5/2) (M.p + 1/2) ∧
  (d : ℝ) / 2 < b ∧ b < b₁ ∧ b₁ < s ∧
  0 < γ ∧ γ < M.θ * min 1 (b - (d : ℝ) / 2) ∧
  0 < ζ ∧ ζ < 1 ∧ 0 < η ∧ η < 1/4 ∧
  s + 4 * η < (1-ζ)*b + ζ*s' ∧ s + 4 * η < (1-ζ)*(b+γ)

def Allowed (s b₁ : ℝ) : Prop :=
  ∃ b s' γ ζ η : ℝ, M.BandParameters s b₁ b s' γ ζ η

theorem k_pos : 0 < M.k := sub_pos.mpr M.power

end Model

def edsModel (m lam : ℝ) (hm : 0 < m) (hl : lam ≠ 0) : Model 3 where
  α := 2/3
  m := m
  p := 2
  lam := lam
  dimension := by decide
  expansion := by norm_num
  mass := hm
  power := by norm_num
  coupling := hl

end FLRW
