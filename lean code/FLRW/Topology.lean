import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Order.Basic

/-!
Concrete distances on subsets of a common ambient space. All predicates
below carry their domains. In particular no topology of a weaker ambient
norm is used for continuity in the top order.
-/
noncomputable section
open Filter Topology Set
namespace FLRW

structure Domain (X : Type*) where
  carrier : Set X
  dist : X → X → ℝ

namespace Domain

variable {X Y : Type*} (A : Domain X) (B : Domain Y)

def BallAt (x : X) (ε : ℝ) : Set X :=
  {y | y ∈ A.carrier ∧ A.dist y x < ε}

def ClosedBallAt (x : X) (ε : ℝ) : Set X :=
  {y | y ∈ A.carrier ∧ A.dist y x ≤ ε}

def Neighborhood (x : X) (U : Set X) : Prop :=
  x ∈ U ∧ U ⊆ A.carrier ∧ ∃ ε : ℝ, 0 < ε ∧ A.BallAt x ε ⊆ U

def Maps (f : X → Y) (U : Set X) : Prop :=
  U ⊆ A.carrier ∧ MapsTo f U B.carrier ∧
  ∀ x ∈ U, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ y ∈ U, A.dist y x < δ → B.dist (f y) (f x) < ε

def Embeds (B' : Domain X) : Prop := A.Maps B' id A.carrier

def SameTopology (B' : Domain X) : Prop :=
  A.carrier = B'.carrier ∧ A.Embeds B' ∧ B'.Embeds A

def OnPath (f : ℝ → X) : Prop :=
  (∀ t ≥ (0 : ℝ), f t ∈ A.carrier) ∧
  ∀ t ≥ (0 : ℝ), Tendsto (fun u => A.dist (f u) (f t)) (𝓝[Set.Ici 0] t) (𝓝 0)

/-- Uniform convergence on every compact time interval. -/
def Depends (F : X → ℝ → Y) (U : Set X) : Prop :=
  U ⊆ A.carrier ∧ (∀ x ∈ U, B.OnPath (F x)) ∧
  ∀ x ∈ U, ∀ R : ℝ, 0 ≤ R → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ y ∈ U, A.dist y x < δ → ∀ t ∈ Icc 0 R, B.dist (F y t) (F x t) < ε

def IsMetric : Prop :=
  (∀ x ∈ A.carrier, ∀ y ∈ A.carrier, 0 ≤ A.dist x y) ∧
  (∀ x ∈ A.carrier, ∀ y ∈ A.carrier, A.dist x y = 0 ↔ x = y) ∧
  (∀ x ∈ A.carrier, ∀ y ∈ A.carrier, A.dist x y = A.dist y x) ∧
  (∀ x ∈ A.carrier, ∀ y ∈ A.carrier, ∀ z ∈ A.carrier,
    A.dist x z ≤ A.dist x y + A.dist y z)

def IsCompleteMetric : Prop :=
  A.IsMetric ∧ ∀ u : ℕ → X, (∀ n, u n ∈ A.carrier) →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, A.dist (u i) (u j) < ε) →
    ∃ x ∈ A.carrier, Tendsto (fun n => A.dist (u n) x) atTop (𝓝 0)

def HomeoOn (f : X → Y) (g : Y → X) (U : Set X) (V : Set Y) : Prop :=
  A.Maps B f U ∧ B.Maps A g V ∧ MapsTo f U V ∧ MapsTo g V U ∧
  LeftInvOn g f U ∧ LeftInvOn f g V

end Domain

end FLRW
