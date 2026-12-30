import Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinReach

/-! # One positive array with a full table of reached folds

There are two distinct starts in each row. They are fixed before
selecting a column. Endpoints are injective on row-column pairs
and reversal times are injective in each column. The displayed rays
use all selected observers, even when the reversed charge differs
from the observer. The table requires neither maximality of the
starting sample nor the genericity tests of DeleteWitness.Hard.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinFamily

open Electrostatics TwinSites TwinRecord EndMap ReplaySites Set Filter Topology

set_option autoImplicit false
noncomputable section

open FoldResponse Component Graph

structure Family (m k : ℕ) (τ : ℝ) where
  p : Fin (count m k) → Space
  q : Fin (count m k) → ℝ
  key : Fin k → Fin (count m k)
  x : Fin m → Bool → Space
  z : Fin m → Fin k → Space
  t : Fin m → Fin k → unitInterval
  distinct : Function.Injective p
  plane : ∀ i, p i 2 = 0
  positive : ∀ i, 0 < q i
  keys : Function.Injective key
  starts : Function.Injective (Function.uncurry x)
  positions : Function.Injective (Function.uncurry z)
  times : ∀ j, Function.Injective (fun g => t g j)
  early : ∀ g j, (t g j : ℝ) < τ
  order : ∀ g j, x g false 0 < z g j 0 ∧ z g j 0 < x g true 0
  startRay : ∀ g b j, direction p (key j) (x g b) = -axis
  endRay : ∀ g j i, direction p (key i) (z g j) = -axis
  same : ∀ g j, Record p q (key j) (t g j) (z g j)
  hits : ∀ g j b, Ends p q (key j) (x g b) (t g j) (z g j)

namespace Family

variable {m k : ℕ} {τ : ℝ}

theorem first (A : Family m k τ) (g : Fin m) (j : Fin k) (b : Bool) :
    ∃ e : Nondegenerate A.p A.q (A.x g b),
      time '' connectedComponent (base e (A.key j)) = Iio (A.t g j) :=
  TwinConnect.interval (A.hits g j b)

theorem occupied (A : Family m k τ) (g : Fin m) (j : Fin k) :
    {x | Ends A.p A.q (A.key j) x (A.t g j) (A.z g j)} = {A.x g false,A.x g true} := by
  have h := A.order g j
  have ne : A.x g false ≠ A.x g true :=
    fun eq => (h.1.trans h.2).ne (congrArg (fun x : Space => x 0) eq)
  exact (A.same g j).exact ne (A.hits g j false) (A.hits g j true)

theorem chart (A : Family m k τ) (g : Fin m) (j : Fin k) :
    ∀ᶠ R in 𝓝[>] (0:ℝ), TraceReversal.Local A.p A.q (A.key j) (A.z g j) (A.t g j) 1 R :=
  (A.same g j).death (A.hits g j false)

theorem two (A : Family m k τ) (g : Fin m) (j : Fin k) :
    {x | Ends A.p A.q (A.key j) x (A.t g j) (A.z g j)}.encard = 2 := by
  have h := A.order g j
  have ne : A.x g false ≠ A.x g true :=
    fun eq => (h.1.trans h.2).ne (congrArg (fun x : Space => x 0) eq)
  rw [A.occupied g j,encard_pair ne]

end Family

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinFamily
