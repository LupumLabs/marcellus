import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! Scalar spring energies for one increment with fixed prescribed displacements. -/

namespace Max.CollectiveFracture

open scoped BigOperators

set_option autoImplicit false

/-- Registered current spring identities and prescribed displacements. Earlier
ruptures are absent from the current set and incur no new charge. -/
structure Instance (V E : Type*) where
  source : E → V
  target : E → V
  stiffness : E → ℚ
  cost : E → ℚ
  stiffness_pos : ∀ e, 0 < stiffness e
  cost_pos : ∀ e, 0 < cost e
  current : Finset E
  anchor : V → Option ℚ

/-- Decisions made above a branch of the lower-bound cover. -/
structure Context (E : Type*) where
  broken : Finset E
  intact : Finset E

namespace Context

variable {E : Type*}

def Valid (ctx : Context E) (current : Finset E) : Prop :=
  ctx.broken ⊆ current ∧ ctx.intact ⊆ current ∧ Disjoint ctx.broken ctx.intact

instance [DecidableEq E] (ctx : Context E) (current : Finset E) :
    Decidable (ctx.Valid current) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def Covers (ctx : Context E) (current crack : Finset E) : Prop :=
  crack ⊆ current ∧ ctx.broken ⊆ crack ∧ Disjoint ctx.intact crack

def root : Context E := ⟨∅, ∅⟩

end Context

namespace Instance

variable {V E F : Type*} (A : Instance V E)

def Feasible [RatCast F] (u : V → F) : Prop :=
  ∀ v a, A.anchor v = some a → u v = (a : F)

def drop [Sub F] (u : V → F) (e : E) : F :=
  u (A.source e) - u (A.target e)

def elastic [Field F] (edges : Finset E) (u : V → F) : F :=
  ∑ e ∈ edges, (A.stiffness e : F) * A.drop u e ^ 2 / 2

def charge [Field F] (crack : Finset E) : F :=
  ∑ e ∈ crack, (A.cost e : F)

def energy [Field F] [DecidableEq E] (crack : Finset E) (u : V → F) : F :=
  A.elastic (A.current \ crack) u + A.charge crack

/-- A lower bound covers every feasible displacement and every completion of the branch. -/
def LowerBound [Field F] [LE F] [DecidableEq E] (ctx : Context E) (bound : F) : Prop :=
  ∀ crack u, ctx.Covers A.current crack → A.Feasible u → bound ≤ A.energy crack u

variable [DecidableEq V]

def divergence [AddCommGroup F] (edges : Finset E) (p : E → F) (v : V) : F :=
  ∑ e ∈ edges, ((if v = A.source e then p e else 0) - (if v = A.target e then p e else 0))

def Balanced [AddCommGroup F] (edges : Finset E) (p : E → F) : Prop :=
  ∀ v, A.anchor v = none → A.divergence edges p v = 0

variable [Fintype V]

def boundaryWork [Field F] (edges : Finset E) (p : E → F) : F :=
  ∑ v, match A.anchor v with
  | none => 0
  | some a => (a : F) * A.divergence edges p v

theorem sum_drop_mul_eq [Field F] (edges : Finset E) (p : E → F) (u : V → F) :
    (∑ e ∈ edges, p e * A.drop u e) = ∑ v, u v * A.divergence edges p v := by
  simp only [divergence, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp only [drop, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
  simp [mul_comm]

theorem sum_drop_mul_of_balanced [Field F] (edges : Finset E) (p : E → F) (u : V → F)
    (feasible : A.Feasible u) (balanced : A.Balanced edges p) :
    (∑ e ∈ edges, p e * A.drop u e) = A.boundaryWork edges p := by
  rw [A.sum_drop_mul_eq]
  apply Finset.sum_congr rfl
  intro v _
  cases anchor : A.anchor v with
  | none => simp [balanced v anchor]
  | some a => simp [feasible v a anchor]

end Instance

end Max.CollectiveFracture
