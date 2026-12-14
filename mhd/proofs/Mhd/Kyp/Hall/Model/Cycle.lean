import Mhd.Kyp.Hall.Locality.CycleSymmetry
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Hall performance on periodic cycles

Each field has two parity constraints. All support and symmetry predicates
refer to the original site coordinates of `Mhd.HallCycle`. The rate scales
the full skew generator. The contrast affects only sites 2 and 3.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Matrix Mhd.HallCycle

abbrev Field (m : ℕ) := Fin (2*m) → ℝ

variable {m : ℕ}

def supply (x : State m) : ℝ :=
  ∑ i : Fin (2*m), (-(x (0,i))^2 - (x (1,i))^2 + 7/5*((x (2,i))^2 + (x (3,i))^2))

variable [NeZero (2*m)]

def C (f : Field m) : Field m := fun i => (f (i+1) - f (i-1))/2

def coefficient (c : ℝ) (i : Fin (2*m)) : ℝ :=
  if i.val = 2 ∨ i.val = 3 then 1+c else 1

def H (c : ℝ) (f : Field m) : Field m :=
  -C (fun i => coefficient c i * C f i)

/-- Unit-rate action in the order (bx, vx, by, vy). -/
def G (c : ℝ) (x : State m) : State m :=
  let f (k : Fin 4) : Field m := fun i => x (k,i)
  fun (k,i) => ![C (f 1) i - H c (f 2) i, C (f 0) i,
    C (f 3) i + H c (f 0) i, C (f 2) i] k

theorem H_zero (f : Field m) : H 0 f = -C (C f) := by
  simp [H,coefficient]

/-- At zero contrast the magnetic component is the negative square
of the centered difference. -/
theorem G_zero (x : State m) :
    G 0 x =
      let f (k : Fin 4) : Field m := fun i => x (k,i)
      fun (k,i) => ![C (f 1) i + C (C (f 2)) i, C (f 0) i,
        C (f 3) i - C (C (f 0)) i, C (f 2) i] k := by
  funext ⟨k,i⟩
  fin_cases k <;> simp [G,H_zero,Matrix.cons_val,sub_eq_add_neg]

/-- Affine test on the normalized offset. -/
def Affine (c : ℝ) (B : Storage m) : Prop :=
  ∀ x : State m, Live x → 0 ≤ supply x + 4 * ((B *ᵥ x) ⬝ᵥ G c x)

/-- Supply and exchange after charging both penalized channels. -/
def performance (c l : ℝ) (B : Storage m) (x : State m) : ℝ :=
  supply x + 4*l*((B *ᵥ x) ⬝ᵥ G c x) - 15/4 *
      ∑ i : Fin (2*m), (((B *ᵥ x) (2,i) - 6/5*x (2,i))^2 +
        ((B *ᵥ x) (3,i) - 6/5*x (3,i))^2)

/-- Weak performance on the original realization. No storage size or
locality restrictions are folded into this predicate. -/
def Weak (c l : ℝ) (B : Storage m) : Prop :=
  ∀ x : State m, Live x →
    0 ≤ performance c l B x

/-- Strict residual on nonzero live inputs. -/
def Strict (c l : ℝ) (B : Storage m) : Prop :=
  ∀ x : State m, Live x → x ≠ 0 →
    0 < performance c l B x

theorem Strict.weak {B : Storage m} {c : ℝ} (h : Strict c l B) : Weak c l B := by
  intro x hx
  by_cases hn : x = 0
  · subst x
    simp [performance,supply]
  exact (h x hx hn).le

/-- Dropping the nonnegative penalty allows the entire rate to be
absorbed by scaling the storage matrix. -/
theorem Weak.affine {c l : ℝ} {B : Storage m} (hw : Weak c l B) : Affine c (l • B) := by
  intro x hx
  rw [smul_mulVec, smul_dotProduct, smul_eq_mul, ← mul_assoc]
  have h := hw x hx
  unfold performance at h
  exact le_trans (by positivity) (sub_nonneg.mp h)

end
end Mhd.Kyp.Hall.Model.Cycle
