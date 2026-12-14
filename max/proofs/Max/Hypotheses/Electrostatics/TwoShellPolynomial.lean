import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Harmonic tests in three Cartesian coordinates

A polynomial is a finitely supported family of real coefficients, indexed by
the three exponents. The formal Laplacian acts on each monomial separately.
The falling factorial vanishes for exponents zero and one, so truncated
subtraction in the exponent never introduces a spurious term.
-/

namespace Max.Hypotheses.Electrostatics.TwoShell

set_option autoImplicit false
noncomputable section

abbrev Point := Fin 3 → ℝ
abbrev Exponent := ℕ × ℕ × ℕ
abbrev Poly := Exponent →₀ ℝ

def DegreeLE (f : Poly) (n : ℕ) : Prop :=
  ∀ e ∈ f.support, e.1 + e.2.1 + e.2.2 ≤ n

def monomial (p : Point) (e : Exponent) : ℝ :=
  p 0 ^ e.1 * p 1 ^ e.2.1 * p 2 ^ e.2.2

def eval (p : Point) : Poly →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ (monomial p)

def X (a b c : ℕ) : Poly := Finsupp.single (a, b, c) 1

def second (a : ℕ) : ℝ := ↑(a * (a - 1))

def laplaceMono (e : Exponent) : Poly :=
  second e.1 • X (e.1 - 2) e.2.1 e.2.2 +
  second e.2.1 • X e.1 (e.2.1 - 2) e.2.2 +
  second e.2.2 • X e.1 e.2.1 (e.2.2 - 2)

def laplacian : Poly →ₗ[ℝ] Poly := Finsupp.linearCombination ℝ laplaceMono

/-- Exact evaluation at zero on the full harmonic subspace through degree `n`. -/
def Reproduces {ι : Type*} [Fintype ι] (p : ι → Point) (w : ι → ℝ) (n : ℕ) : Prop :=
  ∀ f : Poly, DegreeLE f n → laplacian f = 0 → ∑ i, w i * eval (p i) f = eval 0 f

theorem eval_X (p : Point) (a b c : ℕ) : eval p (X a b c) = monomial p (a, b, c) := by
  simp [X, eval]

theorem laplacian_X (a b c : ℕ) : laplacian (X a b c) = laplaceMono (a, b, c) := by
  simp [X, laplacian]

variable {a b c n : ℕ} {f g : Poly}

theorem degree_X (h : a + b + c ≤ n) : DegreeLE (X a b c) n := by
  intro e he
  have he' : e = (a, b, c) := Finset.mem_singleton.mp (Finsupp.support_single_subset he)
  exact he' ▸ h

theorem DegreeLE.add (hf : DegreeLE f n) (hg : DegreeLE g n) : DegreeLE (f + g) n := by
  intro e he
  exact (Finset.mem_union.mp (Finsupp.support_add he)).elim (hf e) (hg e)

theorem DegreeLE.smul (r : ℝ) (hf : DegreeLE f n) : DegreeLE (r • f) n :=
  fun e he => hf e (Finsupp.support_smul he)

end
end Max.Hypotheses.Electrostatics.TwoShell
