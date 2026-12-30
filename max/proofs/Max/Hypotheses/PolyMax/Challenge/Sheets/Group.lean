import Max.Hypotheses.PolyMax.Challenge.Sheets.Cancellation
import Max.Hypotheses.PolyMax.Challenge.Annulus.WeakTail

/-! # Nonreal angular mass with one strong group and a weak tail

This is a consequence of the count of all equilibria for one strong group
with a weak tail. It gives no new count. The gap uses only magnitudes, so
every signing keeps it, and the count bounds the real mass through the
angular rounding. The path identity then bounds the nonreal sum from below.
Strengths inside the group are arbitrary up to the largest one. The tail
must lie below the largest strength by a power of the scale whose exponent
grows exponentially with the size of the group.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Sheets.Cancellation

open Filter Topology Set
open Electrostatics Realization ComplexDegree

set_option autoImplicit false
noncomputable section

open ComplexDegree.Angular Annulus

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {o : Fin n} {M : ℝ}
  {T : Finset (Fin n)}

private theorem sign_gap {B : ℝ} (gap : WeakCore.Gap q o T B) (u : Sheet.Signs n) :
    WeakCore.Gap (Sheet.charges q u) o T B := by
  have eq (i) : |Sheet.charges q u i| = |q i| := by
    simp [Sheet.charges,Sheet.polarity,apply_ite abs]
  refine ⟨gap.anchor,mul_ne_zero (Sheet.polarity_ne _) gap.active,fun i => ?_,fun i hi => ?_⟩
  · rw [eq,eq]
    exact gap.peak i
  rw [eq,eq]
  exact gap.tail i hi

/-- Under the scale and the gap of the weak core count, with 2^|T| ≤ n^d, each
signing has at most 55296000 n^(4+d) regular equilibria. -/
theorem group_count (scale : WeakCore.Scale p o M) (gap : WeakCore.Gap q o T (2*M))
    (size : 2^T.card ≤ n^d) (u : Sheet.Signs n) :
    {x | Nondegenerate p (Sheet.charges q u) x}.encard ≤ ((55296000 * n^(4+d) : ℕ) : ℕ∞) :=
  (Set.encard_mono fun _ hx => mem_iff.mpr hx.1).trans
    (weak_core_polynomial_all scale (sign_gap gap u) size)

/-- The restriction of `Uniform n B` to one strong group T with 2^|T| ≤ n^d,
for B = 27648 · 55296000 n^(7+d). Before the path quantifiers it adds the
scale `WeakCore.Scale p o M` and the gap `WeakCore.Gap q o T (2*M)`, with the
largest strength at o ∈ T. `Uniform` asks the same inequality without these
two hypotheses. -/
theorem group_uniform (four : 4 ≤ n) (d : ℕ) :
    ∀ (p : Fin n → Space) (q : Fin n → ℝ), General p → (∀ i, q i ≠ 0) →
      Full p (fun i => (q i : ℂ)) → ∀ (o : Fin n) (T : Finset (Fin n)) (M : ℝ),
      WeakCore.Scale p o M → WeakCore.Gap q o T (2*M) → 2^T.card ≤ n^d →
      ∀ (e : Equiv.Perm (Fin n)) (i : Fin n) (y : Space), (∀ j, y ≠ p j) →
        -((27648 * 55296000 * n^(7+d) : ℕ) : ℝ) ≤
          nonrealMass p q e (Finset.univ.erase i) y := by
  intro p q gp hq full o T M scale gap size e i y away
  have mass := real_upper e i away (group_count scale gap size)
  have total : patterns n * 2 * (55296000 * n^(4+d)) ≤ 27648 * 55296000 * n^(7+d) :=
    calc patterns n * 2 * (55296000 * n^(4+d))
        ≤ 13824 * n^3 * 2 * (55296000 * n^(4+d)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 2 (Budget.patterns_le (by omega)))
      _ = 27648 * 55296000 * n^(7+d) := by ring
  have cast : (patterns n : ℝ) * 2 * ((55296000 * n^(4+d) : ℕ) : ℝ) ≤
      ((27648 * 55296000 * n^(7+d) : ℕ) : ℝ) := by exact_mod_cast total
  have pos : (0:ℝ) ≤ ((n-1:ℕ) : ℝ) * (9 * (n-1:ℕ) * (n-2:ℕ) + 16) := by positivity
  linarith [path_split gp four hq full e i y]

end
end Max.Hypotheses.PolyMax.Challenge.Sheets.Cancellation
