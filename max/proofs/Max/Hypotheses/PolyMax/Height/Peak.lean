import Max.Hypotheses.PolyMax.Height.Peak.Relation
import Max.Hypotheses.PolyMax.Height.Size.Basic

/-! # Sampling a union of components on an explicit grid

The property U only has to be locally constant off the zero set.
There is no restriction on the number of components selected by U.
-/

namespace Max.Hypotheses.PolyMax.Height

open Filter Topology Sampling

set_option autoImplicit false
noncomputable section

theorem gridSize_pos (m d b : ℕ) : 0 < gridSize m d b := Nat.succ_pos _

/-- Sampling denominator given a bit bound for the critical value relation. -/
def mesh (m d b k : ℕ) := m*d*2^b*2^k + 1

private theorem mesh_room {m d b k : ℕ} {v : ℝ}
    (bound : 1 ≤ (2:ℝ)^k * v) :
    (m : ℝ) * ((d * 2^b : ℕ) : ℝ) / (mesh m d b k : ℝ) < v := by
  have pos : 0 < (mesh m d b k : ℝ) := by exact_mod_cast (show 0 < mesh m d b k from Nat.succ_pos _)
  apply (div_lt_iff₀ pos).mpr
  apply (mul_lt_mul_iff_right₀ (show (0:ℝ) < 2^k by positivity)).mp
  calc
    _ = ((m*d*2^b*2^k : ℕ) : ℝ) := by push_cast; ring
    _ < (mesh m d b k : ℝ) := by exact_mod_cast Nat.lt_succ_self _
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right bound pos.le
      rw [one_mul] at h
      exact h.trans_eq (by ring)

/-- The grid spacing puts the variation strictly below the height gap. -/
theorem gridSize_room {m d b : ℕ} {v : ℝ}
    (bound : 1 ≤ (2:ℝ)^((b+d+8) * radius (m+1) d ^ 2) * v) :
    (m : ℝ) * ((d * 2^b : ℕ) : ℝ) / (gridSize m d b : ℝ) < v :=
  mesh_room bound

variable {ι : Type} [Fintype ι] {P : Poly ι} {d b : ℕ} {U : (ι → ℝ) → Prop}

/-- Sample with the mesh supplied by a relation for the value and gradient. -/
theorem sample_of_relation {k : ℕ} (rel : Peak.Relation P k)
    (deg : P.totalDegree ≤ d) (size : weight P ≤ 2^b)
    (boundary : ∀ z, ‖z‖ = 1 → value P z = 0)
    (stable : ∀ z, value P z ≠ 0 → ∀ᶠ w in 𝓝 z, U w ↔ U z)
    {x₀} (inside : ‖x₀‖ ≤ 1) (live : value P x₀ ≠ 0) (good : U x₀) :
    let N := mesh (Fintype.card ι) d b k
    ∃ p : ι → ℤ, (∀ i, (p i).natAbs ≤ N) ∧ ‖grid p N‖ < 1 ∧
      value P (grid p N) ≠ 0 ∧ U (grid p N) := by
  classical
  obtain ⟨x,hx,ok,lower⟩ := Peak.separated_of_relation rel boundary stable inside live good
  refine Sampling.sample (differentiable_value P) boundary stable hx.le ok (by positivity) ?_
    (Nat.succ_pos _) (mesh_room (m := Fintype.card ι) (d := d) (b := b) lower)
  exact fun z hz i => (abs_fderiv_value_single_le P hz i).trans
    (Nat.cast_le.mpr (Nat.mul_le_mul deg size))

/-- The same denominator works for every such region of every
integer polynomial with these degree and coefficient budgets. -/
theorem sample (deg : P.totalDegree ≤ d) (size : weight P ≤ 2^b)
    (boundary : ∀ z, ‖z‖ = 1 → value P z = 0)
    (stable : ∀ z, value P z ≠ 0 → ∀ᶠ w in 𝓝 z, U w ↔ U z)
    {x₀} (inside : ‖x₀‖ ≤ 1) (live : value P x₀ ≠ 0) (good : U x₀) :
    let N := gridSize (Fintype.card ι) d b
    ∃ p : ι → ℤ, (∀ i, (p i).natAbs ≤ N) ∧ ‖grid p N‖ < 1 ∧
      value P (grid p N) ≠ 0 ∧ U (grid p N) :=
  sample_of_relation (Peak.relation deg size) deg size boundary stable inside live good

end
end Max.Hypotheses.PolyMax.Height
