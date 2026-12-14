import Max.Fracture.FrozenWorkReceipt
import Max.Whitney.CurlBudgetCertificate
import Max.Whitney.ReceiptCurlRhsReplay

/-! A frozen signed-work receipt and a squared-curl certificate share their test rows.
The certificate uses integer rows. The target can have arbitrary real coefficients. -/

namespace Max.ReceiptCurlComposition

open Matrix FrozenWorkReceipt CurlBudgetCertificate

set_option autoImplicit false

variable {A D K I : Type*} [Fintype A] [Fintype K]
variable {G : Matrix D A ℚ} {a : A → ℚ} {W : Matrix D K ℝ}
variable {T : D → K → ℤ} {b : D → ℤ} {S : D → ℕ}

/-- The work rows use the same positive scales as the actual integer right-hand side.
The receipt indices fix the source and the declared test frame. -/
structure RowBinding (r : Receipt G a) (W : Matrix D K ℝ)
    (T : D → K → ℤ) (b : D → ℤ) (S : D → ℕ) : Prop where
  positive : ∀ i, 0 < S i
  coefficients : ∀ i k, (T i k : ℝ) = S i * W i k
  rhs : ∀ i, (b i : ℚ) / S i = r.moments i

open Aeneas Aeneas.Std Result

omit [Fintype K] in
/-- Successful extracted row clearings bind the cyclic work words to the same receipt.
The stored numerators share their original denominator and each row has its own scale. -/
theorem rowBinding_of_clear_rhs (r : Receipt G a) (moment : D → I64)
    (denominator : U32) (scale : D → U32) (word : D → I32)
    (denominatorPos : 0 < denominator.val) (scalePos : ∀ i, 0 < (scale i).val)
    (stored : ∀ i, (moment i).val / (denominator.val : ℚ) = r.moments i)
    (matrixRows : ∀ i k, (T i k : ℝ) = (scale i).val * W i k)
    (cleared : ∀ i, MaxReceiptCurlRhsSource.curl_budget.receipt.kernel.clear_rhs
      (moment i) denominator (scale i) = ok (.Cleared (word i))) :
    RowBinding r W T (fun i => (word i).val) (fun i => (scale i).val) where
  positive := scalePos
  coefficients := matrixRows
  rhs i := ((ReceiptCurlRhsReplay.clear_rhs_eq_cleared_iff_rat _ _ _ denominatorPos
    (scalePos i) _).mp (cleared i)).trans (stored i)

/-- Signed work in the target frame equals the work of the designated source on every row. -/
def OriginalWork (G : Matrix D A ℚ) (a : A → ℚ) (W : Matrix D K ℝ) (v : K → ℝ) : Prop :=
  W *ᵥ v = fun i => ((G *ᵥ a) i : ℝ)

/-- Clearing the rows preserves exactly the original real feasible set. -/
theorem feasible_iff_original {r : Receipt G a} (binding : RowBinding r W T b S) (v : K → ℝ) :
    Feasible T b v ↔ OriginalWork G a W v := by
  have rhs (i : D) : (b i : ℝ) = (S i : ℝ) * ((G *ᵥ a) i : ℝ) := by
    have hi := binding.rhs i
    rw [r.bound i, div_eq_iff (by exact_mod_cast (binding.positive i).ne' : (S i : ℚ) ≠ 0),
      mul_comm] at hi
    exact_mod_cast hi
  have rowEq (i : D) : realRows T v i = (S i : ℝ) * (W *ᵥ v) i := by
    simp only [realRows_apply, binding.coefficients, mul_assoc, Finset.mul_sum, mulVec, dotProduct]
  rw [Feasible, OriginalWork, funext_iff, funext_iff]
  apply forall_congr'
  intro i
  rw [rowEq, rhs, mul_right_inj' (by exact_mod_cast (binding.positive i).ne' : (S i : ℝ) ≠ 0)]

/-- Row equality is equivalent to equality for every real signed combination of tests. -/
theorem original_iff_signed [Fintype D] (v : K → ℝ) : OriginalWork G a W v ↔
    ∀ e : D → ℝ, e ⬝ᵥ (W *ᵥ v) = e ⬝ᵥ (fun i => ((G *ᵥ a) i : ℝ)) := by
  classical
  constructor
  · intro h e
    exact congrArg (e ⬝ᵥ ·) h
  · intro h
    funext i
    simpa only [single_dotProduct, one_mul] using h (Pi.single i 1)

variable [Fintype I] {C : I → K → ℤ} {w : I → ℕ} {m ν δ d : ℕ}
variable {x q : K → ℤ} {p z : I → ℤ} {y : D → ℤ}
variable {E : LinearMap.BilinForm ℝ (K → ℝ)} {r : Receipt G a}

/-- A bound primal realizes every original work row within the physical squared-curl budget. -/
theorem primal_original (rows : RowBinding r W T b S) (energy : GramBinding E C w m)
    (cert : Primal T b C w m ν δ x d p) :
    OriginalWork G a W (represented x d) ∧ E (represented x d) (represented x d) ≤ (ν : ℝ) / δ := by
  obtain ⟨feasible, bound⟩ := primal_sound_of_gram energy cert
  exact ⟨(feasible_iff_original rows _).mp feasible, bound⟩

/-- The equilibrated adjoint excludes every real target that realizes the original work. -/
theorem adjoint_original [Fintype D] (rows : RowBinding r W T b S) (energy : GramBinding E C w m)
    (cert : Adjoint T b C w m ν δ q z y) {v : K → ℝ} (work : OriginalWork G a W v) :
    (ν : ℝ) / δ < E v v :=
  adjoint_sound_of_gram energy cert ((feasible_iff_original rows v).mpr work)

end Max.ReceiptCurlComposition

/-- info: 'Max.ReceiptCurlComposition.rowBinding_of_clear_rhs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.ReceiptCurlComposition.rowBinding_of_clear_rhs

/-- info: 'Max.ReceiptCurlComposition.feasible_iff_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.ReceiptCurlComposition.feasible_iff_original

/-- info: 'Max.ReceiptCurlComposition.primal_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.ReceiptCurlComposition.primal_original

/-- info: 'Max.ReceiptCurlComposition.adjoint_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.ReceiptCurlComposition.adjoint_original
