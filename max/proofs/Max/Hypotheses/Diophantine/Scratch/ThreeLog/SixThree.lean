import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Schedule
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixSizes

/-! # The three-base branch with rational bases

The first base may be below one. Positive powers still have distinct
values, so the same projected cube works without inverting any inputs.
The interpolation minor clears the pivot in both additive coordinates.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixThree

open Max.Arithmetic.CubeProjectionAndThreeLogSchedule
open SixMatrix Rows Cube Pullback

set_option autoImplicit false
noncomputable section

variable {γ : Roots 2} {c : Keys 2} {n H : ℕ}

section
variable {K L q : ℕ}

def k (r : Row K L) : Fin 2 → ℕ := ![first r.2, second r.2]

def input (i : Index) : Input 2 := ![i.1, i.2.1, i.2.2]

theorem row (pivot : c 2 ≠ 0) (γ : Roots 2) (r : Row K L) (i : Index) :
    value γ c (k r) r.1.val (input i) =
      (c 2 : ℚ) ^ r.2.1.val * Rows.entry r (site c γ i) := by
  rw [value, Fin.prod_univ_two, nodes, Fin.prod_univ_three]
  change (Cleared.left c i : ℚ) ^ first r.2 * (Cleared.right c i : ℚ) ^ second r.2 *
    (γ 0 ^ i.1 * γ 1 ^ i.2.1 * γ 2 ^ i.2.2) ^ r.1.val = _
  rw [Cleared.left_cast pivot, Cleared.right_cast pivot, ← degree r.2, pow_add, mul_pow,
    mul_pow]
  simp only [Rows.entry, site]
  ring

theorem shape (pos : 0 < K) (e : Row K L → grid L q) :
    Shape 2 K L (3 * q + L) k (fun r : Row K L => r.1.val) (fun r => input (e r).val) := by
  have h : 2 * Fintype.card (Row K L) = L * (K * (K + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin, ← power_count, mul_left_comm]
  refine ⟨?_, ?_, fun r => ?_, fun i => i.1.isLt, fun r j => ?_⟩
  · linarith only [h, Nat.zero_le (L * K), Nat.zero_le (L * K ^ 2)]
  · linarith only [h, Nat.mul_le_mul_left (L * K) (show K + 1 ≤ 2 * K by omega)]
  · rw [Fin.sum_univ_two]
    change first r.2 + second r.2 < K
    rw [degree]
    exact r.2.1.isLt
  have t := grid_iff.mp (e r).property
  fin_cases j <;> simp [input] <;> omega

theorem selected (pivot : c 2 ≠ 0) (pos : 0 < K)
    (s : Dense.Samples K L (line c γ L) (cube c γ q) (cube c γ q)) :
    Selected K L (3 * q + L) γ c := by
  obtain ⟨e, det⟩ := Minor.interpolation s (covers c γ L q)
  let v (i : Row K L) := (c 2 : ℚ) ^ i.2.1.val
  let A := Matrix.of fun (i j : Row K L) => Rows.entry i (columns c γ L q (e j))
  have nz : ∏ i, v i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ =>
    pow_ne_zero _ (Int.cast_ne_zero.mpr pivot)
  apply SixMatrix.selected (shape pos e)
  have eq : (Matrix.of fun i j => value γ c (k i) i.1.val (input (e j).val)) =
      Matrix.of fun i j => v i * A i j := by
    ext i j
    exact row pivot _ _ _
  rw [eq, Matrix.det_mul_column]
  exact mul_ne_zero nz det

open PositiveGroup Dense in
theorem samples (h : IsPrimitive3 c) (hc : c 2 ≠ 0) (hq : q ≤ vecInfNorm c)
    (pos : ∀ i, 0 < γ i) (ne : γ 0 ≠ 1) (h₂ : L * (K - 1) < q * q)
    (h₃ : (L * (K - 1)) ^ 2 < q ^ 3) :
    Samples K L (line c γ L) (cube c γ q) (cube c γ q) ∨ Short c q (L * (K - 1)) := by
  rcases Pullback.alternative hc h₂ with w | r
  · have p (i : Index) : 0 < (site c γ i).2 :=
      mul_pos (mul_pos (pow_pos (pos _) _) (pow_pos (pos _) _)) (pow_pos (pos _) _)
    have pc : positive (cube c γ q) := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact p i
    refine Or.inl ⟨?_, pc, pc, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact p _
    · have inj : Function.Injective (fun i : ℕ => (site c γ (i, 0, 0)).2) := by
        simpa [site] using (pow_right_injective₀ (pos 0) ne)
      rw [multiplicative, line, Finset.image_image, Function.comp_def,
        Finset.card_image_of_injective _ inj, Finset.card_range]
    · rwa [Cube.projection]
    rwa [cube_size h hc hq, ← mul_pow]
  exact Or.inr r

end

open SixSchedule in
theorem alternative (hn : 16 ≤ n) (hh : 0 < H) (prim : IsPrimitive3 c)
    (pivot : c 2 ≠ 0) (large : q n H ≤ vecInfNorm c) (pos : ∀ i, 0 < γ i) (ne : γ 0 ≠ 1) :
    Selected (K n H) (L n) (R n H) γ c ∨
      ∃ a : Keys 2, a ≠ 0 ∧ (∑ i, a i * c i) = 0 ∧ ∀ i, (a i).natAbs ≤ H * L n ^ 2 := by
  have h₂ : L n * (K n H - 1) < q n H * q n H := by
    rw [← sq]
    exact SixSizes.square hn hh
  rcases samples prim pivot large pos ne h₂ (SixSizes.cube hn hh) with s | ⟨a, ha, ort, h⟩
  · exact Or.inl (selected pivot ((Lpos hn).trans_le (Klarge n hh)) s)
  refine Or.inr ⟨a, ?_, ?_, Schedule.size (SixSizes.short hn hh h)⟩
  · intro e
    simp [IsPrimitive3, e] at ha
  rw [Fin.sum_univ_three]
  exact ort

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixThree
