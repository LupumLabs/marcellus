import Max.Hypotheses.PolyMax.Scratch.Resolution.FloorProduct
import Max.Hypotheses.PolyMax.Scratch.Resolution.FloorRow

/-! # Total bit loss over a family of regular solutions

An integer polynomial observable evaluated on a finite family of local
sections has one shared height budget whenever its values are distinct,
nonzero and at most one half in absolute value. Roots with larger values
can be discarded. No bound on the number of other roots is required.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.FloorSum

open Height Peak Polynomial Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {Q : Poly (Option ι)}

private theorem absolute (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

/-- Remove the least power from a common row. Its new constant is
a nonzero integer, and all nonzero values remain roots. -/
theorem polynomial (nz : Q ≠ 0) :
    ∃ p : ℝ[X], 1 ≤ |p.coeff 0| ∧ (∀ i, |p.coeff i| ≤ (weight Q : ℝ)) ∧
      ∀ v, v ≠ 0 → Along Q v → p.eval v = 0 := by
  classical
  obtain ⟨s, ne, sub, inj, row⟩ := FloorRow.common nz
  obtain ⟨u, hu, low⟩ := s.exists_min_image (fun e => e none) ne
  let c (e : Exponent ι) := ((Q.coeff e : ℤ) : ℝ)
  let f (e : Exponent ι) := monomial (e none - u none) (c e)
  refine ⟨∑ e ∈ s, f e, ?_, ?_, ?_⟩
  · rw [finsetSum_coeff, sum_eq_single_of_mem u hu]
    · dsimp only [f, c]
      rw [coeff_monomial, Nat.sub_self, if_pos rfl, absolute]
      have h : 1 ≤ (Q.coeff u).natAbs :=
        Int.natAbs_pos.mpr (MvPolynomial.mem_support_iff.mp (sub hu))
      exact_mod_cast h
    intro e he ne
    have lt : u none < e none := (low e he).lt_of_ne (fun h => ne (inj he hu h.symm))
    simp only [f, coeff_monomial, if_neg (Nat.sub_pos_of_lt lt).ne']
  · intro i
    rw [finsetSum_coeff]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (g := fun e => ((Q.coeff e).natAbs : ℝ)) ?_).trans ?_
    · intro e _
      simp only [f, c, coeff_monomial]
      split
      · exact (absolute _).le
      rw [abs_zero]
      exact Nat.cast_nonneg _
    exact_mod_cast sum_le_weight Q s
  intro v live hv
  apply mul_right_cancel₀ (pow_ne_zero (u none) live)
  rw [zero_mul, ← row v hv, eval_finsetSum, sum_mul]
  refine sum_congr rfl fun e he => ?_
  dsimp only [f, c]
  rw [eval_monomial, mul_assoc, ← pow_add, Nat.sub_add_cancel (low e he)]

variable {α : Type*} {s : Finset α} {bits : α → ℕ}
  {P : Option ι → Poly ι} {G : (ι → ℝ) → ι → ℝ} {d b : ℕ} {x : α → ι → ℝ}

theorem total (deg : ∀ i, (P i).totalDegree ≤ d) (size : ∀ i, weight (P i) ≤ 2 ^ b)
    (eq : ∀ y i, value (P (some i)) y = G y i)
    (inv : ∀ i ∈ s, Floor.Section G (x i))
    (inj : Set.InjOn (fun i => value (P none) (x i)) (s : Set α))
    (live : ∀ i ∈ s, value (P none) (x i) ≠ 0)
    (small : ∀ i ∈ s, (2 : ℝ) ^ (bits i + 1) * |value (P none) (x i)| ≤ 1) :
    ∑ i ∈ s, bits i ≤ Floor.cost (Fintype.card ι) d b := by
  obtain ⟨Q, nz, bound, rel⟩ := Quadratic.dependence deg size
  obtain ⟨p, anchor, hp, root⟩ := polynomial nz
  refine FloorProduct.bits inj small ?_ anchor (fun i => (hp i).trans ?_)
  · exact fun i hi => root _ (live i hi) (FloorRow.along (inv i hi) eq rel)
  exact_mod_cast bound

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.FloorSum
