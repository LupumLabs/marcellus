import Max.Hypotheses.PolyMax.Height.Dependence.Simplex

/-! # An integer relation using the surplus of columns

If a matrix has u columns and v rows, a pigeonhole argument pays
v / (u−v) times the logarithmic image cost. For the Maxwell incidence
map the number of rows can be exponential in n². Its ratio to the
surplus of columns is only exponential in n. Retaining that ratio
removes a quadratic contribution to the double logarithm of height.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightSurplus

open Height Dependence.Simplex Finset

set_option autoImplicit false

def cost (B k R : ℕ) := (B + k + 2) * R + 1

variable {u v B k R : ℕ}

theorem capacity (cols : u ≤ 2 ^ k) (more : v < u) (ratio : v ≤ R * (u - v)) (B : ℕ) :
    let L := 2 ^ cost B k R
    (2 * (u * (L * 2 ^ B)) + 1) ^ v < L ^ u := by
  intro L
  have bound : 2 * (u * (L * 2 ^ B)) + 1 ≤ 2 ^ (cost B k R + (B + k + 2)) := by
    have pos : 1 ≤ L * 2 ^ B := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    calc
      _ ≤ (2 * u + 1) * (L * 2 ^ B) := by rw [add_mul, one_mul, mul_assoc]; omega
      _ ≤ 2 ^ (k + 2) * (L * 2 ^ B) := by
        apply Nat.mul_le_mul_right
        rw [pow_add]
        have := Nat.two_pow_pos k
        omega
      _ = _ := by
        dsimp only [L]
        rw [← pow_add, ← pow_add]
        congr 1
        omega
  refine (Nat.pow_le_pow_left bound v).trans_lt ?_
  dsimp only [L]
  rw [← pow_mul, ← pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  have saved := Nat.mul_le_mul_left (B + k + 2) ratio
  rw [← mul_assoc] at saved
  have slack : 0 < u - v := Nat.sub_pos_of_lt more
  calc
    _ = cost B k R * v + (B + k + 2) * v := by rw [add_mul]
    _ < cost B k R * v + cost B k R * (u - v) := by
      apply Nat.add_lt_add_left
      rw [cost, add_mul _ 1, one_mul]
      omega
    _ = _ := by rw [← mul_add, Nat.add_sub_of_le more.le]

theorem relation {ι κ : Type*} [Fintype ι] [Fintype κ] (A : ι → κ → ℤ)
    (cols : Fintype.card ι ≤ 2 ^ k) (more : Fintype.card κ < Fintype.card ι)
    (ratio : Fintype.card κ ≤ R * (Fintype.card ι - Fintype.card κ))
    (bound : ∀ i j, (A i j).natAbs ≤ 2 ^ B) :
    ∃ c : ι → ℤ, (∃ i, c i ≠ 0) ∧ (∀ i, (c i).natAbs ≤ 2 ^ cost B k R) ∧
      ∀ j, ∑ i, c i * A i j = 0 := by
  classical
  let L := 2 ^ cost B k R
  let M := Fintype.card ι * (L * 2 ^ B)
  let row (x : ι → Fin L) (j : κ) := ∑ i, ((x i).val : ℤ) * A i j
  have size (x j) : (row x j).natAbs ≤ M := by
    refine (Int.natAbs_sum_le _ _).trans ?_
    have h (i : ι) : (((x i).val : ℤ) * A i j).natAbs ≤ L * 2 ^ B := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (x i).isLt.le (bound i j)
    simpa only [M, card_univ, smul_eq_mul] using
      sum_le_card_nsmul univ _ _ (fun i _ => h i)
  let enc (x : ι → Fin L) (j : κ) : Fin (2 * M + 1) :=
    ⟨(row x j + M).toNat, by have := size x j; omega⟩
  have not_inj : ¬Function.Injective enc := by
    intro inj
    have le := Fintype.card_le_of_injective enc inj
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at le
    exact (capacity cols more ratio B).not_ge le
  obtain ⟨x, y, eq, ne⟩ := Function.not_injective_iff.mp not_inj
  refine ⟨fun i => ((x i).val : ℤ) - (y i).val, ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
    exact ⟨i, sub_ne_zero.mpr fun h => hi (Fin.ext (Int.ofNat_inj.mp h))⟩
  · intro i
    change (((x i).val : ℤ) - (y i).val).natAbs ≤ L
    have := (x i).isLt
    have := (y i).isLt
    omega
  intro j
  simp only [sub_mul, sum_sub_distrib]
  have same : (row x j + M).toNat = (row y j + M).toNat := congrArg Fin.val (congrFun eq j)
  have := size x j
  have := size y j
  change row x j - row y j = 0
  omega

open MvPolynomial in
theorem kernel {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] {L : ℕ}
    (P : ι → Poly σ) (cols : Fintype.card ι ≤ 2 ^ k)
    (more : (rows σ L).card < Fintype.card ι)
    (ratio : (rows σ L).card ≤ R * (Fintype.card ι - (rows σ L).card))
    (fits : ∀ i, (P i).totalDegree ≤ L) (small : ∀ i, weight (P i) ≤ 2 ^ B) :
    ∃ c : ι → ℤ, (∃ i, c i ≠ 0) ∧ (∀ i, (c i).natAbs ≤ 2 ^ cost B k R) ∧
      ∑ i, C (c i) * P i = 0 := by
  obtain ⟨c, active, le, null⟩ := relation (fun i (e : rows σ L) => (P i).coeff e.val)
    cols (by rwa [Fintype.card_coe]) (R := R) (by rwa [Fintype.card_coe])
    (fun i e => (coeff_le_weight _ _).trans (small i))
  refine ⟨c, active, le, MvPolynomial.ext _ _ fun e => ?_⟩
  simp only [coeff_sum, coeff_C_mul, coeff_zero]
  by_cases h : e ∈ rows σ L
  · exact null ⟨e, h⟩
  refine sum_eq_zero fun i _ => ?_
  have out : e ∉ (P i).support := by
    intro he
    have degree := (le_totalDegree he).trans (fits i)
    rw [Finsupp.sum_fintype _ _ (by simp)] at degree
    exact h (mem_rows.mpr degree)
  rw [notMem_support_iff.mp out, mul_zero]

end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightSurplus
