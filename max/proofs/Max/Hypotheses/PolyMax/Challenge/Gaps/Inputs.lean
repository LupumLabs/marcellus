import Max.Hypotheses.PolyMax.Challenge.Gaps.Cover

/-! # Relative net and integer height hypotheses

A real threshold costs its nonnegative ceiling in binary logarithmic
precision. For integer inputs the height of the strengths alone suffices
if every nonempty subset sum is nonzero. Site heights do not enter.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Gaps

open Electrostatics Record Transverse Finset

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n} {x : Space}
    {α : ℝ}

/-- The number of binary digits needed for the relative net threshold.
For thresholds at least one this is zero. -/
def precision (α : ℝ) := ⌈Real.log (α⁻¹) / Real.log 2⌉₊

theorem precision_spec (pos : 0 < α) : 1 ≤ (2:ℝ)^precision α * α := by
  rw [← inv_le_iff_one_le_mul₀ pos,← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_pow]
  exact (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp (Nat.le_ceil _)

theorem relative_peak (pos : 0 < α) (big : ∀ i, mass p q x i ≤ mass p q x j)
    (le : α * |q j| ≤ |net q (core p j ‖x-p j‖)|) : Peak (precision α) p q x j := by
  refine ⟨big,?_⟩
  calc
    _ ≤ (2:ℝ)^precision α * α * |q j| := le_mul_of_one_le_left (abs_nonneg _) (precision_spec pos)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left le (by positivity)

/-- A common weak sign on the core gives the best precision at once. -/
theorem positive_peak (big : ∀ i, mass p q x i ≤ mass p q x j)
    (sign : ∀ i ∈ core p j ‖x-p j‖, 0 ≤ q i) : Peak 0 p q x j := by
  have mem : j ∈ core p j ‖x-p j‖ := by simp [core]
  refine ⟨big,?_⟩
  rw [pow_zero,one_mul,abs_of_nonneg (sign j mem)]
  exact (single_le_sum sign mem).trans (le_abs_self _)

theorem net_ne (sums : DistinctSums 1 q) {s : Finset (Fin n)} (hs : s.Nonempty) :
    net q s ≠ 0 := by
  intro zero
  let mask (i : Fin n) : Fin 2 := if i ∈ s then 1 else 0
  have eq : mask = fun _ => 0 := by
    apply sums
    simpa [mask,apply_ite Fin.val,sum_ite_mem,net] using zero
  obtain ⟨i,hi⟩ := hs
  have ne := congrArg Fin.val (congrFun eq i)
  simp [mask,hi] at ne

theorem integer_peak {z : Fin n → ℤ} (int : ∀ i, q i = (z i : ℝ))
    (live : net q (core p j ‖x-p j‖) ≠ 0)
    (big : ∀ i, mass p q x i ≤ mass p q x j) (height : |z j| ≤ (2:ℤ)^L) : Peak L p q x j := by
  let s := core p j ‖x-p j‖
  have cast : net q s = ((∑ i ∈ s, z i : ℤ) : ℝ) := by simp [net,int]
  have nz : ∑ i ∈ s, z i ≠ 0 := fun eq => live (by change net q s = 0; rw [cast,eq,Int.cast_zero])
  have one : 1 ≤ |net q s| := by
    rw [cast]
    exact_mod_cast Int.one_le_abs nz
  refine ⟨big,le_trans ?_ (le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ 2^L) one)⟩
  rw [int j]
  exact_mod_cast height

/-- An integer realization with a controlled number of bits in the
strengths gives a radius model. No restriction on the sites is used
besides injectivity and the asserted regular roots. -/
theorem integer_model (hn : 0 < n) (hp : Function.Injective p)
    {z : Fin n → ℤ} (int : ∀ i, q i = (z i : ℝ))
    (sums : ∀ s : Finset (Fin n), s.Nonempty → net q s ≠ 0)
    (height : ∀ i, |z i| ≤ (2:ℤ)^L)
    {y : Fin (maxCount n) → Space} (inj : Function.Injective y)
    (roots : ∀ a, Nondegenerate p q (y a)) : RadiusModel n (cost n L) := by
  have nz (i : Fin n) : q i ≠ 0 := by simpa [net] using sums {i} (singleton_nonempty i)
  refine model hp nz inj roots fun a => ?_
  obtain ⟨j,_,big⟩ := exists_max_image univ (mass p q (y a)) ⟨⟨0,hn⟩,mem_univ _⟩
  refine ⟨j,integer_peak int (sums _ ?_) (fun i => big i (mem_univ _)) (height j)⟩
  exact ⟨j,by simp [core]⟩

end
end Max.Hypotheses.PolyMax.Challenge.Gaps
