import Max.Arithmetic.DyadicJetSlowBase

/-! §4. Truncated multiplication in the coefficient variable
acts by a finite sum of forward differences in the argument. -/

namespace Max.Arithmetic.DyadicJetSlow

open Matrix Finset DyadicJetIntegral

set_option autoImplicit false

noncomputable section

variable {m r n : ℕ}

open PowerSeries

private lemma convolution (f s : PowerSeries ℚ) (hs : coeff 0 s = 1) :
    jet n (s * f) = jet n f + ∑ i ∈ range n, coeff (i+1) s • jet n (X^(i+1) * f) := by
  funext j
  simp only [jet, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    coeff_X_pow_mul']
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ', hs,
    one_mul, tsub_zero, add_comm]
  congr 1
  refine Eq.trans ?_ (sum_subset (range_mono j.isLt.le) ?_)
  · apply sum_congr rfl
    intro i hi
    rw [if_pos (show i+1 ≤ j.val from mem_range.mp hi)]
  intro i _ hi
  rw [if_neg (show ¬ i+1 ≤ j.val from fun h => hi (mem_range.mpr h)), mul_zero]

private lemma shift (y : R) (d : ℕ) :
    jet n (X^(d+1) * half y) =
      jet n (X^d * half (y+1)) - jet n (X^d * half y) := by
  have h : half (y+1) = half y * (1 + X) := by
    rw [half, half, Subring.coe_add, Subring.coe_one, add_right_comm, binomialSeries_add]
    have e : binomialSeries ℚ (1 : ℚ) = 1 + X := by
      simpa using binomialSeries_nat (A := ℚ) (R := ℚ) 1
    rw [e]
  rw [h, show X^(d+1) * half y = X^d * (half y * (1+X)) - X^d * half y by ring]
  funext j
  exact map_sub _ _ _

end

noncomputable section

open Polynomial

variable {m r n : ℕ}

def change (p : R[X]) := p.comp (X+1) - p

def deform (n : ℕ) (a : ℕ → R) (p : Fin r → R[X]) (j : Fin r) :=
  p j + ∑ i ∈ range n, C (2*a i) * change^[i+1] (p j)

theorem deform_congr (a : ℕ → R) (p : Fin r → R[X])
    (h : ∀ j, 2 ∣ p j - X ^ j.val) (j : Fin r) : 2 ∣ deform n a p j - X ^ j.val := by
  rw [deform, add_sub_right_comm]
  refine dvd_add (h j) (dvd_sum fun i _ => ?_)
  rw [map_mul, map_ofNat, mul_assoc]
  exact dvd_mul_right _ _

private lemma along (p : Fin r → R[X]) (L : (Fin n → ℚ) →ₗ[ℚ] ℚ)
    (M : (Fin r → ℚ) →ₗ[ℚ] ℚ) (h : ∀ y : R, L (jet n (half y)) = M (ev p y))
    (d : ℕ) (y : R) :
    L (jet n (PowerSeries.X^d * half y)) = M (ev (fun j => change^[d] (p j)) y) := by
  induction d generalizing y with
  | zero => simpa using h y
  | succ d ih =>
    rw [shift, map_sub, ih, ih, ← map_sub]
    congr 1
    funext j
    simp [ev, Function.iterate_succ_apply', change, eval_comp]

private lemma move (p : Fin r → R[X]) (L : (Fin n → ℚ) →ₗ[ℚ] ℚ)
    (M : (Fin r → ℚ) →ₗ[ℚ] ℚ) (h : ∀ y : R, L (jet n (half y)) = M (ev p y))
    (s : PowerSeries ℚ) (hs : PowerSeries.coeff 0 s = 1) (a : ℕ → R)
    (ha : ∀ i, PowerSeries.coeff (i+1) s = ↑(2*a i)) (y : R) :
    L (jet n (s * half y)) = M (ev (deform n a p) y) := by
  have e : ev (deform n a p) y = ev p y +
      ∑ i ∈ range n, PowerSeries.coeff (i+1) s • ev (fun j => change^[i+1] (p j)) y := by
    funext j
    simp only [ev, deform, eval_add, eval_finsetSum, eval_mul, eval_C, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ha]
    simp only [← Subring.subtype_apply, map_add, map_sum, map_mul]
  rw [e, convolution _ _ hs, map_add, map_add, map_sum, map_sum, h]
  simp only [map_smul, along p L M h]

private def rowMap (A : Matrix (Fin n) (Fin n) ℚ) (i : Fin n) :
    (Fin n → ℚ) →ₗ[ℚ] ℚ where
  toFun v := (A.updateRow i v).det
  map_add' := det_updateRow_add A i
  map_smul' := det_updateRow_smul A i

private lemma alter (x : Fin m → R) (a : Fin r → Fin (m+r) → ℚ)
    (i : Fin r) (v : Fin (m+r) → ℚ) :
    (grid x a).updateRow (i.natAdd m) v = grid x (Function.update a i v) := by
  ext k j
  cases k using Fin.addCases with
  | left k =>
    have ne : k.castAdd r ≠ i.natAdd m := by
      intro e
      have := congrArg Fin.val e
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    simp [grid, updateRow_apply, ne]
  | right k =>
    by_cases h : k = i
    · subst k
      simp [grid]
    simp [grid, updateRow_apply, Function.update_of_ne h, (Fin.natAdd_injective r m).ne h]

/-- Move the full determinant identity one row at a time. -/
theorem shifted (x : Fin m → R) (y : Fin r → R) (s : PowerSeries ℚ)
    (hs : PowerSeries.coeff 0 s = 1) (a : ℕ → R)
    (ha : ∀ i, PowerSeries.coeff (i+1) s = ↑(2*a i)) :
    (matrix x y s).det =
      factor x r * (Matrix.of fun i => ev (deform (m+r) a (family x)) (y i)).det := by
  let f := fun (t : Finset (Fin r)) (z : Fin r → R) (i : Fin r) =>
    if i ∈ t then jet (m+r) (s * half (z i)) else jet (m+r) (half (z i))
  let g : Finset (Fin r) → (Fin r → R) → Fin r → Fin r → ℚ := fun t z i =>
    if i ∈ t then ev (deform (m+r) a (family x)) (z i) else ev (family x) (z i)
  suffices ∀ t z, (grid x (f t z)).det = factor x r * (Matrix.of (g t z)).det by
    simpa [matrix, f, g] using this univ y
  intro t
  induction t using Finset.induction_on with
  | empty => intro z; simpa [f, g] using base x z
  | @insert i t hi ih =>
    intro z
    let L := rowMap (grid x (f t z)) (i.natAdd m)
    let M := factor x r • rowMap (Matrix.of (g t z)) i
    have h (u : R) : L (jet (m+r) (half u)) = M (ev (family x) u) := by
      have hf : Function.update (f t z) i (jet (m+r) (half u)) =
          f t (Function.update z i u) := by
        funext j
        by_cases e : j = i <;> simp [f, e, hi]
      have hg : (Matrix.of (g t z)).updateRow i (ev (family x) u) =
          Matrix.of (g t (Function.update z i u)) := by
        ext j k
        by_cases e : j = i <;> simp [g, e, hi, updateRow_apply]
      change ((grid x (f t z)).updateRow (i.natAdd m) _).det =
        factor x r * ((Matrix.of (g t z)).updateRow i _).det
      rw [alter, hf, hg, ih]
    have e := move (family x) L M h s hs a ha (z i)
    have hf : Function.update (f t z) i (jet (m+r) (s * half (z i))) = f (insert i t) z := by
      funext j
      by_cases e : j = i <;> simp [f, e]
    have hg : (Matrix.of (g t z)).updateRow i (ev (deform (m+r) a (family x)) (z i)) =
        Matrix.of (g (insert i t) z) := by
      ext j k
      by_cases e : j = i <;> simp [g, e, updateRow_apply]
    change ((grid x (f t z)).updateRow (i.natAdd m) _).det =
      factor x r * ((Matrix.of (g t z)).updateRow i _).det at e
    rwa [alter, hf, hg] at e

end
end Max.Arithmetic.DyadicJetSlow
