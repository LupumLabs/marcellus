import Max.Arithmetic.DyadicThreshold

/-! Relative precision of interpolation determinants under independent point movements. -/

namespace Max.Arithmetic.DyadicStability

open InterpolationJetRank DyadicThreshold Polynomial

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n K L T q : ℕ}

private def insertColumn (M : Matrix ι ι ℤ) (i : ι) : (ι → ℤ) →ₗ[ℤ] ℤ where
  toFun v := (M.updateCol i v).det
  map_add' := Matrix.det_updateCol_add M i
  map_smul' := Matrix.det_updateCol_smul M i

/-- Number of exponential factors required along an axis. Repeated roots at
one can be represented by a single polynomial sequence. -/
def roots (g : ℕ) (L : ℕ) := if g = 1 then 1 else L

/-- Change one coordinate of every point. Only the determinant needs the common
divisor. Individual entries may be units. -/
theorem det_modEq {g b : ℕ} (hg : Odd g) (hb : K * roots g L ≤ 2 ^ b)
    (v : ι → ℕ → ι → ℤ)
    (hform : ∀ j r, ∃ (c : ℤ) (a : ℕ) (P : Polynomial ℤ), a < L ∧ P.natDegree < K ∧
      ∀ t, v j t r = c * ((g : ℤ) ^ a) ^ t * P.eval (t : ℤ))
    {x y : ι → ℕ} {fixed : Set ι} (same : Set.EqOn x y fixed)
    (h : ∀ w : ι → ℕ, Set.EqOn w x fixed →
      (2 : ℤ) ^ T ∣ (Matrix.of fun i j => v j (w j) i).det)
    (hxy : ∀ i, x i ≡ y i [MOD 2 ^ (b + q)]) :
    (Matrix.of fun i j => v j (x j) i).det ≡
      (Matrix.of fun i j => v j (y j) i).det [ZMOD 2 ^ (T + q + 1)] := by
  let M := fun w : ι → ℕ => Matrix.of fun i j => v j (w j) i
  have update (w : ι → ℕ) (j : ι) (t : ℕ) :
      insertColumn (M w) j (v j t) = (M (Function.update w j t)).det := by
    change ((M w).updateCol j (v j t)).det = _
    congr 1
    ext i k
    by_cases hj : k = j <;> simp [M, hj]
  let mix := fun (s : Finset ι) i => if i ∈ s then y i else x i
  have aux (s : Finset ι) : (M x).det ≡ (M (mix s)).det [ZMOD 2 ^ (T + q + 1)] := by
    induction s using Finset.induction_on with
    | empty => simp [mix]
    | @insert j s hj ih =>
      by_cases held : j ∈ fixed
      · have eq : mix (insert j s) = mix s := by
          funext a
          by_cases ha : a = j
          · simp [mix, ha, hj, same held]
          · simp [mix, ha]
        rwa [eq]
      have one : insertColumn (M (mix s)) j (v j (x j)) ≡
          insertColumn (M (mix s)) j (v j (y j)) [ZMOD 2 ^ (T + q + 1)] := by
        apply DyadicEvaluation.linear_modEq ((Int.odd_coe_nat g).mpr hg) hb _ _ _ _ (hxy j)
        · intro r
          obtain ⟨c, a, P, ha, hp, he⟩ := hform j r
          by_cases h₁ : g = 1
          · exact ⟨c, 0, P, by simp [roots, h₁], hp, fun t => by simp [he, h₁]⟩
          · exact ⟨c, a, P, by simpa [roots, h₁] using ha, hp, he⟩
        · intro t
          rw [update]
          apply h
          intro a ha
          have hne : a ≠ j := fun he => held (he ▸ ha)
          simp [Function.update_of_ne hne, mix, same ha]
      have left : Function.update (mix s) j (x j) = mix s := by
        funext i
        by_cases hi : i = j <;> simp [mix, hi, hj]
      have right : Function.update (mix s) j (y j) = mix (insert j s) := by
        funext i
        by_cases hi : i = j <;> simp [mix, hi]
      rw [update, update, left, right] at one
      exact ih.trans one
  simpa only [mix, Finset.mem_univ, if_true, M] using aux Finset.univ

private lemma degree (r : Row K L) {P Q : Polynomial ℤ}
    (hp : P.natDegree ≤ 1) (hq : Q.natDegree ≤ 1) :
    (P ^ r.2.1.val * Q ^ r.1.val).natDegree < K := by
  apply lt_of_le_of_lt (natDegree_mul_le_of_le
    (natDegree_pow_le_of_le _ hp) (natDegree_pow_le_of_le _ hq))
  have := r.2.1.isLt
  omega

private lemma grid_modEq_on {A B D r k bx by' bz : ℕ} (ha : Odd A) (hb : Odd B) (hd : Odd D)
    (hx : K * roots A L ≤ 2 ^ bx) (hy : K * roots B L ≤ 2 ^ by')
    (hz : (if r = 0 ∧ k = 0 then 1 else K) * roots D L ≤ 2 ^ bz)
    (rows : Fin n → Row K L)
    {i j z i' j' z' : Fin n → ℕ}
    {fixed : Set (Fin n)} (fi : Set.EqOn i i' fixed) (fj : Set.EqOn j j' fixed)
    (fz : Set.EqOn z z' fixed)
    (hi : ∀ t, i t ≡ i' t [MOD 2 ^ (bx + q)])
    (hj : ∀ t, j t ≡ j' t [MOD 2 ^ (by' + q)])
    (hZ : ∀ t, z t ≡ z' t [MOD 2 ^ (bz + q)])
    (h : ∀ x y w, Set.EqOn x i fixed → Set.EqOn y j fixed → Set.EqOn w z fixed →
      (2 : ℤ) ^ T ∣ grid A B D r k rows x y w) :
    grid A B D r k rows i j z ≡ grid A B D r k rows i' j' z' [ZMOD 2 ^ (T + q + 1)] := by
  let f := fun (x y w : ℕ) (s : Fin n) =>
    ((x : ℤ) - r * (w : ℤ)) ^ (rows s).2.1.val *
    ((y : ℤ) + k * (w : ℤ)) ^ (rows s).1.val *
    ((A : ℤ) ^ x * (B : ℤ) ^ y * (D : ℤ) ^ w) ^ (rows s).2.2.val
  apply Int.ModEq.trans (b := grid A B D r k rows i' j z)
  · apply det_modEq ha hx (fun t x => f x (j t) (z t)) _ fi
      (fun u hu => h u j z hu (fun _ _ => rfl) (fun _ _ => rfl)) hi
    intro t s
    refine ⟨((B : ℤ) ^ j t * (D : ℤ) ^ z t) ^ (rows s).2.2.val, (rows s).2.2.val,
      (X - C ((r : ℤ) * z t)) ^ (rows s).2.1.val *
        C ((j t : ℤ) + k * (z t : ℤ)) ^ (rows s).1.val, (rows s).2.2.isLt,
      degree (rows s) ((natDegree_sub_le _ _).trans (by rw [natDegree_X, natDegree_C]; decide))
        (by rw [natDegree_C]; decide), ?_⟩
    intro m
    simp only [f, eval_mul, eval_pow, eval_sub, eval_X, eval_C, mul_pow,
      pow_right_comm (A : ℤ) (rows s).2.2.val m]
    ring
  apply Int.ModEq.trans (b := grid A B D r k rows i' j' z)
  · apply det_modEq hb hy (fun t y => f (i' t) y (z t)) _ fj
      (fun u hu => h i' u z fi.symm hu (fun _ _ => rfl)) hj
    intro t s
    refine ⟨((A : ℤ) ^ i' t * (D : ℤ) ^ z t) ^ (rows s).2.2.val, (rows s).2.2.val,
      C ((i' t : ℤ) - r * (z t : ℤ)) ^ (rows s).2.1.val *
        (X + C ((k : ℤ) * z t)) ^ (rows s).1.val, (rows s).2.2.isLt,
      degree (rows s) (by rw [natDegree_C]; decide)
        ((natDegree_add_le _ _).trans (by rw [natDegree_X, natDegree_C]; decide)), ?_⟩
    intro m
    simp only [f, eval_mul, eval_pow, eval_add, eval_X, eval_C, mul_pow,
      pow_right_comm (B : ℤ) (rows s).2.2.val m]
    ring
  apply det_modEq hd hz (fun t w => f (i' t) (j' t) w) _ fz (fun u hu => h i' j' u fi.symm fj.symm hu) hZ
  intro t s
  refine ⟨((A : ℤ) ^ i' t * (B : ℤ) ^ j' t) ^ (rows s).2.2.val, (rows s).2.2.val,
    (C (i' t : ℤ) - C (r : ℤ) * X) ^ (rows s).2.1.val *
      (C (j' t : ℤ) + C (k : ℤ) * X) ^ (rows s).1.val, (rows s).2.2.isLt, ?_, ?_⟩
  · split
    · rename_i hz
      rw [hz.1, hz.2]
      simp only [Nat.cast_zero, map_zero, zero_mul, sub_zero, add_zero, ← map_pow, ← map_mul,
        natDegree_C, Nat.zero_lt_one]
    · exact degree (rows s)
        ((natDegree_sub_le _ _).trans (by simpa using natDegree_mul_le (p := C (r : ℤ)) (q := X)))
        ((natDegree_add_le _ _).trans (by simpa using natDegree_mul_le (p := C (k : ℤ)) (q := X)))
  · intro m
    simp only [f, eval_mul, eval_pow, eval_sub, eval_add, eval_X, eval_C, mul_pow,
      pow_right_comm (D : ℤ) (rows s).2.2.val m]
    ring

/-- A power of two bounding the recurrence length on each coordinate
preserves the leading bit. Doubling all three periods preserves one more bit.
In the absence of projection, the last axis has no polynomial factor. -/
theorem grid_modEq {A B D r k bx by' bz : ℕ} (ha : Odd A) (hb : Odd B) (hd : Odd D)
    (hx : K * roots A L ≤ 2 ^ bx) (hy : K * roots B L ≤ 2 ^ by')
    (hz : (if r = 0 ∧ k = 0 then 1 else K) * roots D L ≤ 2 ^ bz)
    (rows : Fin n → Row K L)
    (h : ∀ i j z, (2 : ℤ) ^ T ∣ grid A B D r k rows i j z)
    {i j z i' j' z' : Fin n → ℕ}
    (hi : ∀ t, i t ≡ i' t [MOD 2 ^ (bx + q)])
    (hj : ∀ t, j t ≡ j' t [MOD 2 ^ (by' + q)])
    (hZ : ∀ t, z t ≡ z' t [MOD 2 ^ (bz + q)]) :
    grid A B D r k rows i j z ≡ grid A B D r k rows i' j' z' [ZMOD 2 ^ (T + q + 1)] :=
  grid_modEq_on ha hb hd hx hy hz rows (fixed := ∅) (by simp) (by simp) (by simp)
    hi hj hZ (fun x y w _ _ _ => h x y w)

/-- Each marked column has an earlier neighbour in the indicated residue class.
The order prevents cycles and permits several columns to share an anchor. -/
def Cluster (b : ℕ) (s : Finset (Fin n)) (bits : Fin n → ℕ) (i j z : Fin n → ℕ) : Prop :=
  ∀ t ∈ s, ∃ u < t, i t ≡ i u [MOD 2 ^ (b + bits t)] ∧
    j t ≡ j u [MOD 2 ^ (b + bits t)] ∧ z t ≡ z u [MOD 2 ^ (b + bits t)]

/-- The valuation gains add along an ordered forest. Moving its last leaf
cannot disturb any earlier neighbour relation. -/
theorem cluster_dvd {A B D b : ℕ} (ha : Odd A) (hb : Odd B) (hd : Odd D)
    (hlen : K * L ≤ 2 ^ b) (hl : 0 < L) (hk : 0 < K)
    (r k : ℕ) (rows : Fin n → Row K L)
    (h : ∀ i j z, (2 : ℤ) ^ T ∣ grid A B D r k rows i j z)
    {s : Finset (Fin n)} {bits i j z : Fin n → ℕ} (hs : Cluster b s bits i j z) :
    (2 : ℤ) ^ (T + ∑ t ∈ s, (bits t + 1)) ∣ grid A B D r k rows i j z := by
  have root_le (g : ℕ) : roots g L ≤ L := by unfold roots; split <;> omega
  induction s using Finset.induction_on_max generalizing i j z with
  | empty => simpa using h i j z
  | insert t s hlt ih =>
    have ht : t ∉ s := fun ht => (lt_irrefl t) (hlt _ ht)
    obtain ⟨u, hu, hi, hj, hz⟩ := hs t (Finset.mem_insert_self _ _)
    let move := fun (f : Fin n → ℕ) => Function.update f t (f u)
    have fixed (f : Fin n → ℕ) : Set.EqOn f (move f) (Set.Iio t) := by
      intro a ha
      exact (Function.update_of_ne (ne_of_lt ha) _ _).symm
    have near (f : Fin n → ℕ) (hf : f t ≡ f u [MOD 2 ^ (b + bits t)]) :
        ∀ a, f a ≡ move f a [MOD 2 ^ (b + bits t)] := by
      intro a
      by_cases he : a = t
      · simpa [move, he] using hf
      · simp only [move, Function.update_of_ne he]
        exact Nat.ModEq.refl _
    have he := grid_modEq_on (q := bits t) ha hb hd
      ((Nat.mul_le_mul_left K (root_le A)).trans hlen)
      ((Nat.mul_le_mul_left K (root_le B)).trans hlen)
      ((Nat.mul_le_mul (show (if r = 0 ∧ k = 0 then 1 else K) ≤ K by split <;> omega)
        (root_le D)).trans hlen) rows
      (T := T + ∑ a ∈ s, (bits a + 1)) (fixed i) (fixed j) (fixed z)
      (near i hi) (near j hj) (near z hz) (by
        intro i' j' z' ei ej ez
        apply ih
        intro a ha
        obtain ⟨v, hv, pi, pj, pz⟩ := hs a (Finset.mem_insert_of_mem ha)
        have hat : a ∈ Set.Iio t := hlt a ha
        have hvt : v ∈ Set.Iio t := lt_trans hv hat
        exact ⟨v, hv, by rw [ei hat, ei hvt]; exact pi, by rw [ej hat, ej hvt]; exact pj,
          by rw [ez hat, ez hvt]; exact pz⟩)
    have hzero : grid A B D r k rows (move i) (move j) (move z) = 0 := by
      apply Matrix.det_zero_of_column_eq (i := t) (j := u) hu.ne'
      intro a
      simp [move, hu.ne]
    rw [hzero, Int.modEq_zero_iff_dvd] at he
    rw [Finset.sum_insert ht, add_comm (bits t + 1), ← add_assoc, ← add_assoc]
    exact he

end Max.Arithmetic.DyadicStability
