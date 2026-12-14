import Navier.CyclicTail.Lattice

/-! Factorial localization of solutions of the strong cyclic stencil. -/

namespace Navier.CyclicTail.Lattice

open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

private def cut (P : Wave → Prop) [DecidablePred P] : Lattice →L[ℝ] Lattice :=
  let f (x : Lattice) (k : Wave) := if P k then x k else 0
  have bound (x : Lattice) (k : Wave) : ‖f x k‖ ≤ ‖x k‖ := by
    unfold f
    split <;> simp
  ({ toFun := fun x => ⟨f x, (lp.memℓp x).norm.mono (bound x)⟩
     map_add' := fun x y => lp.ext (funext fun k => by
       change f (x + y) k = f x k + f y k
       by_cases h : P k <;> simp [f, h])
     map_smul' := fun c x => lp.ext (funext fun k => by
       change f (c • x) k = c • f x k
       by_cases h : P k <;> simp [f, h]) } : Lattice →ₗ[ℝ] Lattice).mkContinuous 1 fun x => by
    rw [one_mul]
    exact lp.norm_mono (by norm_num) (bound x)

/-- Orthogonal projection onto the two half-spaces beyond the faces normal to `i`. -/
def slab (i : Fin 3) (n : ℕ) := cut fun k => n < (k i).natAbs

theorem slab_apply (i : Fin 3) (n : ℕ) (x : Lattice) (k : Wave) :
    slab i n x k = if n < (k i).natAbs then x k else 0 := rfl

theorem slab_inner (i : Fin 3) (n : ℕ) (x y : Lattice) :
    ⟪slab i n x, y⟫_ℝ = ⟪x, slab i n y⟫_ℝ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro k
  rw [slab_apply, slab_apply]
  split <;> simp

theorem slab_nested (i : Fin 3) {m n : ℕ} (h : m ≤ n) (x : Lattice) :
    slab i m (slab i n x) = slab i n x := by
  apply lp.ext
  funext k
  simp only [slab_apply]
  split_ifs <;> first | rfl | omega

theorem slab_idem (i : Fin 3) (n : ℕ) (x : Lattice) :
    slab i n (slab i n x) = slab i n x := slab_nested i le_rfl x

theorem slab_diff_sq (i : Fin 3) (n : ℕ) (x : Lattice) :
    ‖slab i n x - slab i (n + 1) x‖ ^ 2 = ‖slab i n x‖ ^ 2 - ‖slab i (n + 1) x‖ ^ 2 := by
  have hp := slab_inner i n x (slab i (n + 1) x)
  rw [slab_nested i (Nat.le_succ n)] at hp
  have hq := slab_inner i (n + 1) x (slab i (n + 1) x)
  rw [slab_idem, real_inner_self_eq_norm_sq] at hq
  rw [norm_sub_sq_real, hp, ← hq]
  ring

theorem slab_floor (i : Fin 3) (n : ℕ) (x : Lattice) :
    (4902 / 10000 : ℝ) * ‖slab i n x‖ ≤ ‖slab i n (operator (slab i n x))‖ := by
  by_cases h : slab i n x = 0
  · simp [h]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
  rw [mul_assoc, ← sq]
  refine (floor _).trans ?_
  have hbound := abs_real_inner_le_norm (slab i n (operator (slab i n x))) (slab i n x)
  rw [slab_inner, slab_idem] at hbound
  exact (le_abs_self _).trans hbound

/-- The shift along `i` sees a denominator containing the squares of both the
normal coordinate and the transport coefficient. -/
theorem block_face (i : Fin 3) (n : ℕ) (k : Wave) (s : Bool) (v : Vec)
    (hl : n + 2 ≤ (neighbor k i s i).natAbs) :
    ((n : ℝ) + 1) * ‖block k i s v‖ ≤ 3 / 2 * ‖v‖ := by
  let l := neighbor k i s
  have hnormal : ((n : ℝ) + 2) ^ 2 ≤ (l i : ℝ) ^ 2 := by
    have hn : (n : ℤ) + 2 ≤ (l i).natAbs := by exact_mod_cast hl
    have h := pow_le_pow_left₀ (by omega) hn 2
    rw [Int.natAbs_sq] at h
    exact_mod_cast h
  have hy : l (i + 1) = k (i + 1) :=
    if_neg (show i + 1 ≠ i from (by decide : ∀ j : Fin 3, j + 1 ≠ j) i)
  have hw : 2 * ((n : ℝ) + 1) * (|(k (i + 1) : ℝ)| + 1) ≤ (weight l : ℝ) := by
    rw [weight_cyclic l i, hy, ← sq_abs (k (i + 1) : ℝ)]
    linarith only [hnormal, sq_nonneg (l (i + 2) : ℝ),
      sq_nonneg (|(k (i + 1) : ℝ)| - ((n : ℝ) + 1))]
  have hp : (0 : ℝ) < weight l := lt_of_lt_of_le (by positivity) hw
  have hs : |(sign s : ℝ)| = 1 := by cases s <;> simp [sign]
  dsimp only [block]
  split
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by change 0 < 3 / (weight l : ℝ); positivity)]
    calc
      _ ≤ ((n : ℝ) + 1) * (3 / (weight l : ℝ) * ((|(k (i + 1) : ℝ)| + 1) * ‖v‖)) := by
        gcongr
        refine (norm_project_le _ _).trans ((norm_add_le _ _).trans ?_)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_mul, hs, one_mul,
          PiLp.norm_single, norm_one, mul_one, add_mul, one_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (norm_project_le _ _) (abs_nonneg _))
          ((PiLp.norm_apply_le _ _).trans (norm_project_le _ _))
      _ ≤ _ := by
        field_simp
        linarith only [mul_le_mul_of_nonneg_right hw (norm_nonneg v)]
  · rw [norm_zero, mul_zero]
    positivity

/-- Exchange the two adjacent layers on each side and fix all other modes. -/
private def faceSwap (i : Fin 3) (n : ℕ) : Equiv.Perm Wave :=
  Function.Involutive.toPerm
    (fun k => if k i = (n : ℤ) + 3 ∨ k i = -(n : ℤ) - 2 then neighbor k i true
      else if k i = -(n : ℤ) - 3 ∨ k i = (n : ℤ) + 2 then neighbor k i false else k) (by
    intro k
    dsimp only
    split_ifs <;> first | rfl | exact neighbor_reverse k i true | exact neighbor_reverse k i false |
      (simp only [neighbor, sign, if_true, Bool.false_eq_true, if_false] at *; omega))

/-- If the data vanish on the side containing the output, only the paired
boundary site can feed its row. This works on either side of the cut. -/
private theorem crossing (i : Fin 3) (n : ℕ) (x : Lattice) (k : Wave)
    (h : ∀ l : Wave, (n + 2 < (l i).natAbs ↔ n + 2 < (k i).natAbs) → x l = 0)
    (hne : operator x k ≠ 0) :
    ∃ s, faceSwap i n k = neighbor k i s ∧
      (if n + 2 < (k i).natAbs then (faceSwap i n k i).natAbs = n + 2
        else (faceSwap i n k i).natAbs = n + 3) ∧
      operator x k = block k i s (x (faceSwap i n k)) := by
  let s := decide (k i = (n : ℤ) + 3 ∨ k i = -(n : ℤ) - 2)
  have hz (j : Fin 3) (t : Bool) (hzero : x (neighbor k j t) = 0) :
      block k j t (x (neighbor k j t)) = 0 := by simp [hzero, block, project]
  have heq : operator x k = block k i s (x (neighbor k i s)) := by
    have ha : operator x k = x k + ∑ j, ∑ t, block k j t (x (neighbor k j t)) :=
      realization.action x k
    rw [ha, h k Iff.rfl, zero_add, Finset.sum_eq_single i, Finset.sum_eq_single s]
    · intro t _ ht
      apply hz _ _ (h _ ?_)
      cases t <;> simp [s, sign, neighbor] at ht ⊢ <;> omega
    · simp
    · intro j _ hj
      exact Finset.sum_eq_zero fun t _ => hz _ _ (h _ (by simp [neighbor, Ne.symm hj]))
    · simp
  have hc : ¬ (n + 2 < (neighbor k i s i).natAbs ↔ n + 2 < (k i).natAbs) :=
    fun hsame => hne (heq.trans (hz _ _ (h _ hsame)))
  have hswap : faceSwap i n k = neighbor k i s := by
    change (if _ then _ else if _ then _ else _) = _
    unfold s at *
    split_ifs with h₁ h₂
    · simp [h₁]
    · simp [h₁]
    · simp [h₁, neighbor, sign] at hc
      omega
  refine ⟨s, hswap, ?_, hswap.symm ▸ heq⟩
  rw [hswap]
  revert hc
  cases s <;> simp [neighbor, sign] <;> intro hc <;> split <;> omega

private theorem shellMass (z : Lattice) : HasSum (fun k => ‖z k‖ ^ 2) (‖z‖ ^ 2) :=
  realization.parseval z

private theorem norm_faceSwap (i : Fin 3) (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (x y : Lattice)
    (h : ∀ k, a * ‖x k‖ ≤ 3 / 2 * ‖y (faceSwap i n k)‖) :
    a * ‖x‖ ≤ 3 / 2 * ‖y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow]
  refine hasSum_le ?_ ((shellMass x).mul_left (a ^ 2))
    (((faceSwap i n).hasSum_iff.mpr (shellMass y)).mul_left ((3 / 2) ^ 2))
  intro k
  simp only [Function.comp_apply, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (h k) 2

theorem slab_reverse_support (i : Fin 3) (n : ℕ) (x : Lattice) :
    slab i (n + 1) (operator (slab i (n + 2) x)) = operator (slab i (n + 2) x) := by
  apply lp.ext
  funext k
  rw [slab_apply]
  split
  · rfl
  · rename_i hk
    symm
    by_contra hne
    obtain ⟨s, he, hb, _⟩ := crossing i n (slab i (n + 2) x) k
      (fun l hl => by rw [slab_apply, if_neg (by omega)]) hne
    rw [if_neg (by omega), he] at hb
    cases s <;> simp [neighbor, sign] at hb <;> omega

theorem slab_reverse (i : Fin 3) (n : ℕ) (x : Lattice) :
    ((n : ℝ) + 2) * ‖operator (slab i (n + 2) x) - slab i (n + 2) (operator (slab i (n + 2) x))‖ ≤
      3 / 2 * ‖slab i (n + 2) x‖ := by
  refine norm_faceSwap i n (by positivity) _ _ ?_
  intro k
  rw [lp.coeFn_sub, Pi.sub_apply, slab_apply]
  split
  · rw [sub_self, norm_zero, mul_zero]
    positivity
  · rename_i hk
    rw [sub_zero]
    by_cases hne : operator (slab i (n + 2) x) k = 0
    · rw [hne, norm_zero, mul_zero]
      positivity
    obtain ⟨s, he, hb, hrow⟩ := crossing i n (slab i (n + 2) x) k
      (fun l hl => by rw [slab_apply, if_neg (by omega)]) hne
    rw [if_neg hk, he] at hb
    rw [hrow, show (n : ℝ) + 2 = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
    exact block_face i (n + 1) k s _ (by omega)

/-- Crossing toward the exterior charges only the last occupied layer. -/
theorem slab_cross_sq (i : Fin 3) (n : ℕ) (x : Lattice) :
    ((n : ℝ) + 1) ^ 2 * ‖slab i (n + 2) (operator (x - slab i (n + 2) x))‖ ^ 2 ≤
      (3 / 2 : ℝ) ^ 2 * (‖slab i (n + 1) x‖ ^ 2 - ‖slab i (n + 2) x‖ ^ 2) := by
  rw [← slab_diff_sq, ← mul_pow, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  refine norm_faceSwap i n (by positivity) _ _ ?_
  intro k
  rw [slab_apply]
  split
  · rename_i hk
    by_cases hne : operator (x - slab i (n + 2) x) k = 0
    · rw [hne, norm_zero, mul_zero]
      positivity
    obtain ⟨s, he, hb, hrow⟩ := crossing i n (x - slab i (n + 2) x) k
      (fun l hl => by rw [lp.coeFn_sub, Pi.sub_apply, slab_apply, if_pos (hl.mpr hk), sub_self]) hne
    rw [if_pos hk] at hb
    rw [hrow, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sub, Pi.sub_apply,
      slab_apply i (n + 1), if_pos (by omega)]
    exact block_face i n k s _ (by rw [← he, hb])
  · rw [norm_zero, mul_zero]
    positivity

/-- Orthogonality of the forcing to the exterior solution suffices. Keeping the
lost layer in the energy identity yields strict contraction at every radius. -/
theorem slab_step_sq (i : Fin 3) (n : ℕ) (x : Lattice)
    (h : ⟪operator x, slab i (n + 2) x⟫_ℝ = 0) :
    (1 + ((817 / 2500 : ℝ) * (n + 1)) ^ 2) * ‖slab i (n + 2) x‖ ^ 2 ≤
      ‖slab i (n + 1) x‖ ^ 2 := by
  let S := slab i (n + 2)
  have bound : (4902 / 10000 : ℝ) * ‖S x‖ ≤ ‖S (operator (x - S x))‖ := by
    by_cases hx : S x = 0
    · rw [hx, norm_zero, mul_zero]
      positivity
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
    rw [mul_assoc, ← sq]
    refine (floor _).trans ?_
    have hb := abs_real_inner_le_norm (S (operator (x - S x))) (S x)
    unfold S at *
    rw [slab_inner, slab_idem, map_sub, inner_sub_left, h, zero_sub, abs_neg] at hb
    rw [map_sub operator]
    exact (le_abs_self _).trans hb
  have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) bound 2)
    (sq_nonneg ((n : ℝ) + 1))
  unfold S at hsq
  linarith only [hsq.trans (slab_cross_sq i n x)]

theorem slab_step (i : Fin 3) (n : ℕ) (x : Lattice)
    (h : ∀ k : Wave, n + 2 < (k i).natAbs → operator x k = 0) :
    (4902 / 10000 : ℝ) * (n + 1) * ‖slab i (n + 2) x‖ ≤ 3 / 2 * ‖slab i (n + 1) x‖ := by
  have hz : slab i (n + 2) (operator x) = 0 := by
    apply lp.ext
    funext k
    rw [slab_apply]
    split
    · exact h k (by assumption)
    · rfl
  apply le_of_sq_le_sq _ (by positivity)
  have hs := slab_step_sq i n x (by rw [← slab_inner, hz, inner_zero_left])
  linarith only [hs, sq_nonneg ‖slab i (n + 2) x‖]

theorem slab_factorial (i : Fin 3) (n m : ℕ) (x : Lattice)
    (h : ∀ k : Wave, n + 2 < (k i).natAbs → operator x k = 0) :
    ((n + m).factorial : ℝ) * ‖slab i (n + m + 1) x‖ ≤
      (2500 / 817 : ℝ) ^ m * n.factorial * ‖slab i (n + 1) x‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have step := slab_step i (n + m) x (fun k hk => h k (by omega))
    have hstep : (((n + m : ℕ) : ℝ) + 1) * ‖slab i (n + m + 2) x‖ ≤
        2500 / 817 * ‖slab i (n + m + 1) x‖ := by linarith only [step]
    rw [← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    linarith only [mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg (α := ℝ) (n + m).factorial),
      ih]

/-- Project onto all modes outside the closed cube of radius `n`. -/
def exterior (n : ℕ) := cut fun k => ∃ i, n < (k i).natAbs

theorem exterior_apply (n : ℕ) (x : Lattice) (k : Wave) :
    exterior n x k = if ∃ i, n < (k i).natAbs then x k else 0 := rfl

theorem slab_le_exterior (i : Fin 3) (n : ℕ) (x : Lattice) :
    ‖slab i n x‖ ≤ ‖exterior n x‖ := by
  refine lp.norm_mono (by norm_num) fun k => ?_
  rw [slab_apply, exterior_apply]
  split
  · rename_i hi
    rw [if_pos ⟨i, hi⟩]
  · rw [norm_zero]
    positivity

theorem exterior_le_slabs (n : ℕ) (x : Lattice) :
    ‖exterior n x‖ ^ 2 ≤ ∑ i, ‖slab i n x‖ ^ 2 := by
  refine hasSum_le ?_ (shellMass _) (hasSum_sum fun i _ => shellMass (slab i n x))
  intro k
  rw [exterior_apply]
  split
  · rename_i hk
    obtain ⟨i, hi⟩ := hk
    apply le_trans _ (Finset.single_le_sum
      (f := fun j => ‖slab j n x k‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    rw [slab_apply, if_pos hi]
  · rw [norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Sum over the three axes once, after iteration. Intersections of faces
therefore cost a single factor of `√3`, independent of the depth. -/
theorem exterior_factorial (n m : ℕ) (x : Lattice)
    (h : ∀ k : Wave, (∃ i, n + 2 < (k i).natAbs) → operator x k = 0) :
    ((n + m).factorial : ℝ) * ‖exterior (n + m + 1) x‖ ≤
      Real.sqrt 3 * ((2500 / 817 : ℝ) ^ m * n.factorial * ‖exterior (n + 1) x‖) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  apply le_trans (mul_le_mul_of_nonneg_left (exterior_le_slabs _ _) (sq_nonneg _))
  rw [Finset.mul_sum]
  have bound (i : Fin 3) := (slab_factorial i n m x (fun k hk => h k ⟨i, hk⟩)).trans
    (mul_le_mul_of_nonneg_left (slab_le_exterior i (n + 1) x) (by positivity))
  refine le_trans (Finset.sum_le_card_nsmul _ _
    (((2500 / 817 : ℝ) ^ m * n.factorial * ‖exterior (n + 1) x‖) ^ 2) (fun i _ => ?_)) ?_
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (bound i) 2
  · simp [nsmul_eq_mul]

end

end Navier.CyclicTail.Lattice

/-- info: 'Navier.CyclicTail.Lattice.slab_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.slab_reverse

/-- info: 'Navier.CyclicTail.Lattice.slab_reverse_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.slab_reverse_support

/-- info: 'Navier.CyclicTail.Lattice.slab_cross_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.slab_cross_sq

/-- info: 'Navier.CyclicTail.Lattice.slab_step_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.slab_step_sq

/-- info: 'Navier.CyclicTail.Lattice.slab_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.slab_step

/-- info: 'Navier.CyclicTail.Lattice.slab_factorial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.slab_factorial

/-- info: 'Navier.CyclicTail.Lattice.exterior_factorial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.exterior_factorial
