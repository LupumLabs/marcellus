import Navier.CyclicTail.FiveInvariant

/-! Orthogonality, orbit mass and support of the signed columns. -/

namespace Navier.CyclicTail.Lattice.Five

open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

private def innerForm : SignedForm where
  form x y := ⟪x, y⟫_ℝ
  scale a c u v := by rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  sum_left S f v := sum_inner S f v
  sum_right S f v := inner_sum S f v
  invariant r e := carried_inner r e

private theorem inner_kernel (u v : Key) :
    innerForm.kernel u v = if v = u then 1 else 0 := by
  obtain ⟨k, i⟩ := u
  obtain ⟨l, j⟩ := v
  change ⟪impulse (k, i), impulse (l, j)⟫_ℝ = _
  rw [impulse, impulse, lp.inner_single_left]
  by_cases h : k = l
  · subst l
    simp [EuclideanSpace.inner_single_left, PiLp.single_apply, eq_comm]
  · rw [lp.single_apply_ne _ _ _ h, inner_zero_right]
    simp [Ne.symm h]

private theorem core_unique {u v : Key} (hu : inCore u.1) (hv : inCore v.1)
    {e : Sector} (h : reflect e v = u) : u = v := by
  refine Prod.ext (funext fun i => ?_) ?_
  · have hi := congrFun (congrArg Prod.fst h) i
    rw [reflect_coord] at hi
    have := hu.1 i
    have := hv.1 i
    cases he : e i <;> simp [he, sign] at hi <;> omega
  · simpa [reflect, moved] using (congrArg Prod.snd h).symm

/-- Valid columns are orthogonal and their squared norms count distinct sites. -/
theorem column_inner {σ τ : Sector} {u v : Key} (hu : valid σ u) (hv : valid τ v) :
    ⟪column σ u, column τ v⟫_ℝ = if σ = τ ∧ u = v then (mult u.1 : ℝ) else 0 := by
  rw [show ⟪column σ u, column τ v⟫_ℝ = _ from innerForm.column_form σ τ u v]
  by_cases hs : σ = τ
  · subst τ
    simp only [if_true, true_and, SignedForm.entry, inner_kernel]
    by_cases h : u = v
    · subst v
      have term (e : Sector) :
          amp σ e u * (if reflect e u = u then (1 : ℝ) else 0) =
            if reflect e u = u then 1 else 0 := by
        split
        · rename_i he
          rw [amp_fixed hu he, one_mul]
        · rw [mul_zero]
      simp only [term, if_true]
      linarith only [congrArg (fun z : ℝ => (mult u.1 : ℝ) * z) (fixed_count u)]
    · have ne (e : Sector) : reflect e v ≠ u := fun he => h (core_unique hu.1 hv.1 he)
      simp [h, ne]
  · simp [hs]

private theorem column_support {σ : Sector} {u : Key} {k : Wave} (h : column σ u k ≠ 0) :
    ∃ e : Sector, k = (reflect e u).1 := by
  by_contra off
  apply h
  simp only [column, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sum, Finset.sum_apply, impulse]
  rw [Finset.sum_eq_zero, smul_zero]
  intro e _
  rw [lp.single_apply_ne _ _ _ (show k ≠ (reflect e u).1 from fun he => off ⟨e, he⟩),
    smul_zero]

theorem column_out (σ : Sector) (u : Key) (R : ℕ) :
    exterior R (column σ u) = if outsideCube R u.1 then column σ u else 0 := by
  refine lp.ext (funext fun k => ?_)
  rw [exterior_apply]
  by_cases hk : column σ u k = 0
  · split_ifs <;> simp [hk]
  obtain ⟨e, rfl⟩ := column_support hk
  have he : outsideCube R (reflect e u).1 ↔ outsideCube R u.1 := outside_mode 0 e R u.1
  unfold outsideCube at he ⊢
  simp only [he]
  split <;> rfl

private theorem color_reflect (e : Sector) (u : Key) :
    color (reflect e u).1 = color u.1 := by
  have h (i : Fin 3) : (reflect e u).1 i ≡ u.1 i [ZMOD 2] := by
    rw [reflect_coord]
    cases e i <;> simp [sign, Int.ModEq]
  have eq : (∑ i, (reflect e u).1 i) % 2 = (∑ i, u.1 i) % 2 := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    exact ((h 0).add (h 1)).add (h 2)
  rw [color, color, eq]

theorem checker_column (σ : Sector) (u : Key) :
    checker (column σ u) = color u.1 • column σ u := by
  refine lp.ext (funext fun k => ?_)
  rw [checker_apply, lp.coeFn_smul, Pi.smul_apply]
  by_cases hk : column σ u k = 0
  · simp [hk]
  obtain ⟨e, rfl⟩ := column_support hk
  rw [color_reflect]

end
end Navier.CyclicTail.Lattice.Five

/-- info: 'Navier.CyclicTail.Lattice.Five.column_inner' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Five.column_inner

/-- info: 'Navier.CyclicTail.Lattice.Five.column_out' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Five.column_out

/-- info: 'Navier.CyclicTail.Lattice.Five.checker_column' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Five.checker_column
