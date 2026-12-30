import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetShellLine

/-! # A physical count from projected shell masses alone

The number of roots along the axis is at most 2s−1 for s nonzero
signed masses. This needs no transverse balance. With balance, the
same bound holds in the full chart ball. If s is zero and the chart
is balanced, the entire straight axis consists of equilibria instead.
Neither conclusion uses a lower determinant bound.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetShellCount

open Electrostatics Finset BranchJetShell BranchJetShellLine BranchChart BranchChartLine

set_option autoImplicit false
noncomputable section

variable {n L M : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x e : Space}

theorem double (T : Finset ℝ) :
    T.card ≤ 2 * (T.image fun t => t^2).card := by
  let U := T.image fun t => t^2
  let A := U.image Real.sqrt
  let B := U.image fun s => -Real.sqrt s
  have sub : T ⊆ A ∪ B := by
    intro t ht
    have sq : t^2 ∈ U := mem_image_of_mem _ ht
    rw [mem_union]
    rcases le_total 0 t with pos|neg
    · exact Or.inl (mem_image.mpr ⟨_,sq,Real.sqrt_sq pos⟩)
    exact Or.inr (mem_image.mpr ⟨_,sq,by rw [Real.sqrt_sq_eq_abs,abs_of_nonpos neg,neg_neg]⟩)
  exact (card_le_card sub).trans ((card_union_le A B).trans
    ((Nat.add_le_add card_image_le card_image_le).trans (by rw [two_mul])))

theorem profile_count {I T : Finset ℝ} {c : ℝ → ℝ}
    (nn : ∀ a ∈ I, 0 ≤ a) (live : ∃ a ∈ I, c a ≠ 0)
    (zero : ∀ t ∈ T, ∑ a ∈ I, c a * PowerKernel.value (3/2) a (t^2) = 0) :
    (T.image fun t => t^2).card < I.card := by
  apply PowerKernel.count (a := id) Function.injective_id
    (by norm_num : (0:ℝ) < 3/2) _ _ live
  · intro s hs a ha
    obtain ⟨t,_,rfl⟩ := mem_image.mp hs
    have := nn a ha
    change 0 < 1+a*t^2
    positivity
  intro s hs
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
  exact zero t ht

theorem scalar_count (live : (support p q x).Nonempty)
    {T : Finset ℝ} (zero : ∀ t ∈ T, scalar p q x t = 0) :
    T.card < 2 * (support p q x).card := by
  obtain ⟨a,ha⟩ := live
  have hit := profile_count (T := T.erase 0) (I := support p q x) (c := mass p q x)
    (fun _ h => nonneg h) ⟨a,ha,(mem_filter.mp ha).2⟩ (by
      intro t ht
      obtain ⟨ne,mem⟩ := mem_erase.mp ht
      exact (mul_eq_zero.mp (zero t mem)).resolve_left ne)
  have cap := double (T.erase 0)
  have extra : T.card ≤ (T.erase 0).card + 1 := by
    by_cases h : (0:ℝ) ∈ T
    · exact (card_erase_add_one h).ge
    rw [erase_eq_of_notMem h]
    omega
  omega

theorem axis_count (off : ∀ i, x ≠ p i) (unit : ‖e‖ = 1) (plane : Planar p x e)
    (live : (support p q x).Nonempty) {T : Finset ℝ}
    (roots : ∀ t ∈ T, Equilibrium p q (x+t • e)) : T.card < 2 * (support p q x).card := by
  apply scalar_count live
  intro t ht
  rw [← projection off unit plane,(roots t ht).2,inner_zero_right]

theorem whole_axis (off : ∀ i, x ≠ p i) (unit : ‖e‖ = 1) (plane : Planar p x e)
    (balance : Balanced p q x) (zero : support p q x = ∅) (t : ℝ) :
    Equilibrium p q (x+t • e) := by
  refine ⟨away off unit plane t,?_⟩
  rw [BranchJetShellLine.axial off unit plane balance,scalar,zero,sum_empty,mul_zero,zero_smul]

theorem physical [NeZero n] (C : Param p q x e L M)
    (plane : Planar p x e) (balance : Balanced p q x) (live : (support p q x).Nonempty)
    {T : Finset Space} (roots : ∀ y ∈ T, Equilibrium p q y)
    (near : ∀ y ∈ T, dist x y ≤ radius p x M) :
    T.card < 2 * (support p q x).card := by
  have back (y) (hy : y ∈ T) := recovered C plane balance (roots y hy) (near y hy)
  have inj : Set.InjOn (height x e) (T:Set Space) := by
    intro y hy z hz eq
    exact (back y hy).trans ((congrArg (fun t : ℝ => x+t • e) eq).trans (back z hz).symm)
  rw [← card_image_of_injOn inj]
  apply axis_count C.root.1 C.axis.1 plane live
  intro t ht
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
  rw [← back y hy]
  exact roots y hy

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetShellCount
