import Max.Hypotheses.PolyMax.Annulus.Probe
import Max.Hypotheses.PolyMax.Discrete.Dilation

/-! # Finiteness of all real equilibria from a single marked maximum -/

namespace Max.Hypotheses.PolyMax.Annulus.Probe

open Filter Topology WeakCore Electrostatics ComplexDegree

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {o : Fin n} {M : ℝ}

private theorem finite_sample (scale : Scale p o M) (active : q o ≠ 0)
    (peak : ∀ i, |q i| ≤ |q o|) (s : Finset Space) (roots : ∀ x ∈ s, Equilibrium p q x) :
    s.card ≤ degree (n+10) := by
  classical
  have size : ∀ᶠ H : ℝ in atTop, ∀ i : s, ‖i.val‖ ≤ 2*H := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [eventually_ge_atTop ‖i.val‖] with H h
    linarith [norm_nonneg i.val]
  have far : ∀ᶠ H : ℝ in atTop, ∀ i j : s, i ≠ j → 1 ≤ 2*H*‖i.val-j.val‖ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : i = j
    · exact Eventually.of_forall fun _ h => (h e).elim
    have pos := norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.val_injective.ne e))
    filter_upwards [eventually_ge_atTop (1/‖i.val-j.val‖)] with H h ne
    have le := (div_le_iff₀ pos).mp h
    linarith
  obtain ⟨H,big,fit,apart⟩ := ((eventually_ge_atTop M).and (size.and far)).exists
  have enlarged : Scale p o H := ⟨scale.large.trans big,scale.size.trans big,
    fun j => (scale.sites j).trans big,scale.mark.mono big⟩
  let a := |q o|⁻¹ • q
  have pos := abs_pos.mpr active
  have mag (j) : |a j| = |q j| / |q o| := by simp [a,smul_eq_mul,div_eq_inv_mul]
  have anchor : |a o| = 1 := by rw [mag,div_self pos.ne']
  have bound (j) : |a j| ≤ 1 := (mag j).le.trans (div_le_one_of_le₀ (peak j) pos.le)
  rw [← Fintype.card_coe]
  refine separated enlarged anchor bound Subtype.val (fun j => ?_) apart
  have eq : field p a j.val = 0 := by
    simpa only [one_smul,one_pow,div_one,(roots _ j.property).2,smul_zero,a] using
      field_dilate p q j.val (a := 1) zero_lt_one |q o|⁻¹
  refine ⟨fit j,(roots _ j.property).1,?_⟩
  rw [eq,norm_zero]
  exact (radius_pos _ (pow_pos enlarged.pos _)).le

/-- No transversality or prior discreteness assumption is needed. The
scale can be enlarged separately for each finite sample. -/
theorem finite (scale : Scale p o M) (active : q o ≠ 0)
    (peak : ∀ i, |q i| ≤ |q o|) : {x | Equilibrium p q x}.Finite := by
  by_contra inf
  obtain ⟨s,sub,e⟩ := Set.Infinite.exists_subset_card_eq inf (degree (n+10)+1)
  exact Nat.not_succ_le_self _ (e.ge.trans
    (finite_sample scale active peak s (fun _ hx => sub hx)))

theorem all_isolated (scale : Scale p o M) (active : q o ≠ 0)
    (peak : ∀ i, |q i| ≤ |q o|) : {x | Equilibrium p q x} = isolatedLocus p q := by
  apply Set.Subset.antisymm _ (fun _ h => h.1)
  intro x hx
  have op := ((finite scale active peak).sdiff (t := {x})).isClosed.isOpen_compl
  refine ⟨hx,?_⟩
  filter_upwards [op.mem_nhds (show x ∈ ({y | Equilibrium p q y} \ {x})ᶜ by simp)]
    with y hy root using by_contra fun ne => hy ⟨root,ne⟩

end
end Max.Hypotheses.PolyMax.Annulus.Probe
