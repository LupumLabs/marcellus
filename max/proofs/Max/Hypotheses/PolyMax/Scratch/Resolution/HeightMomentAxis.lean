import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatCost

/-! # Reduction to one list of moments

If two transverse coordinates contract the moment norm by a factor
of 1/2, every mixed moment has the same bound. On more than m points,
a nonzero measure can kill the first m powers of the axial coordinate.
Only the higher axial powers can then determine the norm.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentAxis

open BranchFlatMoment BranchFlatCost Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v : ι → Space} {M : ℝ} {m : ℕ} {j : Fin 3}

def Fit (v : ι → Space) (j : Fin 3) : Prop :=
  ∀ k, k ≠ j → Cost v (fun i => v i k) (1/2)

theorem annihilator (v : ι → Space) (j : Fin 3) (many : m < Fintype.card ι) :
    ∃ u : ι → ℝ, u ≠ 0 ∧ ∀ l < m, ∑ i, u i * v i j ^ l = 0 := by
  let T : (ι → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun u l => ∑ i, u i * v i j ^ (l:ℕ)
      map_add' := by intro a b; ext l; simp [add_mul,sum_add_distrib]
      map_smul' := by intro a b; ext l; simp [mul_sum,mul_assoc] }
  have ne : LinearMap.ker T ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa only [Module.finrank_pi,Fintype.card_fin] using many
  obtain ⟨u,h,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  exact ⟨u,nz,fun l hl => congrFun (LinearMap.mem_ker.mp h) ⟨l,hl⟩⟩

theorem mixed (fit : Fit v j) {u : ι → ℝ} (hm : 0 ≤ M) (pr : Profile v u M)
    (b : Index) (other : ∃ k, k ≠ j ∧ b k ≠ 0) : |moment v u b| ≤ M/2 := by
  obtain ⟨k,ne,nz⟩ := other
  let r := b - Pi.single k 1
  have eq : b = Pi.single k 1 + r := by
    ext l
    by_cases e : l = k
    · subst l
      simp [r,Nat.add_sub_of_le (Nat.one_le_iff_ne_zero.mpr nz)]
    simp [r,Pi.single_eq_of_ne e]
  rw [eq]
  simpa only [moment,mon_add,mon_single,pow_one,mul_assoc,one_div,inv_mul_eq_div]
    using (fit k ne).control hm pr r

theorem pure (b : Index) (ax : ¬ ∃ k, k ≠ j ∧ b k ≠ 0) (x : Space) :
    mon b x = x j ^ b j := by
  have eq : b = Pi.single j (b j) := by
    ext k
    by_cases e : k = j
    · simp [e]
    rw [Pi.single_eq_of_ne e]
    exact not_not.mp fun ne => ax ⟨k,e,ne⟩
  exact (congrArg (fun d => mon d x) eq).trans (mon_single ..)

theorem rank (inj : Function.Injective v) (box : UnitBox v) (fit : Fit v j)
    (tail : ∀ (u : ι → ℝ) (M : ℝ), 0 ≤ M → Profile v u M →
      ∑ i, |v i j|^m * |u i| ≤ M/2) : Fintype.card ι ≤ m := by
  by_contra! many
  obtain ⟨u,nz,kill⟩ := annihilator v j many
  let S := Set.range fun d => |moment v u d|
  have bd : BddAbove S := ⟨_,Set.forall_mem_range.mpr (bounded box u)⟩
  let M := sSup S
  have all : Profile v u M := fun d => le_csSup bd (Set.mem_range_self d)
  have mp : 0 < M := by
    by_contra! no
    exact nz (separate inj (fun d => abs_nonpos_iff.mp ((all d).trans no)))
  suffices M ≤ M/2 by linarith
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨b,rfl⟩
  by_cases other : ∃ k, k ≠ j ∧ b k ≠ 0
  · exact mixed fit mp.le all b other
  simp only [moment, pure b other]
  rcases lt_or_ge (b j) m with h|h
  · rw [kill _ h,abs_zero]
    positivity
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (tail u M mp.le all))
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (abs_nonneg _) (box i j) h)
    (abs_nonneg _)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentAxis
