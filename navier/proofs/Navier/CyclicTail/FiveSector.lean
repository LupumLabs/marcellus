import Navier.CyclicTail.FiveSectorEntry

/-! Positive octant matrices give the full corrected cube-five inequality. -/

namespace Navier.CyclicTail.Lattice.Five

open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

private def cube : Finset Wave :=
  Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-5 : ℤ) 5)

private theorem mem_cube (k : Wave) : k ∈ cube ↔ ¬outsideCube 5 k := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc, outsideCube, not_exists]
  exact forall_congr' fun i => by omega

private theorem finite_keys (σ : Sector) :
    ∃ S : Finset Key, ∀ u, u ∈ S ↔ valid σ u := by
  classical
  refine ⟨(cube ×ˢ Finset.univ).filter (valid σ), fun u => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_product, mem_cube, Finset.mem_univ, and_true]
  exact ⟨And.right, fun h => ⟨h.1.2.2, h⟩⟩

def keys (σ : Sector) : Finset Key := (finite_keys σ).choose

theorem mem_keys (σ : Sector) (u : Key) : u ∈ keys σ ↔ valid σ u :=
  (finite_keys σ).choose_spec u

def combine (σ : Sector) (x : Key → ℝ) :=
  ∑ i ∈ keys σ, x i • column σ i

def covered : Submodule ℝ Lattice where
  carrier := {u | ∃ x : Sector → Key → ℝ, u = ∑ σ, combine σ (x σ)}
  zero_mem' := ⟨fun _ _ => 0, by simp [combine]⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨fun σ i => x σ i + y σ i, by simp only [combine, add_smul, Finset.sum_add_distrib]⟩
  smul_mem' := by
    rintro a _ ⟨x, rfl⟩
    exact ⟨fun σ i => a * x σ i, by simp only [combine, Finset.smul_sum, smul_smul]⟩

private theorem column_mem (σ : Sector) {u : Key} (hu : inCore u.1) :
    column σ u ∈ covered := by
  classical
  by_cases hv : valid σ u
  · refine ⟨fun τ v => if τ = σ ∧ v = u then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single σ]
    · simp [combine, ite_smul, (mem_keys σ u).mpr hv]
    · intro τ _ hn
      simp [combine, hn]
    · simp
  · rw [column_zero hu hv]
    exact covered.zero_mem

private theorem signed_mem (d : Sector) {u : Key} (hu : inCore u.1) :
    impulse (reflect d u) ∈ covered := by
  have ht : twist d u ≠ 0 := by
    intro he
    have := twist_sq d u
    simp [he] at this
  have hm : (mult u.1 : ℝ) ≠ 0 := by exact_mod_cast (mult_pos u.1).ne'
  rw [← covered.smul_mem_iff (mul_ne_zero hm ht), ← column_inversion]
  exact covered.sum_mem fun σ _ => covered.smul_mem _ (column_mem σ hu)

private theorem impulse_mem (k : Wave) (a : Fin 3) (ht : tail k) (hk : ¬outsideCube 5 k) :
    impulse (k, a) ∈ covered := by
  let u : Key := (fun i => |k i|, a)
  let d : Sector := fun i => decide (0 ≤ k i)
  have he : reflect d u = (k, a) := by
    refine Prod.ext (funext fun i => ?_) (by simp [reflect, moved, u])
    rw [reflect_coord]
    change sign (d i) * |k i| = k i
    by_cases hi : 0 ≤ k i
    · simp [d, hi, sign, abs_of_nonneg]
    · simp [d, hi, sign, abs_of_neg (lt_of_not_ge hi)]
  have h (N : ℕ) : outsideCube N u.1 ↔ outsideCube N k := by
    have hh : outsideCube N (reflect d u).1 ↔ outsideCube N u.1 :=
      outside_mode 0 d N u.1
    rw [he] at hh
    exact hh.symm
  rw [← he]
  exact signed_mem d ⟨fun i => abs_nonneg _, (h 2).mpr ht, mt (h 5).mp hk⟩

private theorem euclidean_sum (x : Vec) :
    (∑ a, x a • EuclideanSpace.single a (1 : ℝ)) = x := by
  apply ext_inner_right ℝ
  intro y
  rw [sum_inner, PiLp.inner_apply x y]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [real_inner_smul_left, EuclideanSpace.inner_single_left, mul_comm]

theorem retained_mem (u : Lattice) (hu : exterior 5 u = 0) :
    exterior 2 u ∈ covered := by
  have h : exterior 2 u = ∑ k ∈ cube.filter tail, ∑ a, u k a • impulse (k, a) := by
    refine lp.ext (funext fun k => ?_)
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, impulse]
    have off (m : Wave) (hne : k ≠ m) :
        (∑ a, u m a • (lp.single 2 m (EuclideanSpace.single a 1) : Lattice) k) = 0 :=
      Finset.sum_eq_zero fun a _ => by
        rw [lp.single_apply_ne _ _ _ hne, smul_zero]
    rw [exterior_apply]
    by_cases ht : tail k
    case neg =>
      refine (if_neg ht).trans (Finset.sum_eq_zero fun m hm => off m ?_).symm
      exact fun he => ht (he.symm ▸ (Finset.mem_filter.mp hm).2)
    refine (if_pos ht).trans ?_
    rw [Finset.sum_eq_single k]
    · simp only [lp.single_apply_self, euclidean_sum]
    · exact fun m _ hm => off m (Ne.symm hm)
    · intro hk
      simp only [lp.single_apply_self, euclidean_sum]
      have ho : outsideCube 5 k := by
        by_contra hn
        exact hk (Finset.mem_filter.mpr ⟨(mem_cube k).mpr hn, ht⟩)
      have he := congrArg (fun x : Lattice => x k) hu
      change exterior 5 u k = 0 at he
      rw [exterior_apply] at he
      exact (if_pos ho).symm.trans he
  rw [h]
  refine covered.sum_mem fun k hk => covered.sum_mem fun a _ =>
    covered.smul_mem _ (impulse_mem k a (Finset.mem_filter.mp hk).2 ?_)
  exact (mem_cube k).mp (Finset.mem_filter.mp hk).1

private theorem combine_entry (σ τ : Sector) (x y : Key → ℝ) :
    Direct.entry 5 q t (combine σ x) (combine τ y) =
      ∑ i ∈ keys σ, ∑ j ∈ keys τ,
        Direct.entry 5 q t (column σ i) (column τ j) * x i * y j := by
  unfold combine
  rw [entry_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [entry_sum_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [entry_scale]
  ring

private theorem covered_nonneg (h : ∀ σ, representative σ → Positive σ)
    {u : Lattice} (hu : u ∈ covered) : 0 ≤ Direct.entry 5 q t u u := by
  obtain ⟨x, rfl⟩ := hu
  rw [entry_sum]
  refine Finset.sum_nonneg fun σ _ => ?_
  rw [entry_sum_right, Finset.sum_eq_single σ]
  · rw [combine_entry]
    have hs : ∀ i ∈ keys σ, valid σ i := fun i => (mem_keys σ i).mp
    refine (positive_all h σ _ hs (x σ)).trans_eq ?_
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [entry_column (hs i hi) (hs j hj)]
  · intro τ _ hτ
    simp only [combine_entry, entry_orth (Ne.symm hτ), zero_mul, Finset.sum_const_zero]
  · simp

/-- The four finite tests control all real polarizations in the full cube. -/
theorem core (h : ∀ σ, representative σ → Positive σ) (u : Lattice)
    (hu : exterior 5 u = 0) :
    ⟪symDrift u, u⟫_ℝ + ‖exterior 5 (symDrift u)‖ ^ 2 / (q - t) ≤ q * ‖u‖ ^ 2 := by
  have he : 0 ≤ Direct.entry 5 q t u u :=
    (covered_nonneg h (retained_mem u hu)).trans (Direct.retained_le (by norm_num [q]) u)
  rw [Direct.entry, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
  linarith only [he]

end
end Navier.CyclicTail.Lattice.Five

/-- info: 'Navier.CyclicTail.Lattice.Five.core' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Five.core
