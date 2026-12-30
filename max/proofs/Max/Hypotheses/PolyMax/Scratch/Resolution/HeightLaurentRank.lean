import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentCost
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentAxis

/-! # A rank bound across a Laurent interval

The first coordinate w and the extra generator z satisfy wz = constant.
If both other coordinates are contracting multipliers, the only
surviving moments are two univariate lists, with no spacing hypothesis.
The elementary count 2m leaves one redundant copy of the constant.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentRank

open BranchFlatMoment HeightLaurentCost HeightMomentAxis Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v : ι → Space} {z u : ι → ℝ} {κ M : ℝ} {m : ℕ}

def Fit (v : ι → Space) (z : ι → ℝ) :=
  ∀ j, j ≠ 0 → Multiplier v z (fun i => v i j) (1/2)

def Kill (v : ι → Space) (z u : ι → ℝ) (m : ℕ) :=
  ∀ k < m, (∑ i, u i * v i 0 ^ k) = 0 ∧ (∑ i, u i * z i ^ k) = 0

theorem annihilator (v : ι → Space) (z : ι → ℝ) (many : 2*m < Fintype.card ι) :
    ∃ u : ι → ℝ, u ≠ 0 ∧ Kill v z u m := by
  let b (j : Bool × Fin m) (i : ι) := (if j.1 then v i 0 else z i)^j.2.val
  let T : (ι → ℝ) →ₗ[ℝ] (Bool × Fin m → ℝ) :=
    { toFun := fun u j => ∑ i, u i * b j i
      map_add' := by intro a c; ext j; simp [add_mul,sum_add_distrib]
      map_smul' := by intro a c; ext j; simp [mul_sum,mul_assoc] }
  have ne : LinearMap.ker T ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa only [Module.finrank_pi,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] using many
  obtain ⟨u,h,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have eq := LinearMap.mem_ker.mp h
  exact ⟨u,nz,fun k hk => ⟨congrFun eq (true,⟨k,hk⟩),congrFun eq (false,⟨k,hk⟩)⟩⟩

theorem both (rel : ∀ i, z i * v i 0 = κ) (kill : Kill v z u m)
    {k l : ℕ} (ks : k < m) (ls : l < m) :
    (∑ i, u i * z i ^ k * v i 0 ^ l) = 0 := by
  rcases le_total k l with h|h
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
    have eq := (kill r (by omega)).1
    rw [← mul_zero (κ^k),← eq,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← rel i,mul_pow,pow_add]
    ring
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  have eq := (kill r (by omega)).2
  rw [← mul_zero (κ^l),← eq,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← rel i,mul_pow,pow_add]
  ring

theorem mixed (fit : Fit v z) (hm : 0 ≤ M) (test : Test v z u M)
    (k : ℕ) (b : Index) (other : ∃ j, j ≠ 0 ∧ b j ≠ 0) :
    |moment v (fun i => u i * z i ^ k) b| ≤ M/2 := by
  obtain ⟨j,ne,nz⟩ := other
  let r := b - Pi.single j 1
  have eq : b = Pi.single j 1 + r := by
    ext l
    by_cases e : l = j
    · subst l
      simp [r,Nat.add_sub_of_le (Nat.one_le_iff_ne_zero.mpr nz)]
    simp [r,Pi.single_eq_of_ne e]
  have le := (fit j ne).control hm test k r
  rw [eq,← inv_mul_eq_div]
  simpa only [moment,mon_add,mon_single,pow_one,mul_assoc,one_div,mul_left_comm (z _ ^ k)]
    using le

theorem rank (inj : Function.Injective v) (box : UnitBox v) (small : ∀ i, |z i| ≤ 1)
    (rel : ∀ i, z i * v i 0 = κ) (fit : Fit v z)
    (tail : ∀ (u : ι → ℝ) (M : ℝ), 0 ≤ M → Test v z u M →
      ∑ i, (max |z i| |v i 0|)^m * |u i| ≤ M/2) : Fintype.card ι ≤ 2*m := by
  by_contra! many
  obtain ⟨u,nz,kill⟩ := annihilator v z many
  let S := Set.range fun d : ℕ × Index => |moment v (fun i => u i * z i^d.1) d.2|
  have bd : BddAbove S := ⟨_,Set.forall_mem_range.mpr
    (fun d => HeightLaurentCost.bounded box small u d.1 d.2)⟩
  let M := sSup S
  have all : Test v z u M := fun k d => le_csSup bd (Set.mem_range_self (k,d))
  have mp : 0 < M := by
    by_contra! no
    exact nz (separate inj (fun d => abs_nonpos_iff.mp ((all.base d).trans no)))
  suffices M ≤ M/2 by linarith
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨⟨k,b⟩,rfl⟩
  by_cases other : ∃ j, j ≠ 0 ∧ b j ≠ 0
  · exact mixed fit mp.le all k b other
  change |moment v (fun i => u i * z i ^ k) b| ≤ _
  simp only [moment,HeightMomentAxis.pure b other]
  by_cases low : k < m ∧ b 0 < m
  · rw [both rel kill low.1 low.2,abs_zero]
    positivity
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (tail u M mp.le all))
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_mul,abs_pow,abs_pow,mul_assoc,mul_comm |u i|]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hi : max |z i| |v i 0| ≤ 1 := max_le (small i) (box i 0)
  have pos := (abs_nonneg (z i)).trans (le_max_left _ |v i 0|)
  refine le_trans ?_ (pow_le_pow_of_le_one pos hi (show m ≤ k+b 0 by omega))
  rw [pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le_max_left ..) _)
    (pow_le_pow_left₀ (abs_nonneg _) (le_max_right ..) _) (by positivity) (by positivity)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentRank
