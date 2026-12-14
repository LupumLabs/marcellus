import Max.Hypotheses.Electrostatics.KelvinComplement
import Max.Hypotheses.Electrostatics.KelvinCover
import Max.Hypotheses.Electrostatics.KelvinIncidence

/-! # Every site has a partner in the augmented seven-site system

An unpaired coordinate would give a fourfold contact, all of whose
vanishing coordinates are unpaired. The resulting cover on eight
coordinates gives disjoint supports. The gradient forbids this for a
ratio which varies on either support.
-/

namespace Max.Hypotheses.Electrostatics

open SevenSystem
open Module (finrank)

set_option autoImplicit false

namespace SevenSystem

variable {ι α : Type*} [Fintype ι] {W : Submodule ℂ (ι → ℂ)} {a : ι → ℂ}
  {S : Set α} {f : α → ι → ℂ}

/-- Finite fibers of independent coordinate ratios prevent any
unpaired coordinate. The family need not contain all complex solutions. -/
theorem no_free_coordinate (size : Fintype.card ι = 8) (dim : finrank ℂ W = 3)
    (ha : ∀ k, a k ≠ 0) (support : ∀ w ∈ W, w ≠ 0 → 4 ≤ (Finset.univ.filter fun k => w k ≠ 0).card)
    (sol : ∀ x ∈ S, ∃ t, Solution W a t ∧ cube t = f x) (inf : S.Infinite)
    (fib : ∀ i, Free W i → ∀ j, j ≠ i → ∀ r : ℂ, {x | x ∈ S ∧ f x i / f x j = r}.Finite)
    (i : ι) : ¬Free W i := by
  classical
  intro free
  have small (D : Contact W W a) : (zeros D.s).card ≤ 4 := by
    have h := support _ D.cube_mem D.cube_ne
    have tot := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun k => D.s k = 0)
    rw [Finset.card_univ, size] at tot
    simp only [ne_eq, cube_zero] at h
    unfold zeros
    omega
  have atSite (j) (hj : Free W j) : ∃ A : Contact W W a, j ∈ zeros A.s ∧
      (∀ k, k ≠ j → Function.Injective (fun n => cube (A.t n) j / cube (A.t n) k)) := by
    obtain ⟨k, _, out⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({j} : Finset ι).card < Finset.univ.card by
        rw [Finset.card_singleton, Finset.card_univ, size]
        decide)
    exact avoiding_contact sol inf (fib j hj) (fun e => out (Finset.mem_singleton.mpr e))
  have cover (j) (hj : Free W j) :
      ∃ u ∈ W, u ≠ 0 ∧ j ∈ zeros u ∧ (zeros u).card = 4 ∧ ∀ k ∈ zeros u, Free W k := by
    obtain ⟨A, h, inj⟩ := atSite j hj
    have eq : zeros (cube A.s) = zeros A.s := by ext; simp
    refine ⟨_, A.cube_mem, A.cube_ne, eq.symm ▸ h, ?_, ?_⟩
    · rw [eq]
      exact le_antisymm (small A) (A.four_zeros dim ha hj h inj)
    rw [eq]
    exact fun _ hk => A.free_zeros dim ha support hj h inj (small A) hk
  obtain ⟨A, _, inj⟩ := atSite i free
  obtain ⟨u, hu, nu, ui, card, all⟩ := cover i free
  have active (j) : cube (A.t 0) j ≠ 0 := pow_ne_zero _ ((A.sol 0).ne j)
  obtain ⟨v, hv, nv, disj⟩ := complementary_test size dim (A.sol 0).mem active cover hu card all
  let B := Finset.univ.filter fun j => v j ≠ 0
  have eq : B = zeros u := by
    apply Finset.eq_of_subset_of_card_le
    · exact fun k hk => mem_zeros.mpr (disj k (Finset.mem_filter.mp hk).2)
    rw [card]
    exact support v hv nv
  have vi : v i ≠ 0 := (Finset.mem_filter.mp (show i ∈ B by rw [eq]; exact ui)).2
  obtain ⟨k, hk, ki⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({i} : Finset ι).card < B.card by rw [eq, card, Finset.card_singleton]; decide)
  apply no_complement dim ha free hu hv nu vi disj
  refine ⟨k, (Finset.mem_filter.mp hk).2, ?_⟩
  apply (Set.infinite_range_of_injective (inj k (fun h => ki (Finset.mem_singleton.mpr h)))).mono
  rintro _ ⟨n, rfl⟩
  exact ⟨_, A.sol n, A.mem n, rfl⟩

end SevenSystem

namespace Kelvin

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {p : ι → V} {q : ι → ℝ} {C : ℝ}

/-- Every coordinate, including the one at infinity, has a proportional
partner on the entire graph of the second moment. -/
theorem seven_paired (size : Fintype.card ι = 7) (dim : finrank ℝ V = 3)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (span : affineSpan ℝ (Set.range p) = ⊤)
    (nz : C ≠ 0) (inf : Set.Infinite {x | Exceptional p q x ∧ potential p q x = C}) :
    ∀ i : Option ι, ∃ j ≠ i, ∀ w ∈ graph p, w j = 0 → w i = 0 := by
  let S := {x | Exceptional p q x ∧ potential p q x = C}
  let W := complexify (graph p)
  have rank : finrank ℂ W = 3 := graph_finrank size dim span
  obtain ⟨a, ha, lift⟩ := graph_lift (p := p) hq nz
  have sol (x) (hx : x ∈ S) := lift x hx.1 hx.2
  have fib (i) (free : Free W i) (j) (ji : j ≠ i) (r : ℂ) :
      {x | x ∈ S ∧ augmented p q C x i / augmented p q C x j = r}.Finite := by
    exact finite_ratio_fiber hq span nz rank (free j ji) r
  intro i
  have pair := no_free_coordinate (by rw [Fintype.card_option, size]) rank ha
    (fun _ hw ne => graph_support_four hp hw ne) sol inf fib i
  unfold Free at pair
  push Not at pair
  obtain ⟨j, ji, link⟩ := pair
  refine ⟨j, ji, fun w hw wj => ?_⟩
  have mem : (fun k => (w k : ℂ)) ∈ W := ⟨hw, (graph p).zero_mem⟩
  exact Complex.ofReal_eq_zero.mp (link _ mem (Complex.ofReal_eq_zero.mpr wj))

end Kelvin
end Max.Hypotheses.Electrostatics
