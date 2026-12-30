import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedEndpoint

/-! # The class with a missing four-donor occurrence

Uᵢ counts actual mixed components at whose first or second endpoint
donor i fails the repeated-row test. Across the whole star, charge
one for Uᵢ and one more if both endpoints fail. A single donor has
n Uᵢ ≤ 4 M + O_R(n^56) on this same observation.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedClass

open Electrostatics Challenge Level RaySurface
open JointWeakDeleteGeneric JointWeakDeleteTips JointMixedNetwork JointMixedStar
open JointMixedKept JointMixedMinority JointMixedOutside JointMixedEndpoint JointMixedReuse
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {T : Finset Space} {R : ℕ}

def both (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (R : ℕ) (i : Fin n) :=
  (mixed p q i j T).filter fun C => ∀ x ∈ starts T C, i ∈ players p q j T R x

theorem split (r : Ready p q) (d : Directed q i j) (T : Finset Space) (R : ℕ) :
    JointMixedPacking.count p q i j T =
      (both p q j T R i).card + (uncovered p q j T R i).card := by
  have eq : uncovered p q j T R i =
      (mixed p q i j T).filter (fun C => ¬ ∀ x ∈ starts T C, i ∈ players p q j T R x) := by
    ext C
    simp [uncovered]
  rw [cardinality r d,eq,both,Finset.card_filter_add_card_filter_not]

theorem star (R : ℕ) :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {z : Fin (maxCount n) → Space} {j : Fin n}, Ready p q → Hub q j →
      ∀ (s : Sample p q 0 z) (b : ℝ) (u : Plane),
      let T := kept s b 8 u
      (∑ i ∈ senders j, (uncovered p q j T R i).card) + (outside p q j T R).card ≤
        3*maxCount n + K*n^56 := by
  obtain ⟨K,h⟩ := comparison R
  refine ⟨K,?_⟩
  intro n _ p q z j r big s b u T
  have high := (h r big s b u).2
  rw [JointMixedNetworkPrice.population r big,← accounting r big _ R] at high
  unfold T
  omega

omit [NeZero n] in
private theorem average {a m b : ℕ} (hn : 4 ≤ n) (le : (n-1)*a ≤ 3*m+b) :
    n*a ≤ 4*m+2*b := by
  apply le_of_mul_le_mul_left _ (by omega : 0 < n-1)
  calc
    _ = n*((n-1)*a) := mul_left_comm ..
    _ ≤ n*(3*m+b) := Nat.mul_le_mul_left _ le
    _ = (n*3)*m + n*b := by ring
    _ ≤ ((n-1)*4)*m + ((n-1)*2)*b :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by ring

theorem one (R : ℕ) :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {z : Fin (maxCount n) → Space} {j : Fin n}, 4 ≤ n → Ready p q → Hub q j →
      ∀ (s : Sample p q 0 z) (b : ℝ) (u : Plane),
      let T := kept s b 8 u
      ∃ i ∈ senders j, n * (uncovered p q j T R i).card ≤ 4*maxCount n + K*n^56 ∧
        n * JointMixedMatch.amount s b i j 8 u ≤
          n * (both p q j T R i).card + (4*maxCount n + K*n^56) := by
  obtain ⟨K,h⟩ := star R
  refine ⟨2*K,?_⟩
  intro n _ p q z j hn r big s b u T
  let f (i) := (uncovered p q j T R i).card
  have live : (senders j).Nonempty := Finset.card_pos.mp (by rw [JointMixedStar.count]; omega)
  obtain ⟨i,mem,best⟩ := (senders j).exists_min_image f live
  have cap : (∑ _a ∈ senders j, f i) ≤ 3*maxCount n + K*n^56 :=
    (Finset.sum_le_sum best).trans ((Nat.le_add_right ..).trans (h r big s b u))
  rw [Finset.sum_const,smul_eq_mul,JointMixedStar.count] at cap
  have d : Directed q i j := ⟨(Finset.mem_erase.mp mem).1,big i⟩
  rw [mul_assoc 2 K]
  refine ⟨i,mem,average hn cap,?_⟩
  change n * JointMixedPacking.count p q i j T ≤ _
  rw [split r d T R,mul_add]
  exact Nat.add_le_add_left (average hn cap) _

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedClass
