import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedReuse

/-! # An unconditional common-star estimate after sparse exclusion

Count each endpoint incidence once, even if it belongs to many
four-donor groups. At most 3 M + O_R(n^56) incidences lie outside
all groups. In particular the mixed components with neither
endpoint on the list satisfy the desired star bound on their own.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedOutside

open Electrostatics Level Challenge RaySurface JointWeakDeleteGeneric JointMixedStar
open JointMixedNetwork JointMixedMinority JointMixedKept JointMixedNetworkPrice
open JointMixedReuse
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
  {z : Fin (maxCount n) → Space}

def outside (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space) (R : ℕ) :=
  (pool p q j T).filter fun e => ∀ x ∈ starts T e.2, e.1 ∉ players p q j T R x

theorem split (r : Ready p q) (big : Hub q j) (T : Finset Space) (R : ℕ) :
    2 * (outside p q j T R).card + JointMixedReuse.count p q j T R ≤
      2 * (pool p q j T).card := by
  let F := pool p q j T \ outside p q j T R
  have sub : F ⊆ pool p q j T := Finset.sdiff_subset
  have inc (x) : players p q j T R x ⊆ donors T x F := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp (actual hi)
    obtain ⟨mem,st⟩ := Finset.mem_filter.mp he
    have new : e ∈ F := Finset.mem_sdiff.mpr ⟨mem,fun h =>
      (Finset.mem_filter.mp h).2 x st hi⟩
    exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨new,st⟩,rfl⟩
  have le : JointMixedReuse.count p q j T R ≤ 2 * F.card := by
    rw [double r big sub]
    exact Finset.sum_le_sum fun x _ => Finset.card_le_card (inc x)
  have eq := Finset.card_sdiff_add_card_eq_card (show outside p q j T R ⊆ pool p q j T from
    Finset.filter_subset ..)
  change F.card + _ = _ at eq
  omega

theorem comparison (R : ℕ) :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {z : Fin (maxCount n) → Space} {j : Fin n}, Ready p q → Hub q j →
      ∀ (s : Sample p q 0 z) (τ : ℝ) (a : Plane),
      let T := kept s τ 8 a
      let H := JointMixedReuse.count p q j T R
      let P := JointMixedMatch.total s τ j 8 a
      2*(outside p q j T R).card + H ≤ 2*P ∧ 2*P ≤ H + 3*maxCount n + K*n^56 := by
  obtain ⟨K,h⟩ := JointMixedGroupPrice.star 1 R
  refine ⟨2*K,?_⟩
  intro n _ p q z j r big s τ a
  obtain ⟨F,rich,le⟩ := h r big s τ a 0
  have b := JointMixedReuse.bound r big rich
  have c := kept_le s τ a
  dsimp only
  constructor
  · rw [population r big]
    exact split r big _ _
  rw [mul_assoc 2 K]
  omega

theorem bound (R : ℕ) :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {z : Fin (maxCount n) → Space} {j : Fin n}, Ready p q → Hub q j →
      ∀ (s : Sample p q 0 z) (τ : ℝ) (a : Plane),
      2*(outside p q j (kept s τ 8 a) R).card ≤ 3*maxCount n + K*n^56 := by
  obtain ⟨K,h⟩ := comparison R
  refine ⟨K,?_⟩
  intro n _ p q z j r big s τ a
  obtain ⟨lo,hi⟩ := h r big s τ a
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedOutside
