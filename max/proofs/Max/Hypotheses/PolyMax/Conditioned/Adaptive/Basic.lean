import Max.Hypotheses.PolyMax.Conditioned.Barrier

/-! # Inverse conditioning measured in units of the local distance gap

A center is a label j, and its scale at x is the distance from x to that
site. The gap parameter is the largest reciprocal-symmetric ratio between
this scale and a nonzero intersite distance measured from the center.
A site at exactly the observation scale gives parameter one. Coincidences
contribute zero, so ties need no choices or tie-breaking.
-/

namespace Max.Hypotheses.PolyMax.Conditioned

open Electrostatics Finset

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {j : Fin n}

/-- At the center itself the convention is zero. At positive distance
the parameter is zero precisely when no other site location exists. -/
def theta (p : Fin n → Space) (x : Space) (j : Fin n) : ℝ :=
  univ.sup' ⟨j, mem_univ _⟩ fun i =>
    min (dist (p j) (p i) / dist x (p j)) (dist x (p j) / dist (p j) (p i))

theorem ratio_le_theta (p : Fin n → Space) (x : Space) (j i : Fin n) :
    min (dist (p j) (p i) / dist x (p j)) (dist x (p j) / dist (p j) (p i)) ≤
      theta p x j :=
  le_sup' (fun l => min (dist (p j) (p l) / dist x (p j))
    (dist x (p j) / dist (p j) (p l))) (mem_univ i)

theorem theta_nonneg (p : Fin n → Space) (x : Space) (j : Fin n) : 0 ≤ theta p x j :=
  (le_min (by positivity) (by positivity)).trans (ratio_le_theta p x j j)

theorem theta_le_one (p : Fin n → Space) (x : Space) (j : Fin n) : theta p x j ≤ 1 := by
  refine sup'_le _ _ fun i _ => ?_
  rcases le_total (dist (p j) (p i)) (dist x (p j)) with h|h
  · exact (min_le_left ..).trans (div_le_one_of_le₀ h dist_nonneg)
  · exact (min_le_right ..).trans (div_le_one_of_le₀ h dist_nonneg)

theorem theta_pos_iff : 0 < theta p x j ↔ x ≠ p j ∧ ∃ i, p j ≠ p i := by
  constructor
  · intro h
    by_contra! bad
    apply h.not_ge
    refine sup'_le _ _ fun i _ => ?_
    by_cases eq : x = p j
    · simp [eq]
    · simp [bad eq i]
  · rintro ⟨hx,i,hi⟩
    have a := dist_pos.mpr hx
    have b := dist_pos.mpr hi
    exact lt_of_lt_of_le (lt_min (by positivity) (by positivity)) (ratio_le_theta p x j i)

/-- The radial gap criterion can equivalently be specified by a near/far split.
In particular the split need not be strict. -/
theorem theta_le_iff (hx : x ≠ p j) {a : ℝ} (ha : 0 ≤ a) :
    theta p x j ≤ a ↔ ∀ i, dist (p j) (p i) ≤ a * dist x (p j) ∨
      dist x (p j) ≤ a * dist (p j) (p i) := by
  have t := dist_pos.mpr hx
  constructor
  · intro h i
    by_cases hi : p j = p i
    · exact Or.inl (by rw [hi,dist_self]; exact mul_nonneg ha dist_nonneg)
    have le := (ratio_le_theta p x j i).trans h
    rwa [min_le_iff,div_le_iff₀ t,div_le_iff₀ (dist_pos.mpr hi)] at le
  · intro h
    refine sup'_le _ _ fun i _ => ?_
    rcases h i with near|far
    · exact (min_le_left ..).trans ((div_le_iff₀ t).mpr near)
    by_cases hi : p j = p i
    · simp [hi,ha]
    exact (min_le_right ..).trans ((div_le_iff₀ (dist_pos.mpr hi)).mpr far)

/-- A root can choose its own center. The only common parameter in the
counting theorem is L, the exponent in the relative gain estimate. -/
def Adaptive (p : Fin n → Space) (q : Fin n → ℝ) (L : ℕ) (x : Space) : Prop :=
  Equilibrium p q x ∧ ∃ j, 0 < theta p x j ∧ ∀ v : Space,
    (theta p x j / 2) ^ L * (slope p q x * ‖v‖) ≤ ‖fderiv ℝ (field p q) x v‖

namespace Adaptive

/-- Round the inverse gain up to a dyadic number, independently at each root. -/
theorem certificate (h : Adaptive p q L x) :
    ∃ (j : Fin n) (k : ℕ), SlopeResolved p q k x ∧
      (2:ℝ)^k * (theta p x j / 2)^L ≤ 2 := by
  obtain ⟨root,j,pos,gain⟩ := h
  let b := (theta p x j / 2)^L
  have bp : 0 < b := by unfold b; positivity
  have small : b ≤ 1 := pow_le_one₀ (by positivity) (by linarith [theta_le_one p x j])
  obtain ⟨k,lo,hi⟩ := exists_nat_pow_near ((one_le_inv₀ bp).mpr small) (by norm_num : (1:ℝ)<2)
  have low := (inv_lt_iff_one_lt_mul₀ bp).mp hi
  rw [← one_div] at lo
  refine ⟨j,k+1,⟨root,fun v => ?_⟩,?_⟩
  · have hs : 0 ≤ slope p q x := by unfold slope; positivity
    calc
      _ ≤ (2^(k+1) * b) * (slope p q x * ‖v‖) := le_mul_of_one_le_left (by positivity) low.le
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (gain v) (by positivity)
  · rw [pow_succ, mul_right_comm]
    exact mul_le_of_le_one_left (by norm_num) ((le_div_iff₀ bp).mp lo)

/-- The fixed cutoff is independent of the array and the requested precision. -/
def cutoff : ℝ := ((2:ℝ)^24)⁻¹

/-- The deep-gap branch of the proof only requires this dyadic certificate. -/
def Deep (p : Fin n → Space) (q : Fin n → ℝ) (L : ℕ) (x : Space) : Prop :=
  ∃ (j : Fin n) (k : ℕ), SlopeResolved p q k x ∧ theta p x j ≤ cutoff ∧
    (2:ℝ)^k * (theta p x j / 2)^L ≤ 2

theorem cases (h : Adaptive p q L x) : Deep p q L x ∨ SlopeResolved p q (25*L+1) x := by
  obtain ⟨j,k,H,budget⟩ := h.certificate
  rcases le_total (theta p x j) cutoff with deep|near
  · exact Or.inl ⟨j,k,H,deep,budget⟩
  have a : ((2:ℝ)^25)⁻¹ ≤ theta p x j / 2 := by
    unfold cutoff at near
    norm_num at near ⊢
    linarith
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a L)
    (by positivity : 0 ≤ (2:ℝ)^k)
  rw [inv_pow,← pow_mul,← div_eq_mul_inv] at b
  have c := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^(25*L))).mp (b.trans budget)
  rw [mul_comm,← pow_succ] at c
  exact Or.inr ⟨H.root,fun v => (H.gain v).trans (mul_le_mul_of_nonneg_right c (norm_nonneg _))⟩

end Adaptive
end
end Max.Hypotheses.PolyMax.Conditioned
