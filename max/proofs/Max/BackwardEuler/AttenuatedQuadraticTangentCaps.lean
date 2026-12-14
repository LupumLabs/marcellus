import Max.BackwardEuler.AttenuatedQuadraticTangent

/-! # Local certificate complexity from separated rotation directions

Every minimum-axis phase sees each possible future reset after an arbitrary rotation
delay. At the sharp comparison, sufficiently separated directions need distinct
active pieces, independently of the number of phases.
-/

namespace Max.AttenuatedQuadraticTangent

noncomputable section
set_option autoImplicit false

open Max.NeutralQuadraticEnvelope Certificate
open AttenuatedRotationReset (rowAdvance)
open scoped ComplexConjugate

/-- Unit direction of the reset covector pulled back through undamped rotations. -/
def direction (j : ℕ) : ℂ := conj (generator : ℂ) ^ j

/-- Damped reset covector after a rotation delay of length j. -/
def delayedRow (ρ : ℝ) (j : ℕ) : ℂ := (ρ ^ j / 4) • direction j

@[simp] theorem direction_norm (j : ℕ) : ‖direction j‖ = 1 := by simp [direction]

theorem delayedRow_succ (ρ : ℝ) (j : ℕ) :
    delayedRow ρ (j + 1) = rowAdvance ρ (delayedRow ρ j) := by
  simp only [delayedRow, direction, rowAdvance, Complex.star_def, pow_succ, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  ring

private theorem dot_direction_add (i k : ℕ) :
    dot (direction i) (direction (i + k)) = ((generator : ℂ) ^ k).re := by
  have hmul : direction (i + k) = direction i * direction k := pow_add ..
  have hs : (direction i).re * (direction i).re + (direction i).im * (direction i).im = 1 := by
    simpa only [dot, direction_norm, one_pow] using dot_self (direction i)
  rw [hmul]
  calc
    _ = ((direction i).re * (direction i).re + (direction i).im * (direction i).im) *
        (direction k).re := by simp only [dot, Complex.mul_re, Complex.mul_im]; ring
    _ = _ := by rw [hs, one_mul]; simp [direction, ← map_pow]

private theorem dot_smul (a : ℝ) (s u : ℂ) : dot (a • s) u = a * dot s u := by
  simp only [dot, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

private theorem dot_add (s u v : ℂ) : dot s (u + v) = dot s u + dot s v := by
  simp only [dot, Complex.add_re, Complex.add_im]
  ring

private theorem dot_cauchy_sq (s u : ℂ) : dot s u ^ 2 ≤ ‖s‖ ^ 2 * ‖u‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, dot]
  nlinarith only [sq_nonneg (s.re * u.im - s.im * u.re)]

/-- A point of the radius-one-quarter disk belongs to two caps at projection r/4
only if the cosine between their unit normals is at least 2r² − 1. -/
theorem two_cap_bound {s u v : ℂ} {r : ℝ} (hs : ‖s‖ ≤ 1 / 4)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hr : 0 ≤ r)
    (h₁ : r / 4 ≤ dot s u) (h₂ : r / 4 ≤ dot s v) : 2 * r ^ 2 - 1 ≤ dot u v := by
  have hsum : r / 2 ≤ dot s (u + v) := by rw [dot_add]; linarith
  have hsumSq := pow_le_pow_left₀ (by positivity : 0 ≤ r / 2) hsum 2
  have hsSq := pow_le_pow_left₀ (norm_nonneg s) hs 2
  have bound := (dot_cauchy_sq s (u + v)).trans
    (mul_le_mul_of_nonneg_right hsSq (sq_nonneg ‖u + v‖))
  have addSq : ‖u + v‖ ^ 2 = 2 + 2 * dot u v := by
    have un := dot_self u
    have vn := dot_self v
    rw [hu] at un
    rw [hv] at vn
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, dot]
    dsimp only [dot] at un vn
    nlinarith only [un, vn]
  rw [addSq] at bound
  nlinarith only [hsumSq, bound]

/-- Every direction attains at least the projection of any point of the hull on a generator. -/
theorem exists_support_of_mem_hull {ι : Type*} (row : ι → ℂ) {x : ℂ}
    (h : x ∈ convexHull ℝ (Set.range row)) (u : ℂ) : ∃ i, dot x u ≤ dot (row i) u := by
  by_contra! missing
  have lin : IsLinearMap ℝ (fun s => dot s u) := by
    constructor
    · intro s t
      simp only [dot, Complex.add_re, Complex.add_im]
      ring
    · intro a s
      exact dot_smul a s u
  have inc : Set.range row ⊆ {s | dot s u < dot x u} := by
    rintro _ ⟨i, rfl⟩
    exact missing i
  exact (lt_irrefl (dot x u)) (convexHull_min inc (convex_halfSpace_lt lin _) h)

namespace Certificate

variable {V : Type*} {I : V → Type*} [∀ v, Fintype (I v)] [∀ v, Nonempty (I v)]
  {ρ Γ : ℝ}

theorem delayedRow_mem (C : Certificate I ρ Γ) {v : V} (hm : C.Minimum v) (j : ℕ) :
    delayedRow ρ j ∈ C.tangent v := by
  induction j generalizing v with
  | zero => simpa [delayedRow, direction] using C.anchor_mem hm
  | succ j ih =>
    obtain ⟨w, e⟩ := C.covers v .rotation
    rw [delayedRow_succ]
    exact C.pull_tangent_mem hm e (ih (C.minimum_of_edge e hm))

/-- If the exact projections of the first J nonzero rotation powers all miss the
two-cap threshold, every minimum-axis phase has at least J+1 active pieces. -/
theorem active_card_of_separation (C : Certificate I ρ (17 / 16)) (hρ : 0 ≤ ρ)
    (h₁ : ρ ≤ 1) {v : V} (hm : C.Minimum v) (J : ℕ)
    (gap : ∀ k, 0 < k → k ≤ J → ((generator : ℂ) ^ k).re < 2 * ρ ^ (2 * J) - 1) :
    J + 1 ≤ Fintype.card (C.Active v) := by
  classical
  have hit (j : Fin (J + 1)) : ∃ i : C.Active v, ρ ^ J / 4 ≤ dot (C.row v i) (direction j) := by
    obtain ⟨i, hi⟩ := exists_support_of_mem_hull (C.row v) (C.delayedRow_mem hm j) (direction j)
    rw [delayedRow, dot_smul, dot_self, direction_norm, one_pow, mul_one] at hi
    have hj : (j : ℕ) ≤ J := by omega
    exact ⟨i, (div_le_div_of_nonneg_right (pow_le_pow_of_le_one hρ h₁ hj) (by norm_num)).trans hi⟩
  choose f hf using hit
  have distinguish {a b : Fin (J + 1)} (hab : a < b) : f a ≠ f b := by
    intro eq
    have h := two_cap_bound (C.sharp_row_norm hm (f a)) (direction_norm a) (direction_norm b)
      (pow_nonneg hρ J) (hf a) (eq ▸ hf b)
    let k := (b : ℕ) - a
    have hsum : (a : ℕ) + k = (b : ℕ) := by dsimp [k]; omega
    rw [← hsum, dot_direction_add] at h
    have g := gap k (by dsimp [k]; omega) (by dsimp [k]; omega)
    rw [mul_comm 2 J, pow_mul] at g
    exact g.not_ge h
  have inj : Function.Injective f := by
    intro a b eq
    rcases lt_trichotomy a b with hab | hab | hba
    · exact (distinguish hab eq).elim
    · exact hab
    · exact (distinguish hba eq.symm).elim
  simpa using Fintype.card_le_of_injective f inj

end Certificate
end
end Max.AttenuatedQuadraticTangent

/-- info: 'Max.AttenuatedQuadraticTangent.two_cap_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedQuadraticTangent.two_cap_bound

/-- info: 'Max.AttenuatedQuadraticTangent.Certificate.delayedRow_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedQuadraticTangent.Certificate.delayedRow_mem

/-- info: 'Max.AttenuatedQuadraticTangent.Certificate.active_card_of_separation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedQuadraticTangent.Certificate.active_card_of_separation
