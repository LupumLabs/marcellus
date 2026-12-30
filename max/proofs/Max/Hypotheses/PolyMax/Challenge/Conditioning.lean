import Max.Hypotheses.PolyMax.Challenge.Stress
import Max.Hypotheses.PolyMax.Conditioned.Line

/-! # Conditioning and retention in Polynomial Maxwell

R2.H2.R1 of open-math-agents allows replacing the entire input.
We keep the retained fraction and the derivative precision separate,
so that their different effects on the exponent are visible.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Conditioning

open Conditioned Electrostatics Set

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {L : ℕ} {x : Space}

/-- Amplitude-based margin in the board statement. -/
def Gain (q : Fin n → ℝ) (p : Fin n → Space) (L : ℕ) (x : Space) : Prop :=
  let F := fun y : Space => ∑ j, (q j / ‖y - p j‖ ^ 3) • (y - p j)
  let A := ∑ j, |q j| / ‖x - p j‖ ^ 2
  ∀ (v : Space) (j : Fin n),
    A * ‖v‖ ≤ (2 : ℝ)^L * ‖x - p j‖ * ‖fderiv ℝ F x v‖

theorem resolved_iff :
    Resolved p q L x ↔ x ∈ equilibria q p ∧ Gain q p L x := by
  rw [mem_iff]
  simp only [Gain, ← dist_eq_norm]
  exact ⟨fun h => ⟨h.root,h.gain⟩,fun h => ⟨h.1,h.2⟩⟩

def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (p : Fin n → Space),
    Function.Injective p → (∀ j, q j ≠ 0) → ∀ (L : ℕ) (T : Finset Space),
    (∀ x ∈ T, x ∈ equilibria q p) → (∀ x ∈ T, Gain q p L x) →
    T.card ≤ C * n^2 * (L+1)^3

theorem h1 : H1 := by
  refine ⟨constant,?_⟩
  intro n hn q p _ hq L T roots gain
  have h := count_resolved (p := p) (L := L) ⟨_,hq ⟨0,hn⟩⟩ T
    (fun x hx => resolved_iff.mpr ⟨roots x hx, gain x hx⟩)
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) n)))

/-- Loss bounded by R, and a cost of at most L bits at the same site count. -/
def Retention (R L : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (p : Fin n → Space),
    Function.Injective p → (∀ i, q i ≠ 0) →
    (∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x) →
    affineSpan ℝ (range p) = ⊤ → ∀ k : ℕ, (k : ℕ∞) ≤ (equilibria q p).encard →
    ∃ (w : Fin n → ℝ) (a : Fin n → Space) (T : Finset Space),
      Function.Injective a ∧ (∀ j, w j ≠ 0) ∧ (∀ x ∈ T, x ∈ equilibria w a) ∧
      (∀ x ∈ T, Gain w a (L n) x) ∧ k ≤ R n * T.card

def H2 : Prop :=
  ∃ B d : ℕ, Retention (fun n => B*n^d) (fun n => B*n^d)

theorem Retention.count {R L : ℕ → ℕ} (h : Retention R L) :
    FullSpanBound (fun n => R n * budget n (L n)) := by
  intro n hn q p hp hq reg span
  by_contra! large
  have next : ((R n * budget n (L n) + 1 : ℕ) : ℕ∞) ≤ (equilibria q p).encard := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (ENat.add_one_le_iff (ENat.coe_ne_top _)).mpr large
  obtain ⟨w,a,T,_,hw,roots,gain,le⟩ := h n hn q p hp hq reg span _ next
  have cost := Conditioned.count (p := a) (L := L n) ⟨_,hw ⟨0,hn⟩⟩ T
    fun x hx => (resolved_iff.mpr ⟨roots x hx,gain x hx⟩).slopeResolved
  exact Nat.not_succ_le_self _ (le.trans (Nat.mul_le_mul_left _ cost))

theorem Retention.power {A a B b : ℕ}
    (h : Retention (fun n => A*n^a) (fun n => B*n^b)) :
    ∃ D : ℕ, Bound (fun n => D * n^(a+1+3*b)) := by
  apply (power_iff_full_span _).mpr
  refine ⟨A*constant*(B+1)^3,?_⟩
  intro n hn q p hp hq reg span
  refine (h.count n hn q p hp hq reg span).trans (ENat.coe_le_coe.mpr ?_)
  have le : B*n^b + 1 ≤ (B+1)*n^b := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add_left (Nat.one_le_pow b _ hn) _
  calc
    _ ≤ A*n^a * (constant*n * ((B+1)*n^b)^3) :=
      Nat.mul_le_mul_left _ ((budget_le _ _).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left le _)))
    _ = _ := by dsimp; rw [pow_add,pow_add,mul_comm 3 b,pow_mul]; ring

private theorem four (hn : 0 < n) (span : affineSpan ℝ (range p) = ⊤) : 4 ≤ n := by
  letI : NeZero n := ⟨hn.ne'⟩
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial ℝ Space Space] at span
  have h := finrank_vectorSpan_range_add_one_le ℝ p
  rw [span] at h
  simpa [Space] using h

private theorem at_least_one (h : Resolved p q 1 x) (bits : 1 ≤ L) : Resolved p q L x := by
  refine ⟨h.root,fun v j => (h.gain v j).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) bits) dist_nonneg) (norm_nonneg _)

/-- A count of degree d+1 gives a replacement at one bit and loss of degree d.
All replacement strengths are one. -/
theorem one_bit {C d : ℕ} (h : Bound (fun n => C*n^(d+1)))
    (precision : ℕ → ℕ) (pos : ∀ n, 0 < n → 1 ≤ precision n) :
    Retention (fun n => (2*C+1)*n^d) precision := by
  intro n hn q p hp hq reg span k lower
  have size := four hn span
  have bound : k ≤ C*n^(d+1) := ENat.coe_le_coe.mp (lower.trans (h n hn q p hp hq reg))
  obtain ⟨a,T,inj,card,all⟩ := line n hn
  refine ⟨fun _ => 1,a,T,inj,fun _ => one_ne_zero,
    fun x hx => mem_iff.mpr (all x hx).root,
    fun x hx => (resolved_iff.mp (at_least_one (all x hx) (pos n hn))).2,?_⟩
  rw [card]
  calc
    k ≤ C*n^(d+1) := bound
    _ = C*n^d*n := by rw [pow_succ,mul_assoc]
    _ ≤ C*n^d*(2*(n-1)) := Nat.mul_le_mul_left _ (by omega)
    _ = (2*C)*n^d*(n-1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem polynomial_iff : PolynomialBound ↔ H2 := by
  constructor
  · rintro ⟨C,d,h⟩
    have lower := exponent h
    cases d with
    | zero => omega
    | succ d =>
      exact ⟨2*C+1,d,one_bit h _ (fun n hn => Nat.succ_le_of_lt (by positivity))⟩
  · rintro ⟨B,d,h⟩
    obtain ⟨D,count⟩ := h.power
    exact ⟨D,_,count⟩

/-- The cubic family forces at least two powers of n in combined cost. -/
theorem Retention.necessary {A a B b : ℕ}
    (h : Retention (fun n => A*n^a) (fun n => B*n^b)) : 2 ≤ a + 3*b := by
  obtain ⟨D,count⟩ := h.power
  have lower := exponent count
  omega

end
end Max.Hypotheses.PolyMax.Challenge.Conditioning
