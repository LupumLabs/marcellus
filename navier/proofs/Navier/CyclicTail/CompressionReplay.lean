import Navier.CyclicTail.ObservationCompression
import Navier.FourierSchurCapture.Direct

/-!. Certify the retained trial in its actual coordinates. -/

open Aeneas Aeneas.Std NavierFourierSchurCapture hom_poly.schur hom_poly.kernel

set_option autoImplicit false

namespace Navier.FourierSchurCapture

variable {n : ℕ} {size : Usize} {matrix factor : Slice I64}
  {M Z : Fin n → Fin n → ℤ}

private theorem average_error {a b c : ℝ} {x y : ℤ}
    (hx : |b - x / (2 : ℝ) ^ 48| ≤ 1 / 2 ^ 49)
    (hy : |c - y / (2 : ℝ) ^ 48| ≤ 1 / 2 ^ 49) :
    |a - (↑((x + y) / 2 : ℤ) : ℝ) / 2 ^ 48| ≤ (|a - b| + |a - c|) / 2 + 1 / 2 ^ 48 := by
  have lo : 2 * (↑((x + y) / 2 : ℤ) : ℝ) ≤ x + (y : ℝ) := by
    exact_mod_cast (show 2 * ((x + y) / 2) ≤ x + y by omega)
  have hi : (x : ℝ) + y ≤ 2 * (↑((x + y) / 2 : ℤ) : ℝ) + 1 := by
    exact_mod_cast (show x + y ≤ 2 * ((x + y) / 2) + 1 by omega)
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith only [hx, hy, lo, hi, le_abs_self (a - b), le_abs_self (a - c),
    neg_le_abs (a - b), neg_le_abs (a - c)]

/-- Round to nearest before averaging opposite words down. This costs
one word per column, including negative odd sums. -/
theorem mirrored_trial_error {A C : Fin n → Fin n → ℝ} {raw : Fin n → Fin n → ℤ}
    {η δ ρ : ℝ} {deduction : ℤ} (symm : ∀ i j, A i j = A j i)
    (rows : ∀ i, ∑ j, |A i j - C i j| ≤ η) (cols : ∀ i, ∑ j, |A j i - C j i| ≤ η)
    (rounding : ∀ i j, |C i j - (raw i j : ℝ) / 2 ^ 48| ≤ 1 / 2 ^ 49)
    (words : ∀ i j, M i j = (raw i j + raw j i) / 2 - (if i = j then deduction else 0))
    (shift : (deduction : ℝ) / 2 ^ 48 = δ + ρ) (budget : η + n / (2 : ℝ) ^ 48 ≤ δ) :
    (∀ i j, M i j = M j i) ∧
    ∀ i, ∑ j, |A i j - (M i j : ℝ) / 2 ^ 48 - (if i = j then δ + ρ else 0)| ≤ δ := by
  constructor
  · intro i j
    rw [words, words j, add_comm (raw i j)]
    by_cases h : i = j
    · subst j; rfl
    · simp [h, Ne.symm h]
  intro i
  have bound (j : Fin n) :
      |A i j - (M i j : ℝ) / 2 ^ 48 - (if i = j then δ + ρ else 0)| ≤
        (|A i j - C i j| + |A j i - C j i|) / 2 + 1 / 2 ^ 48 := by
    rw [symm j i, words, Int.cast_sub, ← shift]
    refine le_trans (le_of_eq ?_) (average_error (a := A i j) (rounding i j) (rounding j i))
    split <;> push_cast <;> congr 1 <;> ring
  refine (Finset.sum_le_sum fun j _ => bound j).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [rows i, cols i, budget]

theorem PanelCover.of_full (hm : RowMajor M matrix) (hn : size.val = n)
    (run : check_direct_gram matrix factor size = Result.ok HomStatus.Ok) :
    PanelCover M factor size := by
  subst n
  exact fun i => ⟨matrix, 0#usize, size, id, ⟨i, rfl⟩, fun k => (Nat.zero_add k.val).symm, hm, run⟩

/-- The deduction has two parts. Only the unused part survives as a
coordinate margin. The checker's internal shift is already spent. -/
theorem PanelCover.lower (panels : PanelCover M factor size) (A : Fin n → Fin n → ℝ)
    (hz : RowMajor Z factor) (hn : size.val = n) {δ ρ : ℝ}
    (symm : ∀ i j, A i j = A j i) (mirror : ∀ i j, M i j = M j i)
    (error : ∀ i, ∑ j, |A i j - (M i j : ℝ) / 2 ^ 48 - (if i = j then δ + ρ else 0)| ≤ δ)
    (x : Fin n → ℝ) : ρ * ∑ i, x i ^ 2 ≤ ∑ i, ∑ j, A i j * x i * x j := by
  let B := fun i j => A i j - (if i = j then ρ else 0)
  have hs : ∀ i j, B i j = B j i := fun i j => by
    unfold B
    simp only [symm i j, eq_comm (a := i)]
  have he (i : Fin n) : ∑ j, |B i j - (M i j : ℝ) / 2 ^ 48 - (if i = j then δ else 0)| ≤ δ := by
    refine le_trans (le_of_eq ?_) (error i)
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold B
    split <;> congr 1 <;> ring
  have pos := panels.nonneg B hz hn hs mirror he x
  simp only [B, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, mul_assoc, ← sq, ← Finset.mul_sum] at pos
  simpa only [mul_assoc] using sub_nonneg.mp pos

end Navier.FourierSchurCapture

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open Navier.FourierSchurCapture ContinuousLinearMap

variable {H P N U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [CompleteSpace N]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Each time has its own reconstruction and reserve. The matrix must enclose
the same represented trial X, including the negative synthesis. -/
theorem compressed_node_of_replay {ι : Type*} [Fintype ι] {n : ℕ}
    {base loss cap a τ δ ρ : ℝ} {G : H →L[ℝ] H} {Zp : P →L[ℝ] H} {Zm : N →L[ℝ] H}
    {B : U →L[ℝ] P} (X : U →L[ℝ] N)
    (hc : 0 ≤ cap) (ha : 0 < a)
    (energy : ∀ x, ‖G x‖ ^ 2 ≤ (base + loss) * ‖x‖ ^ 2 +
      ‖adjoint Zp x‖ ^ 2 - ‖adjoint Zm x‖ ^ 2)
    (budget : base + loss + (a + τ) ≤ cap ^ 2)
    (e : OrthonormalBasis ι ℝ P) (Y : U →L[ℝ] H)
    (columns : ∑ i, ‖Zp (e i) - Y (adjoint B (e i))‖ ^ 2 ≤ τ)
    (b : Fin n → U) (span : ∀ u, ∃ c : Fin n → ℝ, u = ∑ i, c i • b i)
    {M Z : Fin n → Fin n → ℤ} {factor : Slice I64} {size : Usize}
    (panels : PanelCover M factor size) (hz : RowMajor Z factor) (hn : size.val = n)
    (mirror : ∀ i j, M i j = M j i) (margin : 0 ≤ ρ)
    (error : ∀ i, ∑ j, |compressedTrial a Zp Zm B X (b i) (b j) -
      (M i j : ℝ) / 2 ^ 48 - (if i = j then δ + ρ else 0)| ≤ δ) :
    ‖G‖ ≤ cap := by
  refine signed_node_bound G hc energy budget
    (compressed_observation_of_matrix (X := X) ha e Y columns b span ?_)
  intro c
  exact (mul_nonneg margin (Finset.sum_nonneg fun i _ => sq_nonneg (c i))).trans
    (panels.lower _ hz hn (fun i j => compressedTrial_symm a Zp Zm B X (b i) (b j))
      mirror error c)

end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.FourierSchurCapture.mirrored_trial_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FourierSchurCapture.mirrored_trial_error

/-- info: 'Navier.FourierSchurCapture.PanelCover.of_full' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FourierSchurCapture.PanelCover.of_full

/-- info: 'Navier.FourierSchurCapture.PanelCover.lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FourierSchurCapture.PanelCover.lower

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.compressed_node_of_replay' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.compressed_node_of_replay
