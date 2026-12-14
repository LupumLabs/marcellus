import Max.Arithmetic.DyadicBlock

/-!. The congruence graph at the first competing slope, including
the endpoint bit and the exact factorial and ordinate scalings. -/

namespace Max.Arithmetic.DyadicBoundary

open DyadicBlock DyadicExchange DyadicFrontier Matrix

set_option autoImplicit false

def curve (x : ℕ) : ℤ := x + 40 * x * ((x : ℤ) - 1)

def graph (x z : ℕ) : ℤ := curve x + 256 * z

/-- In the omitted cubic term, the two consecutive factors supply
the bit needed at the equality case V = 3s. -/
theorem quadratic (x : ℕ) : (81 : ℤ)^x ≡ 1 + 80 * curve x [ZMOD 2^12] := by
  induction x with
  | zero => simp [curve]
  | succ x ih =>
    rw [pow_succ]
    apply (ih.mul_right 81).trans
    rw [Int.modEq_iff_dvd]
    obtain ⟨c, hc⟩ := Int.two_dvd_mul_add_one ((x : ℤ) - 1)
    rw [sub_add_cancel] at hc
    refine ⟨-125 * c, ?_⟩
    simp only [curve, Nat.cast_succ]
    linear_combination -256000 * hc

variable {n k : ℕ} {U : ℤ}

/-- Both directions use the requested absolute precision k. The natural
perturbation exponent fills the same finite class even when k exceeds 12. -/
theorem graph_iff (hu : depth (U - 1) = 12) :
    Bound n (unit 81 U) k ↔ Bound n (fun x z => 1 + 80 * graph x z) k := by
  apply DyadicBlock.congr
  intro x q
  let f (z : ℕ) := 1 + 80 * graph x z
  have step (z a : ℕ) : ∃ b : ℤ, Odd b ∧ f (z + 2 ^ a) - f z = 2 ^ (12 + a) * b := by
    refine ⟨5, by decide, ?_⟩
    simp only [f, graph, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, pow_add]
    ring
  have h : (81 : ℤ)^x ≡ f 0 [ZMOD 2 ^ min k 12] := by
    simpa [f, graph] using (quadratic x).of_dvd (pow_dvd_pow _ (min_le_right k 12))
  unfold unit
  rw [DyadicLinearCoset.powers (V := 12) (by decide) hu (show Odd (81 : ℤ) by decide).pow,
    DyadicLinearCoset.lift_bits f step]
  exact ⟨fun e => e.trans h, fun e => e.trans h.symm⟩

variable {I : Type*}

def binom (x i : ℕ) : ℤ := x.choose i

/-- Membership in any integer row module is unchanged by the monic
falling factorial substitution. -/
private lemma falling (S : Submodule ℤ (I → ℤ)) (x : I → ℕ) (w : I → ℤ) :
    (∀ i < n, (fun j => (x j : ℤ)^i * w j) ∈ S) ↔
    (∀ i < n, (fun j => (i.factorial : ℤ) * (binom (x j) i * w j)) ∈ S) := by
  let f := fun (a b : ℕ) j => (x j : ℤ)^a * fall (x j) b * w j
  have step (a b) : f a (b+1) = f (a+1) b - (b : ℤ) • f a b := by
    funext j
    simp only [f, fall, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pow_succ,
      Nat.descFactorial_succ, Nat.cast_mul]
    rcases le_or_gt b (x j) with h | h
    · rw [Nat.cast_sub h]; ring
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h]
  have e (a) : f 0 a = fun j => (a.factorial : ℤ) * (binom (x j) a * w j) := by
    funext j
    simp [f, fall, Nat.descFactorial_eq_factorial_mul_choose, binom, mul_assoc]
  simp only [← e]
  constructor
  · intro h i hi
    suffices ∀ a b, a + b < n → f a b ∈ S from this 0 i (by omega)
    intro a b hab
    induction b generalizing a with
    | zero => simpa [f, fall] using h a hab
    | succ b ih =>
      rw [step]
      exact S.sub_mem (ih _ (by omega)) (S.smul_mem _ (ih _ (by omega)))
  · intro h i hi
    have all (a b) (hab : a + b < n) : f a b ∈ S := by
      induction a generalizing b with
      | zero => exact h b (by omega)
      | succ a ih =>
        rw [← sub_add_cancel (f (a+1) b) ((b : ℤ) • f a b), ← step]
        exact S.add_mem (ih _ (by omega)) (S.smul_mem _ (ih _ (by omega)))
    simpa [f, fall] using all i 0 hi

/-- Reindex both dimensions together. Left multiplication by integral
matrices in both directions identifies the determinant ideals. -/
theorem rows_iff {J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) (M : Matrix J J ℤ) (N : Matrix I I ℤ) (d : ℤ)
    (h : ∀ S : Submodule ℤ (I → ℤ),
      (∀ i, (fun j => M i (e j)) ∈ S) ↔ (∀ i, (fun j => N i j) ∈ S)) :
    d ∣ M.det ↔ d ∣ N.det := by
  have transfer (A B : Matrix I I ℤ) (ha : d ∣ A.det)
      (hb : ∀ i, B i ∈ Submodule.span ℤ (Set.range A)) : d ∣ B.det := by
    choose f hf using fun i => (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hb i)
    have eq : Matrix.of f * A = B := by
      ext i j
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.of_apply] using congrFun (hf i) j
    rw [← eq, Matrix.det_mul]
    exact dvd_mul_of_dvd_right ha _
  rw [← det_submatrix_equiv_self e M]
  constructor
  · intro hd
    apply transfer _ _ hd
    apply (h _).mp
    exact fun i => Submodule.subset_span ⟨e.symm i, by funext j; simp⟩
  · intro hd
    apply transfer _ _ hd
    intro i
    exact (h (Submodule.span ℤ (Set.range N))).mpr (fun j => Submodule.subset_span ⟨j, rfl⟩) (e i)

def normalized (x z : Index n → ℕ) : Matrix (Index n) (Index n) ℤ :=
  Matrix.of fun i j => binom (x j) i.1.val * graph (x j) (z j) ^ i.2.val

private lemma factorials (n : ℕ) :
    emultiplicity (2 : ℤ) (∏ i : Index n, (i.1.val.factorial : ℤ)) =
      ((3 * factorialSum n : ℕ) : ℕ∞) := by
  have fac : (∑ i : Fin n, ν i.val.factorial) = factorialSum n :=
    Fin.sum_univ_eq_sum_range (fun j => ν j.factorial) n
  rw [Finset.emultiplicity_prod Int.prime_two, Fintype.sum_prod_type_right]
  simp only [depth_nat (Nat.factorial_ne_zero _), ← Nat.cast_sum, fac,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- The graph determinant uses binomials in x. All factors removed
from the primitive integer rows are accounted for at their exact depths. -/
theorem normalized_iff (hu : depth (U - 1) = 12) :
    Bound n (unit 81 U) k ↔ ∀ x z : Index n → ℕ,
      (2 : ℤ)^(k - 12*n - 3*factorialSum n) ∣ (normalized x z).det := by
  rw [graph_iff hu, Bound]
  have h : emultiplicity (2 : ℤ) (80^(3*n)) = ((12*n : ℕ) : ℕ∞) := by
    have h₄ : emultiplicity (2 : ℤ) 80 = ((4 : ℕ) : ℕ∞) := emultiplicity_eq_coe.mpr (by decide)
    rw [emultiplicity_pow Int.prime_two, h₄, ← ENat.coe_mul, show 3*n*4 = 12*n by omega]
  refine forall_congr' fun x => forall_congr' fun z => ?_
  rw [affine_factor x (fun j => graph (x j) (z j)) 80, scale_iff h,
    ← scale_iff (factorials n), ← det_mul_column]
  apply rows_iff (Equiv.refl _)
  intro S
  simp only [Equiv.refl_apply, of_apply, normalized]
  constructor
  · intro h i
    exact (falling (n := n) S x (fun j => graph (x j) (z j) ^ i.2.val)).mp
      (fun a ha => h (⟨a, ha⟩, i.2)) _ i.1.isLt
  · intro h i
    exact (falling (n := n) S x (fun j => graph (x j) (z j) ^ i.2.val)).mpr
      (fun a ha => h (⟨a, ha⟩, i.2)) _ i.1.isLt

end Max.Arithmetic.DyadicBoundary
