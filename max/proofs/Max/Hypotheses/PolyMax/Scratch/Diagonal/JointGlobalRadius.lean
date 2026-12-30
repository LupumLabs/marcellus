import Max.Hypotheses.PolyMax.Resolution.SplitScale

/-! # One algebraic radius comparable to the gap on the entire off-site space

The squared radius is a weighted mean of squared site distances.
After clearing the weights both the numerator and denominator are
polynomials. Their ratio uses a single positive square root.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalRadius

open Electrostatics Resolution.SplitScale Finset
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {x : Space}

def order (n : ℕ) := Nat.log 2 n + 1

def mass (p : Fin n → Space) (x : Space) (i : Fin n) :=
  ∏ j ∈ univ.erase i, (dist x (p j)^2)^(order n+1)

def total (p : Fin n → Space) (x : Space) := ∑ i, mass p x i

def moment (p : Fin n → Space) (x : Space) :=
  ∑ i, mass p x i * dist x (p i)^2

def rad (p : Fin n → Space) (x : Space) := Real.sqrt (moment p x / total p x)

theorem mass_pos (off : ∀ i, x ≠ p i) (i : Fin n) : 0 < mass p x i :=
  prod_pos fun j _ => pow_pos (pow_pos (dist_pos.mpr (off j)) _) _

theorem cross (p : Fin n → Space) (x : Space) (i j : Fin n) :
    mass p x i * (dist x (p i)^2)^(order n+1) =
      mass p x j * (dist x (p j)^2)^(order n+1) :=
  (prod_erase_mul univ (fun k => (dist x (p k)^2)^(order n+1)) (mem_univ i)).trans
    (prod_erase_mul univ (fun k => (dist x (p k)^2)^(order n+1)) (mem_univ j)).symm

theorem distant (off : ∀ i, x ≠ p i) (i j : Fin n)
    (far : 2*dist x (p j)^2 ≤ dist x (p i)^2) :
    2^order n * (mass p x i * dist x (p i)^2) ≤ mass p x j * dist x (p j)^2 := by
  have jp := dist_pos.mpr (off j)
  have ip := mass_pos off i
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (dist x (p j)^2)^order n)
  calc
    _ = (mass p x i * dist x (p i)^2) * (2*dist x (p j)^2)^order n := by
      rw [mul_pow]; ring
    _ ≤ (mass p x i * dist x (p i)^2) * (dist x (p i)^2)^order n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) far _) (by positivity)
    _ = mass p x j * dist x (p j)^2 * (dist x (p j)^2)^order n := by
      have h := cross p x i j
      rw [pow_succ,pow_succ (dist x (p j)^2)] at h
      linear_combination h

variable [NeZero n]

theorem total_pos (off : ∀ i, x ≠ p i) : 0 < total p x :=
  sum_pos (fun i _ => mass_pos off i) univ_nonempty

theorem moment_pos (off : ∀ i, x ≠ p i) : 0 < moment p x :=
  sum_pos (fun i _ => mul_pos (mass_pos off i) (pow_pos (dist_pos.mpr (off i)) _))
    univ_nonempty

theorem pos (off : ∀ i, x ≠ p i) : 0 < rad p x :=
  Real.sqrt_pos.mpr (div_pos (moment_pos off) (total_pos off))

theorem square (off : ∀ i, x ≠ p i) : total p x * rad p x ^ 2 = moment p x := by
  rw [rad,Real.sq_sqrt (div_pos (moment_pos off) (total_pos off)).le,
    mul_div_cancel₀ _ (total_pos off).ne']

omit [NeZero n] in
theorem bound (off : ∀ i, x ≠ p i) (j : Fin n) :
    moment p x ≤ 3 * (total p x * dist x (p j)^2) := by
  let K := (2:ℝ)^order n
  let g := dist x (p j)^2
  have kp : 0 < K := by unfold K; positivity
  have gn : 0 ≤ g := sq_nonneg _
  have wn := (mass_pos off j).le
  have a (i) (_ : i ∈ univ) : K * (mass p x i * dist x (p i)^2) ≤
      K * (mass p x i * (2*g)) + mass p x j * g := by
    have nn := (mass_pos off i).le
    rcases le_total (dist x (p i)^2) (2*g) with small|large
    · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left small nn)
        kp.le).trans (le_add_of_nonneg_right (mul_nonneg wn gn))
    exact (distant off i j large).trans (le_add_of_nonneg_left (by positivity))
  have pay := sum_le_sum a
  rw [← mul_sum,sum_add_distrib,← mul_sum,← sum_mul,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at pay
  have nk : (n:ℝ) ≤ K := by
    unfold K order
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have wt : mass p x j ≤ total p x := single_le_sum
    (fun i _ => (mass_pos off i).le) (mem_univ j)
  have step := mul_le_mul nk (mul_le_mul_of_nonneg_right wt gn) (by positivity) kp.le
  change K * moment p x ≤ K * (total p x * (2*g)) + _ at pay
  apply le_of_mul_le_mul_left _ kp
  change K * moment p x ≤ K * (3 * (total p x * g))
  linarith only [pay,step]

theorem compare (off : ∀ i, x ≠ p i) :
    gap p x ≤ rad p x ∧ rad p x ≤ 2 * gap p x := by
  have gp := gap_pos off
  have rp := pos off
  have tp := total_pos off
  constructor
  · apply (pow_le_pow_iff_left₀ gp.le rp.le (by decide : 2 ≠ 0)).mp
    apply le_of_mul_le_mul_left _ tp
    rw [square off,total,sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ gp.le (nearest p x i) _) (mass_pos off i).le
  apply (pow_le_pow_iff_left₀ rp.le (by positivity) (by decide : 2 ≠ 0)).mp
  apply le_of_mul_le_mul_left _ tp
  rw [square off]
  obtain ⟨j,_,eq⟩ := exists_mem_eq_inf' univ_nonempty fun i => dist x (p i)
  rw [show gap p x = _ from eq,mul_pow]
  refine (bound off j).trans ?_
  linarith only [mul_nonneg tp.le (sq_nonneg (dist x (p j)))]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalRadius
