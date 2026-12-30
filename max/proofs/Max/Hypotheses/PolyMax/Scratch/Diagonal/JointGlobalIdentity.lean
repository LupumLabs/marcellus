import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalClear

/-! # Exact recovery of the spatial approximation on the positive branch -/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalIdentity

open Electrostatics JointGlobalRadius JointGlobalScale JointGlobalForce
  JointGlobalGraph JointGlobalFactors JointGlobalClear Finset Filter Topology
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {x : Space}

def lift (p : Fin n → Space) := graph (rad p)

def coef (p : Fin n → Space) (z : Z) :=
  total p (read z) * (z.2 () + rad p (read z))

theorem factor_eq (p : Fin n → Space) (x : Space) (i : Fin n) :
    factor p i (lift p x) = height p x i :=
  congrArg (· + offset p x i) (mul_comm (rad p x) (total p x))

theorem near (off : ∀ i, x ≠ p i) : ∀ᶠ y in 𝓝 x, ∀ i, y ≠ p i :=
  eventually_all.mpr fun i => continuousAt_id.eventually_ne (off i)

variable [NeZero n]

theorem normal (q : Fin n → ℝ) (D : ℕ) (b : Space) (z : Z) (off : ∀ i, read z ≠ p i) :
    coef p z • (z - lift p (read z)) = axis (system p q D b z) := by
  apply Prod.ext
  · change coef p z • (z.1 - z.1) = 0
    rw [sub_self,smul_zero]
  ext u
  cases u
  change total p (read z) * (z.2 () + rad p (read z)) * (z.2 () - rad p (read z)) =
    total p (read z) * z.2 () ^ 2 - moment p (read z)
  rw [← JointGlobalRadius.square off]
  ring

theorem coef_pos (off : ∀ i, x ≠ p i) : 0 < coef p (lift p x) :=
  mul_pos (total_pos off) (add_pos (pos off) (pos off))

theorem denominator_pos (off : ∀ i, x ≠ p i) (D : ℕ) :
    0 < denominator p D (lift p x) :=
  prod_pos (s := univ) (f := fun i => factor p i (lift p x) ^ power D)
    fun i _ => pow_pos (by rw [factor_eq]; exact height_pos off i) _

theorem argument_eq (off : ∀ i, x ≠ p i) (i : Fin n) :
    JointGlobalFactors.defect p i (lift p x) = argument p x i * height p x i ^ 2 := by
  have tp := total_pos off
  have hp := height_pos off i
  rw [JointGlobalFactors.defect,factor_eq,argument,upper]
  change height p x i ^ 2 - dist x (p i)^2 * total p x ^ 2 = _
  field_simp

theorem term (off : ∀ i, x ≠ p i) (i : Fin n) (D k : ℕ) (hk : k ∈ range (D+1)) :
    JointGlobalFactors.defect p i (lift p x) ^ k * factor p i (lift p x) ^ (2*(D-k)) =
      height p x i ^ (2*D) * argument p x i ^ k := by
  have le : k ≤ D := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [argument_eq off,factor_eq,mul_pow,← pow_mul, mul_assoc,← pow_add,
    ← mul_add,Nat.add_sub_of_le le,mul_comm]

theorem numerator_eq (off : ∀ i, x ≠ p i) (D : ℕ) (i : Fin n) :
    numerator p D i (lift p x) = factor p i (lift p x)^power D * kernel p D x i := by
  have eq : numerator p D i (lift p x) =
      total p x ^ 3 * (height p x i ^ (2*D) * Conditioned.InvCube.truncation (D+1)
        (argument p x i)) := by
    rw [numerator,Conditioned.InvCube.truncation,mul_sum _ _ (height p x i ^ (2*D))]
    refine congrArg (total p x ^ 3 * ·) (sum_congr rfl fun k hk => ?_)
    rw [term off i D k hk,mul_left_comm]
  have hp := height_pos off i
  have tp := total_pos off
  rw [eq,factor_eq,kernel,upper,power,pow_add]
  field_simp

theorem entry_eq (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (D : ℕ) (i : Fin n) (k : Fin 3) :
    entry p q D i k (lift p x) = denominator p D (lift p x) *
      ((q i * kernel p D x i) • (x-p i) : Space) k := by
  have eq : factor p i (lift p x)^power D *
      partialProduct p D (univ.erase i) (lift p x) = denominator p D (lift p x) :=
    mul_prod_erase univ (fun j => factor p j (lift p x)^power D) (mem_univ i)
  rw [entry,numerator_eq off,← eq]
  change q i * (_ * _ * (x k - p i k)) = _ * (q i * kernel p D x i * (x k - p i k))
  ring

theorem along (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (D : ℕ) (b : Space) :
    system p q D b (lift p x) =
      row (denominator p D (lift p x) • (approx p q D x - b)) := by
  ext o
  rcases o with _|k
  · exact sub_eq_zero.mpr (JointGlobalRadius.square off)
  change (∑ i, entry p q D i k (lift p x)) - b k * denominator p D (lift p x) =
    denominator p D (lift p x) * (EuclideanSpace.proj k (approx p q D x) - b k)
  rw [approx,map_sum,mul_sub,mul_sum,mul_comm (b k)]
  exact congrArg (· - _) (sum_congr rfl fun i _ => entry_eq off q D i k)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalIdentity
