import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalFactors

/-! # Clear all the denominators on the same radius graph -/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalClear

open Electrostatics JointGlobalRadius JointGlobalGraph
  JointGlobalDegree JointGlobalFactors Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

def power (D : ℕ) := 2*D+3
def span (n D : ℕ) := n * power D + 1

def numerator (p : Fin n → Space) (D : ℕ) (i : Fin n) (z : Z) :=
  total p (read z)^3 * ∑ k ∈ range (D+1),
    Conditioned.InvCube.coeff k * (defect p i z ^ k * factor p i z ^ (2*(D-k)))

def partialProduct (p : Fin n → Space) (D : ℕ) (T : Finset (Fin n)) (z : Z) :=
  ∏ i ∈ T, factor p i z ^ power D

def denominator (p : Fin n → Space) (D : ℕ) (z : Z) := partialProduct p D univ z

def entry (p : Fin n → Space) (q : Fin n → ℝ) (D : ℕ) (i : Fin n) (k : Fin 3) (z : Z) :=
  q i * (numerator p D i z * partialProduct p D (univ.erase i) z * (z.1 k - p i k))

def system (p : Fin n → Space) (q : Fin n → ℝ) (D : ℕ) (b : Space) (z : Z) : Y :=
  fun o => o.elim (equation p z) fun k =>
    (∑ i, entry p q D i k z) - b k * denominator p D z

theorem partial_low (p : Fin n → Space) (D : ℕ) (T : Finset (Fin n)) :
    Low (T.card * power D * size n) (T.card * power D) (partialProduct p D T) := by
  have h := product T (fun i z => factor p i z ^ power D)
    (fun i _ => (JointGlobalFactors.scale p i).pow (power D))
  rw [mul_one,← mul_assoc] at h
  exact h

theorem denominator_low (p : Fin n → Space) (D : ℕ) :
    Low (n * power D * size n) (n * power D) (denominator p D) := by
  have h := partial_low p D univ
  rw [card_univ,Fintype.card_fin] at h
  exact h

theorem term_low (p : Fin n → Space) (D : ℕ) (i : Fin n) (k : ℕ) (hk : k ∈ range (D+1)) :
    Low (2*D*size n) (2*D) (fun z => Conditioned.InvCube.coeff k *
      (defect p i z ^ k * factor p i z ^ (2*(D-k)))) := by
  have h := (((difference p i).pow k).mul ((JointGlobalFactors.scale p i).pow (2*(D-k)))).scale
    (Conditioned.InvCube.coeff k)
  have eq : k + (D-k) = D := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))
  rw [show k*(2*size n) + 2*(D-k)*size n = 2*D*size n by
        linear_combination (2*size n)*eq,
      show k*2 + 2*(D-k)*1 = 2*D by omega] at h
  exact h

theorem numerator_low (p : Fin n → Space) (D : ℕ) (i : Fin n) :
    Low (power D * size n) (power D) (numerator p D i) := by
  have h := ((JointGlobalFactors.sum p).pow 3).mul (sums (range (D+1))
    (fun k z => Conditioned.InvCube.coeff k * (defect p i z ^ k * factor p i z ^ (2*(D-k))))
    (term_low p D i))
  refine h.raise ?_ ?_
  · rw [power,add_mul]
    unfold size
    omega
  unfold power
  omega

theorem entry_low (p : Fin n → Space) (q : Fin n → ℝ) (D : ℕ) (i : Fin n) (k : Fin 3) :
    Low (span n D * size n) (span n D) (entry p q D i k) := by
  have h := partial_low p D (univ.erase i)
  rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] at h
  have e := (((numerator_low p D i).mul h).mul ((spatial k).sub (const 1 0 (p i k)))).scale
    (q i)
  have eq : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.zero_lt_of_lt i.isLt)
  rw [show power D * size n + (n-1)*power D * size n = n*power D * size n by
        linear_combination power D * size n * eq,
      show power D + (n-1)*power D = n*power D by linear_combination power D * eq] at e
  refine e.raise ?_ (Nat.le_succ _)
  rw [span,add_mul,one_mul]
  exact Nat.add_le_add_left (by unfold size; omega) _

theorem force_low (p : Fin n → Space) (q : Fin n → ℝ) (D : ℕ) (b : Space) (k : Fin 3) :
    Low (span n D * size n) (span n D) (fun z => system p q D b z (some k)) := by
  have h := sums univ (fun i => entry p q D i k) (fun i _ => entry_low p q D i k)
  have le : n * power D ≤ span n D := Nat.le_succ _
  exact h.sub (((denominator_low p D).scale (b k)).raise (Nat.mul_le_mul_right _ le) le)

theorem smooth (p : Fin n → Space) (q : Fin n → ℝ) (D : ℕ) (b : Space) :
    ContDiff ℝ 1 (system p q D b) := by
  apply contDiff_pi.mpr
  rintro (_|k)
  · exact Bidegree.smooth (radial_row p)
  exact Bidegree.smooth (force_low p q D b k)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalClear
