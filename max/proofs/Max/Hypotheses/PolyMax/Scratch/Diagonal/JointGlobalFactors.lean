import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalDegree

/-! # The polynomial radius equation and site denominators -/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalFactors

open Electrostatics JointGlobalRadius JointGlobalScale JointGlobalGraph JointGlobalDegree Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

def base (n : ℕ) := n * ((order n + 1)*2)
def size (n : ℕ) := base n + 2

def equation (p : Fin n → Space) (z : Z) :=
  total p (read z) * z.2 () ^ 2 - moment p (read z)

def factor (p : Fin n → Space) (i : Fin n) (z : Z) :=
  z.2 () * total p (read z) + offset p (read z) i

def defect (p : Fin n → Space) (i : Fin n) (z : Z) :=
  factor p i z ^ 2 - dist (read z) (p i)^2 * total p (read z)^2

theorem square (a : Space) : Low 2 0 (fun z => dist (read z) a ^ 2) := by
  have h (i : Fin 3) (_ : i ∈ univ) :
      Low 2 0 (fun z => (z.1 i - a i)^2) := ((spatial i).sub (const _ _ _)).pow 2
  simp only [EuclideanSpace.dist_sq_eq,Real.dist_eq,sq_abs]
  exact sums univ (fun i z => (z.1 i - a i)^2) h

theorem weight (p : Fin n → Space) (i : Fin n) :
    Low (base n) 0 (fun z => mass p (read z) i) := by
  have h := product (univ.erase i) (fun j z => (dist (read z) (p j)^2)^(order n+1))
    (fun j _ => (square (p j)).pow (order n+1))
  rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,mul_zero,mul_zero] at h
  exact h.raise (Nat.mul_le_mul_right _ (Nat.sub_le ..)) le_rfl

theorem sum (p : Fin n → Space) : Low (base n) 0 (fun z => total p (read z)) :=
  sums univ (fun i z => mass p (read z) i) fun i _ => weight p i

theorem mean (p : Fin n → Space) (i : Fin n) :
    Low (base n) 0 (fun z => offset p (read z) i) := by
  exact sums univ (fun j z => mass p (read z) j * dist (p j) (p i))
    fun j _ => by
      have h := (weight p j).mul (const 0 0 (dist (p j) (p i)))
      exact h

theorem radial_row (p : Fin n → Space) : Low (size n) 2 (equation p) := by
  have h : Low (size n) 0 (fun z => moment p (read z)) :=
    sums univ (fun i z => mass p (read z) i * dist (read z) (p i)^2)
      fun i _ => by
        have h := (weight p i).mul (square (p i))
        exact h
  exact (((sum p).mul (radial.pow 2)).raise (Nat.le_add_right _ 2) (by decide)).sub
    (h.raise le_rfl (by decide))

theorem scale (p : Fin n → Space) (i : Fin n) : Low (size n) 1 (factor p i) :=
  ((radial.mul (sum p)).raise (by simp [size]) (by decide)).add
    ((mean p i).raise (Nat.le_add_right _ _) (by decide))

theorem difference (p : Fin n → Space) (i : Fin n) :
    Low (2*size n) 2 (defect p i) := by
  refine ((scale p i).pow 2).sub (((square (p i)).mul ((sum p).pow 2)).raise ?_ (by decide))
  unfold size
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalFactors
