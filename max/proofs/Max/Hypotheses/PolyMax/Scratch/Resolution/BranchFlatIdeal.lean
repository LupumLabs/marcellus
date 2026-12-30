import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatCost

/-! # Pure powers in the ideal of a vector quadratic

A certificate for each pure power is a finite polynomial identity.
Only the total absolute coefficient cost matters. These identities
supply signed-moment control on arbitrary finite samples and a
quantitative lower bound for at least one coordinate on the sphere.
No assertion of necessity of the certificate is used.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatIdeal

open BranchFlatMoment BranchFlatCost Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v : ι → Space} {Q : Space → Space}
variable {m W : ℕ} {A : ℝ} {w : Space}

/-- A division identity with arbitrary monomial multipliers, paid in absolute value. -/
def Generated (Q : Space → Space) (m W : ℕ) : Prop :=
  ∀ j : Fin 3, ∃ (d : ℕ) (a : Fin d → ℝ) (b : Fin d → Index) (k : Fin d → Fin 3),
    (∑ l, |a l|) ≤ (2:ℝ)^W ∧ ∀ w : Space,
      w j ^ m = ∑ l, a l * (mon (b l) w * Q w (k l))

/-- The induced norm estimate, also usable with other explicit multiplier bounds. -/
def Control (Q : Space → Space) (m W : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] {v : ι → Space} {A : ℝ}, UnitBox v →
    (∀ j, Cost v (fun i => Q (v i) j) A) →
      ∀ j, Cost v (fun i => v i j ^ m) ((2:ℝ)^W * A)

theorem monomial (v : ι → Space) (b : Index) : Cost v (fun i => mon b (v i)) 1 := by
  refine ⟨zero_le_one,?_⟩
  intro u M _ all d
  rw [one_mul]
  apply le_trans _ (all (b+d))
  apply le_of_eq
  congr 1
  exact sum_congr rfl fun i _ => by rw [mon_add,mul_assoc]

theorem Generated.control (gen : Generated Q m W) : Control Q m W := by
  intro ι _ v A _ h j
  obtain ⟨d,a,b,k,price,eq⟩ := gen j
  have bound := total fun l => ((monomial v (b l)).mul (h (k l))).scale (a l)
  refine (bound.mono ?_).congr fun i => (eq (v i)).symm
  rw [one_mul,← sum_mul]
  exact mul_le_mul_of_nonneg_right price (h 0).pos

theorem large (unit : ‖w‖ = 1) : ∃ j, 1/2 ≤ |w j| := by
  by_contra! small
  have h (j : Fin 3) : |w j|^2 < (1/2:ℝ)^2 :=
    pow_lt_pow_left₀ (small j) (abs_nonneg _) (by decide)
  have t := sum_lt_sum_of_nonempty univ_nonempty (fun j _ => h j)
  have u := congrArg (· ^ 2) unit
  rw [EuclideanSpace.norm_sq_eq] at u
  simp only [Real.norm_eq_abs] at u
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,u] at t
  norm_num at t

/-- A quantitative lower bound at every unit direction. -/
theorem sphere (control : Control Q m W) (unit : ‖w‖ = 1) (low : ∀ j, |Q w j| ≤ A) :
    1 ≤ (2:ℝ)^(W+m) * A := by
  let v : Unit → Space := fun _ => w
  have box : UnitBox v := by
    intro _ j
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le w j).trans unit.le
  have h (j : Fin 3) : Cost v (fun i => Q (v i) j) A :=
    (constant (Q w j) v).mono (low j)
  obtain ⟨j,big⟩ := large unit
  have le : |w j ^ m| ≤ (2:ℝ)^W * A := (control box h j).point box ()
  rw [abs_pow] at le
  have lt := (pow_le_pow_left₀ (by norm_num) big m).trans le
  rw [div_pow,one_pow,div_le_iff₀ (by positivity)] at lt
  rw [pow_add]
  exact lt.trans_eq (by ring)

/-- Sample count without derivative, spacing or multiplicity assumptions. -/
theorem count (control : Control Q m W) (inj : Function.Injective v) (box : UnitBox v)
    (cost : ∀ j, Cost v (fun i => Q (v i) j) A) (small : (2:ℝ)^W * A < 1) :
    Fintype.card ι ≤ m^3 := BranchFlatCost.count inj box small (control box cost)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatIdeal
