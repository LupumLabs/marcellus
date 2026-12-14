import Mhd.Kyp.Hall.Locality.DualWeak

/-!
# A weak KYP obstruction with surjective state and velocity maps

Both left maps are the difference x₀ - x₁. Both right maps are the
identity. All harmonic tests have cost zero. A storage coefficient can
only add a multiple of the squared difference to the left cost, leaving
its product with the sum uncontrolled. An exact formula quantifies the
growth of the coefficient under diagonal regularization.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Dual.Example
noncomputable section

open Matrix

def A : Matrix Unit (Fin 2) ℝ := Matrix.of fun _ => ![1,-1]
def D : Matrix Unit Unit ℝ := Matrix.of fun _ _ => 1
def p : Fin 2 → ℝ := ![1,-1]
def q : Unit → ℝ := fun _ => 1

theorem onto : Function.Surjective A.mulVec ∧ Function.Surjective D.mulVec := by
  constructor
  · intro u
    exact ⟨![u (),0],by ext k; cases k; simp [A,mulVec,dotProduct,Fin.sum_univ_two]⟩
  intro u
  exact ⟨u,by ext k; cases k; simp [D,mulVec,dotProduct]⟩

private theorem zero_cost (x : Fin 2 → ℝ) (y : Unit → ℝ)
    (hx : x 0 - x 1 = 0) (hy : y () = 0) : cost p x + cost q y = 0 := by
  simp [cost,p,q,Fin.sum_univ_two,sub_eq_zero.mp hx,hy]

/-- Finite and infinite harmonics all have zero cost. -/
theorem harmonic : HarmonicNonneg A A D D p q := by
  constructor
  · intro x y w hb hc
    have hb' := congrFun hb ()
    have hc' := congrFun hc ()
    simp [A,D,mulVec,dotProduct,Fin.sum_univ_two,← sub_eq_add_neg] at hb' hc'
    have hx : x 0 - x 1 = 0 := by
      apply mul_left_cancel₀ (show 1 + w^2 ≠ 0 by positivity)
      linarith only [hb',congrArg (w * ·) hc']
    exact (zero_cost x y hx (by rw [hx] at hc'; simpa using hc')).ge
  intro x y ha hd
  apply le_of_eq
  symm
  apply zero_cost
  · simpa [A,mulVec,dotProduct,Fin.sum_univ_two,← sub_eq_add_neg] using congrFun ha ()
  simpa [D,mulVec,dotProduct] using congrFun hd ()

/-- Fixing the difference leaves the sum free to defeat any candidate. -/
theorem no_storage : ¬ WeakStorage A A D D p q := by
  rintro ⟨S,hS⟩
  have h := hS ![-S () ()/2,-S () ()/2-1] 0
  simp [cost,p,q,exchange,A,D,mulVec,dotProduct,Fin.sum_univ_two] at h
  linarith only [h]

private theorem complete (S : Matrix Unit Unit ℝ) (ε : ℝ)
    (x : Fin 2 → ℝ) (y : Unit → ℝ) :
    2*ε*(cost (regular p ε) x + cost (regular q ε) y + exchange A A D D S x y) =
    (ε*(x 0+x 1)+(x 0-x 1))^2 + (2*ε*S () ()+ε^2-1)*(x 0-x 1)^2 +
      ((2*ε*S () ()+ε^2-1)+(1+ε)^2)*(y ())^2 := by
  simp [cost,regular,p,q,exchange,A,D,mulVec,dotProduct,Fin.sum_univ_two]
  ring

/-- The infimum storage coefficient grows like 1/(2ε). -/
theorem regular_iff (S : Matrix Unit Unit ℝ) {ε : ℝ} (he : 0 < ε) :
    (∀ x y, (x ≠ 0 ∨ y ≠ 0) →
      0 < cost (regular p ε) x + cost (regular q ε) y + exchange A A D D S x y) ↔
    1 - ε^2 < 2*ε*S () () := by
  constructor
  · intro h
    have hx : ![ε-1,-ε-1] ≠ (0 : Fin 2 → ℝ) := by
      intro hz
      have h1 := congrFun hz 1
      change -ε-1 = 0 at h1
      linarith
    have hp := h ![ε-1,-ε-1] 0 (.inl hx)
    simp [cost,regular,p,q,exchange,A,D,mulVec,dotProduct,Fin.sum_univ_two] at hp
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*ε by positivity)
    linarith only [hp]
  intro hs x y hn
  have hd : 0 < 2*ε*S () ()+ε^2-1 := by linarith
  apply pos_of_mul_pos_right _ (show 0 ≤ 2*ε by positivity)
  rw [complete]
  by_cases hy : y () = 0
  · rw [hy]
    by_cases hx : x 0 - x 1 = 0
    · have hx1 : x 1 ≠ 0 := by
        intro hz
        apply hn.elim
        · exact fun h => h (by ext i; fin_cases i <;> simp [sub_eq_zero.mp hx,hz])
        exact fun h => h (by ext i; cases i; exact hy)
      have hsum : x 0 + x 1 ≠ 0 := by
        rw [sub_eq_zero.mp hx,← two_mul]
        exact mul_ne_zero two_ne_zero hx1
      rw [hx,add_zero]
      positivity
    have : 0 < (x 0-x 1)^2 := sq_pos_of_ne_zero hx
    positivity
  have : 0 < (y ())^2 := sq_pos_of_ne_zero hy
  positivity

end
end Mhd.Kyp.Hall.Model.Cycle.Dual.Example
