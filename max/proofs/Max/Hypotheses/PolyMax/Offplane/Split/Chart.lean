import Max.Hypotheses.PolyMax.Offplane.Lone.Form

/-! # Rational inputs for critical points in a plane

Embed the rational plane in the first two coordinates of space. The third
coordinate direction is the unit normal. The quarter-turn of the vector
between two marked sites distinguishes the two open sides of their line.
A checked positive rational length is the actual Euclidean distance and
excludes a pole, including when an accompanying charge is zero.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Split.Chart

open Challenge Electrostatics Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

abbrev Point := ℚ × ℚ

def embed (x : Point) : Space := !₂[(x.1 : ℝ),x.2,0]

def normal : Space := !₂[0,0,1]

def transverse (a b : Point) := embed (a.2 - b.2,b.1 - a.1)

def side (a b x : Point) :=
  (b.1 - a.1) * (x.2 - a.2) - (b.2 - a.2) * (x.1 - a.1)

def squared (x y : Point) := (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2

theorem injective : Function.Injective embed := by
  intro x y h
  have e := congrArg (fun z : Space => z 0) h
  have f := congrArg (fun z : Space => z 1) h
  exact Prod.ext (by simpa [embed] using e) (by simpa [embed] using f)

theorem norm_sq (u : Space) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp [Fin.sum_univ_three,sq]

theorem vertical (u : Space) : ⟪normal,u⟫ = u 2 := by
  simp [normal,PiLp.inner_apply,Fin.sum_univ_three]

theorem unit : ‖normal‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_sq]
  simp [normal]

theorem flat (x : Point) : ⟪normal,embed x⟫ = 0 := by rw [vertical]; rfl

theorem orientation (a b x : Point) :
    ⟪transverse a b, embed x - embed a⟫ = (side a b x : ℝ) := by
  simp [transverse,embed,PiLp.inner_apply,Fin.sum_univ_three,side]
  ring

theorem perp (a b : Point) : ⟪transverse a b, embed b - embed a⟫ = 0 := by
  rw [orientation]
  simp [side,mul_comm]

theorem linear (x y : Point) (u : Space) :
    ⟪embed x - embed y,u⟫ =
      ((x.1-y.1 : ℚ) : ℝ) * u 0 + ((x.2-y.2 : ℚ) : ℝ) * u 1 := by
  simp [embed,PiLp.inner_apply,Fin.sum_univ_three,mul_comm]

variable {x : Point} {n : ℕ} {p : Fin n → Point} {r : Fin n → ℚ}

/-- Distances certified without any square roots. -/
def Lengths (p : Fin n → Point) (x : Point) (r : Fin n → ℚ) : Prop :=
  ∀ i, 0 < r i ∧ squared x (p i) = r i ^ 2

theorem length (h : Lengths p x r) (i : Fin n) : dist (embed x) (embed (p i)) = r i := by
  have pos : 0 < (r i : ℝ) := by exact_mod_cast (h i).1
  apply (sq_eq_sq₀ dist_nonneg pos.le).mp
  rw [dist_eq_norm,norm_sq]
  simpa [embed,squared] using congrArg (fun t : ℚ => (t : ℝ)) (h i).2

theorem away (h : Lengths p x r) (i : Fin n) : embed x ≠ embed (p i) := by
  apply dist_pos.mp
  rw [length h]
  exact_mod_cast (h i).1

end
end Max.Hypotheses.PolyMax.Offplane.Split.Chart
