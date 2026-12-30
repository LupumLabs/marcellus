import Navier.StaggeredCapture.Energy

/-! A uniform acceleration is a pressure gradient along a walled axis.
On a periodic axis its mean is a genuine drive. -/

namespace Navier.StaggeredCapture

open Finset

set_option autoImplicit false
noncomputable section

variable {A C : Type}

namespace Walls

variable {m : Mesh A C} (w : Walls m)

/-- A linear potential need only have the prescribed gradient on moving
faces. Across the wall seam the cyclic difference can jump. -/
def Slope (p : C → ℝ) (b : A → ℝ) : Prop :=
  ∀ a i, w.cut a i = false → m.gradient p a i = b a

theorem slope_work [Fintype A] [Fintype C] {p : C → ℝ} {b : A → ℝ}
    (h : w.Slope p b) (u : A → C → ℝ) (closed : w.Closed u) :
    work u (fun a _ => b a) = -pairing p (m.divergence u) := by
  rw [← m.gradient_adjoint]
  refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
  cases hit : w.cut a i with
  | false => rw [h a i hit]
  | true => simp only [closed a i hit, zero_mul]

theorem hydrostatic [Fintype A] [Fintype C] {p : C → ℝ} {b : A → ℝ}
    (h : w.Slope p b) (u : A → C → ℝ) (closed : w.Closed u) (sol : m.Solenoidal u) :
    work u (fun a _ => b a) = 0 := by
  rw [w.slope_work h u closed]
  simp [pairing, show ∀ i, m.divergence u i = 0 from sol]

end Walls

variable [Fintype A] [DecidableEq A] (n : A → ℕ) [∀ a, NeZero (n a)]
  (g : A → ℝ) (walled : A → Bool) (b : A → ℝ)

/-- Measured from the first cell centre. -/
def potential (i : Cell n) : ℝ := ∑ a, (i a).val * (b a / g a)

theorem potential_slope (spacing : ∀ a, g a ≠ 0) (walls : ∀ a, walled a = false → b a = 0) :
    (box n g walled).Slope (potential n g b) b := by
  intro a i moving
  unfold Mesh.gradient difference potential
  rw [← sum_sub_distrib, sum_eq_single a]
  · change g a * ((i a).val * (b a / g a) -
      ((i a + -(Pi.single a (1 : Fin (n a)) : Cell n) a).val : ℝ) * (b a / g a)) = _
    rw [Pi.single_eq_same, ← sub_eq_add_neg]
    by_cases h : walled a = false
    · simp [walls a h]
    have nz : i a ≠ 0 := by
      simpa [box, Bool.eq_true_of_not_eq_false h] using moving
    have pos : 1 ≤ (i a).val := Nat.pos_of_ne_zero fun h0 => nz (Fin.ext h0)
    rw [Fin.val_sub_one_of_ne_zero nz, Nat.cast_sub pos, Nat.cast_one]
    change g a * _ = _
    calc
      _ = g a * (b a / g a) := by ring
      _ = _ := mul_div_cancel₀ _ (spacing a)
  · intro j _ h
    have same : (cartesian n g).prev a i j = i j := by
      change i j + -(Pi.single a (1 : Fin (n a)) : Cell n) j = i j
      simp [h]
    rw [same, sub_self]
  · simp

/-- Dropping an arbitrary constant vector on just the walled axes
preserves work for solenoidal velocities on every rectangular mesh. -/
theorem drop_uniform (spacing : ∀ a, g a ≠ 0) (u : A → Cell n → ℝ)
    (closed : (box n g walled).Closed u) (sol : (cartesian n g).Solenoidal u) :
    work u (fun a _ => if walled a then b a else 0) = 0 := by
  exact (box n g walled).hydrostatic
    (potential_slope n g walled (fun a => if walled a then b a else 0) spacing
      (fun a h => by simp [h])) u closed sol

end
end Navier.StaggeredCapture
