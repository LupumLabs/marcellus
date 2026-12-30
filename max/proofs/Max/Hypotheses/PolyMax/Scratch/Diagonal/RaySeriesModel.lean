import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesFrame

/-! # Rational field models normalized by a selected signed moment

Each model has n scalar defects and 3n signed ratios as auxiliary
tests. Their denominators and all three components of the truncated
field have a common polynomial degree bound.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesModel

open RaySeriesFrame RayRationalFrame RayRationalBuild RaySeriesPower
open JointProbe Conditioned.InvCube RaySeriesCost Finset
set_option autoImplicit false
noncomputable section

abbrev Slot (n : ℕ) := Fin n ⊕ Row n

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {f : Chart n}
  {x : Space} {a : Key n} {d : ℕ}

def patch (p : Fin n → Space) (q : Fin n → ℝ) (a : Key n) :=
  {x | 0 < height p a.1 x ∧ 0 < pivot p q a x}

def probe (p : Fin n → Space) (q : Fin n → ℝ) (a : Key n) : Slot n → Space → ℝ
  | .inl j => defect p a.1 j
  | .inr r => fun x => moment p q a.1 r x / pivot p q a x

def lead (p : Fin n → Space) (q : Fin n → ℝ) (f : Chart n) (d : ℕ)
    (k : Fin 3) (x : Space) :=
  ∑ j, factor p q f k j x * truncation (depth n d+1) (defect p f j x)

def degree (n d : ℕ) := 2^16*n*(n+d+1)

theorem restrict {V U : Set Space} {g : Space → ℝ} (h : Build U g d)
    (sub : V ⊆ U) : Build V g d := by
  obtain ⟨A,low,ok⟩ := h
  exact ⟨A,low,fun y hy => ok y (sub hy)⟩

theorem cost (k : Fin 3) (j : Fin n) :
    Build (RayRationalCost.half p f) (factor p q f k j) 4 :=
  ((fixed (q j)).mul (RayRationalCost.shift (p j) k)).div ((RayRationalCost.h j).pow 3)
    (fun _ hx => pow_ne_zero _ (length_pos hx j).ne')

theorem moment_cost (r : Row n) :
    Build (RayRationalCost.half p f) (moment p q f r) (n*(4+8*n)) := by
  have h := RayRationalBuild.sum fun j => (cost (p := p) (q := q) (f := f) r.1 j).mul
    ((RayRationalCost.basic j).pow (r.2.val+1))
  rw [Fintype.card_fin] at h
  exact h.raise (Nat.mul_le_mul_left _ (by omega))

theorem pivot_cost :
    Build (RayRationalCost.half p a.1) (pivot p q a) (n*(4+8*n)) :=
  ((fixed (RayDial.sign a.2.2)).mul (moment_cost a.2.1)).raise (zero_add _).le

theorem enough (n d : ℕ) : n*(4+8*n)+n*(4+8*n) ≤ degree n d := by
  rw [degree,mul_comm (2^16),mul_assoc,← mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

theorem source (d : ℕ) (k : Fin 3) :
    Build (RayRationalCost.half p f) (lead p q f d k) (degree n d) := by
  have h := RayRationalBuild.sum fun j => (cost (p := p) (q := q) (f := f) k j).mul
    (RayRationalCost.horner (RayRationalCost.basic j) (depth n d + 1) coeff)
  rw [Fintype.card_fin] at h
  apply h.raise
  rw [degree,mul_comm (2^16),mul_assoc,depth]
  exact Nat.mul_le_mul_left _ (by omega)

theorem test [NeZero n] (d : ℕ) (i : Slot n) : Build (patch p q a) (probe p q a i)
    (degree n d) := by
  have sub : patch p q a ⊆ RayRationalCost.half p a.1 := fun _ h => h.1
  rcases i with j|r
  · have lo : 1 ≤ n := NeZero.pos n
    apply (restrict (RayRationalCost.basic j) sub).raise
    exact (show 8 ≤ 2^16*n by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  exact ((restrict (moment_cost r) sub).div (restrict pivot_cost sub)
    (fun _ hx => hx.2.ne')).raise (enough n d)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesModel
