import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalBuild
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalField

/-! # Linear degree in the sites times the precision

Horner evaluation charges the defect denominator just once per
inverse-cube coefficient. The model, normalizer and every probe have
a common degree budget and are live on the open positive-height
half-space, regardless of the values of other displacement coordinates.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalCost

open RayRationalFrame RayRationalField RayRationalSource RayRationalOrder
open RayRationalBuild Conditioned.InvCube
set_option autoImplicit false
noncomputable section

abbrev Index (n : ℕ) := Fin 3 ⊕ Fin n ⊕ Fin n

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {f : Chart n}

def half (p : Fin n → Space) (f : Chart n) := {x | 0 < height p f x}

def probe (p : Fin n → Space) (q : Fin n → ℝ) (f : Chart n) :
    Index n → Space → ℝ
  | .inl k => angle p f k
  | .inr (.inl j) => RayRationalFrame.scale p f j
  | .inr (.inr j) => share p q f j

def degree (n d : ℕ) := 2^16*n*(d+1)

theorem horner {U : Set Space} {u : Space → ℝ} {b : ℕ} (h : Build U u b)
    (N : ℕ) (c : ℕ → ℝ) :
    Build U (fun x => ∑ j ∈ Finset.range N, c j * u x ^ j) (b*N) := by
  induction N generalizing c with
  | zero => simpa using fixed (U := U) 0
  | succ N ih =>
    have step := (fixed (c 0)).add (h.mul (ih fun j => c (j+1)))
    have eq (x) : ∑ j ∈ Finset.range (N+1), c j * u x ^ j =
        c 0 + u x * ∑ j ∈ Finset.range N, c (j+1) * u x ^ j := by
      rw [Finset.sum_range_succ',pow_zero,mul_one,add_comm,Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
    simp_rw [eq]
    exact step.raise (by rw [Nat.mul_succ]; omega)

theorem shift (a : Space) (k : Fin 3) : Build (half p f) (fun x => (x-a) k) 1 :=
  (coord k).sub (fixed (a k))

theorem t : Build (half p f) (height p f) 1 :=
  ((fixed (RayDial.sign f.2.2)).mul (shift (p f.1) f.2.1)).raise (by decide)

theorem h (j : Fin n) : Build (half p f) (lengthAt p f j) 1 :=
  ((fixed (dist (p f.1) (p j))).add ((fixed 3).mul t)).raise (by decide)

theorem quantity (j : Fin n) : Build (half p f) (amount p q f j) 4 :=
  (((fixed |q j|).mul t).div ((h j).pow 3)
    (fun _ hx => pow_ne_zero _ (length_pos hx j).ne')).raise (by decide)

theorem sum_cost : Build (half p f) (normalizer p q f) (n*4) := by
  have bound := RayRationalBuild.sum (fun j => quantity (p := p) (f := f) (q := q) j)
  rwa [Fintype.card_fin] at bound

theorem basic (j : Fin n) : Build (half p f) (defect p f j) 8 := by
  have dist2 : Build (half p f) (fun x => dist x (p j)^2) 6 := by
    simp_rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq]
    have b := RayRationalBuild.sum fun k => (shift (p := p) (f := f) (p j) k).pow 2
    rw [Fintype.card_fin] at b
    exact b
  exact (fixed 1).sub (dist2.div ((h j).pow 2) (fun _ hx => pow_ne_zero _
    (length_pos hx j).ne'))

theorem source (j : Fin n) (k : Fin 3) (d : ℕ) :
    Build (half p f) (lead p q f j k d) (4+8*(steps d+2)) :=
  (((fixed (q j)).mul (shift (p j) k)).div ((h j).pow 3)
    (fun _ hx => pow_ne_zero _ (length_pos hx j).ne')).mul (horner (basic j) _ coeff)

theorem total (k : Fin 3) (d : ℕ) :
    Build (half p f) (model p q f d k) (degree n d) := by
  have base := RayRationalBuild.sum fun j => source (p := p) (q := q) (f := f) j k d
  rw [Fintype.card_fin] at base
  apply base.raise
  rw [degree,mul_comm (2^16),mul_assoc,steps]
  exact Nat.mul_le_mul_left _ (by omega)

theorem probe_cost [NeZero n] (act : ∃ i, q i ≠ 0) (d : ℕ) (i : Index n) :
    Build (half p f) (probe p q f i) (degree n d) := by
  have pos := NeZero.pos n
  have up : 4+n*4 ≤ degree n d :=
    (show 4+n*4 ≤ 2^16*n by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  rcases i with k | j | j
  · exact ((shift (p f.1) k).div t (fun _ hx => ne_of_gt hx)).raise (by omega)
  · exact (t.div (h j) (fun _ hx => (length_pos hx j).ne')).raise (by omega)
  exact ((quantity j).div sum_cost (fun _ hx => (positive act hx).ne')).raise up

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalCost
