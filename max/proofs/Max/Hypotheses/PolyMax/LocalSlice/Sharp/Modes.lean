import Max.Hypotheses.PolyMax.LocalSlice.Sharp.Grid
import Max.Hypotheses.PolyMax.Realization.Expansion

/-! # Even interpolants on the shared support

A monic polynomial isolating a cosine proves that no weight of the
highest mode vanishes. The two copies have the same sign at the poles.
-/

namespace Max.Hypotheses.PolyMax.LocalSlice.Sharp

open Realization Electrostatics HarmonicJet Finset Polynomial
open scoped RealInnerProductSpace ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {k d : ℕ}

private theorem active {ι : Type*} [Fintype ι] (a w : ι → ℝ)
    (card : Fintype.card ι = d+1)
    (low : ∀ j < d, ∑ i, w i * a i ^ j = 0)
    (top : ∑ i, w i * a i ^ d ≠ 0) (l : ι) : w l ≠ 0 := by
  classical
  intro h
  let P : ℝ[X] := ∏ i ∈ univ.erase l, (X - C (a i))
  have deg : P.natDegree = d := by
    simp [P, card_erase_of_mem (mem_univ l), card]
  have monic : P.coeff d = 1 := by
    rw [← deg]
    exact (monic_prod_X_sub_C a _).coeff_natDegree
  have zero : ∑ i, w i * P.eval (a i) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : i = l
    · simp [hi, h]
    rw [show P.eval (a i) = 0 by
      rw [eval_prod]
      exact prod_eq_zero (mem_erase.mpr ⟨hi, mem_univ i⟩) (by simp), mul_zero]
  simp_rw [eval_eq_sum_range, deg, sum_range_succ, mul_add, monic, one_mul] at zero
  rw [sum_add_distrib, show ∑ i, w i * (∑ j ∈ range d, P.coeff j * a i ^ j) = 0 by
    simp_rw [mul_sum, mul_left_comm (w _) (P.coeff _)]
    rw [sum_comm]
    exact sum_eq_zero fun j hj => by rw [← mul_sum, low j (mem_range.mp hj), mul_zero],
    zero_add] at zero
  exact top zero

def phase (i : Fin 3) (d : ℕ) (x : Space) : ℝ := (plane i 1 (fun j => x j) ^ d).re

structure Mode (k d : ℕ) where
  w : RingNodes k → ℝ
  even : ∀ i, w (reverse i) = w i
  low : ∀ x : Space, ∀ j < d, ∑ i, w i * ⟪x, circle i⟫ ^ j = 0
  top : ∀ x : Space, ∑ i, w i * ⟪x, circle i⟫ ^ d = phase 0 d x

theorem mode (hd : d ≤ k+1) : Nonempty (Mode k d) := by
  have size : 2*d < Fintype.card (RingNodes k) := by
    simp [RingNodes, Wing]
    omega
  obtain ⟨w, low, top⟩ := Modes.on_circle circle_injective circle_unit
    (show (0 : Fin 3) ≠ 1 by decide) (fun _ => Modes.flat _ _ _) size 1
  let u i := (w i + w (reverse i)) / 2
  have sum (x : Space) (j : ℕ) :
      ∑ i, u i * ⟪x, circle i⟫ ^ j =
        ((∑ i, w i * ⟪x, circle i⟫ ^ j) + ∑ i, w i * ⟪mirror x, circle i⟫ ^ j) / 2 := by
    rw [← Equiv.sum_comp (reverse_sq.toPerm reverse) (fun i => w i * ⟪mirror x, circle i⟫ ^ j),
      ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun i _ => ?_
    change u i * _ = (_ + w (reverse i) * ⟪mirror x, circle (reverse i)⟫ ^ j) / 2
    rw [circle_reverse, mirror_inner, mirror_mirror]
    unfold u
    ring
  refine ⟨u, fun i => by simp [u, reverse_sq i, add_comm],
    fun x j hj => by rw [sum, low x j hj, low _ j hj]; norm_num, fun x => ?_⟩
  have e : plane 0 1 (fun r => mirror x r) = conj (plane 0 1 (fun r => x r)) := by
    simp [plane_apply, mirror]
  rw [sum, top, top, e, one_mul, one_mul, ← map_pow (starRingEnd ℂ), Complex.conj_re, phase]
  ring

private def representative : Option (Option (Fin k)) → RingNodes k
  | none => .inl true
  | some none => .inr none
  | some (some i) => .inr (some (i,true))

theorem Mode.nonzero (m : Mode k (k+1)) (i : RingNodes k) : m.w i ≠ 0 := by
  let a (l : Option (Option (Fin k))) := circle (representative l) 0
  let b (l : Option (Option (Fin k))) := if l = some none then 1 else (2 : ℝ)
  let u (l : Option (Option (Fin k))) := b l * m.w (representative l)
  let e : Space := EuclideanSpace.single 0 1
  have same (j : RingNodes k) (d : ℕ) :
      m.w (reverse j) * (circle (reverse j) 0)^d = m.w j * (circle j 0)^d := by
    rw [m.even, circle_reverse]
    rfl
  have sum (d : ℕ) : ∑ l, u l * a l ^ d = ∑ j, m.w j * ⟪e, circle j⟫^d := by
    simp only [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool,
      e, EuclideanSpace.inner_single_left, map_one, one_mul]
    have pole_eq := same (.inl true) d
    change m.w (.inl false) * (circle (.inl false) 0)^d = _ at pole_eq
    rw [pole_eq]
    congr 1
    · simp [u, a, b, representative, two_mul, add_mul]
    congr 1
    · simp [u, a, b, representative]
    refine sum_congr rfl fun j _ => ?_
    have eq := same (.inr (some (j,true))) d
    change m.w (.inr (some (j,false))) * (circle (.inr (some (j,false))) 0)^d = _ at eq
    rw [eq]
    simp [u, a, b, representative, two_mul, add_mul]
  have nz : ∀ l, u l ≠ 0 := by
    refine active a u (by simp : Fintype.card (Option (Option (Fin k))) = k+1+1)
      (fun j hj => by rw [sum, m.low e j hj]) ?_
    rw [sum, m.top]
    simp [phase, plane_apply, e]
  have rep (l : Option (Option (Fin k))) := right_ne_zero_of_mul (nz l)
  rcases i with (b | _ | ⟨i,b⟩)
  · cases b
    · exact m.even (.inl true) ▸ rep none
    · exact rep none
  · exact rep (some none)
  cases b
  · exact m.even (.inr (some (i,true))) ▸ rep (some (some i))
  · exact rep (some (some i))

def Mode.weights (m : Mode k d) (β : ℝ) : Nodes k → ℝ
  | .inl b => (1+β) * m.w (.inl b)
  | .inr (.inl w) => m.w (.inr w)
  | .inr (.inr w) => β * m.w (.inr w)

theorem Mode.weights_even (m : Mode k d) (β : ℝ) (i : Nodes k) :
    m.weights β (reflect i) = m.weights β i := by
  rcases i with (b | w | w)
  · exact congrArg ((1+β) * ·) (m.even (.inl b))
  · exact m.even (.inr w)
  · exact congrArg (β * ·) (m.even (.inr w))

theorem Mode.weights_ne (m : Mode k (k+1)) {β : ℝ} (pos : 0 < β) (i : Nodes k) :
    m.weights β i ≠ 0 := by
  rcases i with (b | w | w)
  · exact mul_ne_zero (by positivity : 1+β ≠ 0) (m.nonzero _)
  · exact m.nonzero _
  · exact mul_ne_zero pos.ne' (m.nonzero _)

theorem Mode.test (m : Mode k d) (β : ℝ) (x : Space) (j : ℕ) :
    ∑ i, m.weights β i * ⟪x, nodes i⟫ ^ j =
      ∑ i, m.w i * ⟪x, circle i⟫ ^ j + β * ∑ i, m.w i * ⟪exchange x, circle i⟫ ^ j := by
  simp only [Fintype.sum_sum_type, weights, nodes, ← exchange_inner, pole, mul_add,
    mul_sum, mul_assoc, add_mul, one_mul, sum_add_distrib]
  ring

def wave (β : ℝ) (d : ℕ) (x : Space) : ℝ := phase 0 d x + β * phase 2 d x

theorem Mode.test_top (m : Mode k d) (β : ℝ) (x : Space) :
    ∑ i, m.weights β i * ⟪x, nodes i⟫ ^ d = wave β d x := by
  rw [m.test, m.top, m.top]
  rfl

end
end Max.Hypotheses.PolyMax.LocalSlice.Sharp
