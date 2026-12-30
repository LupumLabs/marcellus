import Max.Hypotheses.PolyMax.Basic
import Max.Hypotheses.Electrostatics.HarmonicJetTerm
import Mathlib.LinearAlgebra.Lagrange

/-! # Exact extraction of a planar harmonic mode

On the unit circle the conjugate coordinate is the reciprocal.
Multiplying the Laurent polynomial for a height power by z^d gives
a polynomial of degree at most 2d. Its constant term extracts exactly
the requested harmonic when the height power has degree d.
-/

namespace Max.Hypotheses.PolyMax.Realization.Modes

open Electrostatics Complex Polynomial Finset
open scoped RealInnerProductSpace ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {i j : Fin 3} {x u : Space} {k d : ℕ}

def OnPlane (i j : Fin 3) (u : Space) : Prop :=
  ∀ a : Fin 3, a ≠ i → a ≠ j → u a = 0

def coord (i j : Fin 3) (u : Space) : ℂ := u i + I * u j

private theorem split (ne : i ≠ j) (hu : OnPlane i j u) :
    u = EuclideanSpace.single i (u i) + EuclideanSpace.single j (u j) := by
  ext a
  by_cases hi : a = i
  · subst a
    simp [ne]
  by_cases hj : a = j
  · subst a
    simp [Ne.symm ne]
  simp [hu a hi hj, hi, hj]

private theorem dot_coord (ne : i ≠ j) (hu : OnPlane i j u) (x : Space) :
    ⟪x,u⟫ = x i * u i + x j * u j := by
  calc
    _ = ⟪x,EuclideanSpace.single i (u i) + EuclideanSpace.single j (u j)⟫ :=
      congrArg (⟪x,·⟫) (split ne hu)
    _ = _ := by simp [inner_add_right, EuclideanSpace.inner_single_right, mul_comm]

theorem coord_inj {v : Space} (ne : i ≠ j) (hu : OnPlane i j u)
    (hv : OnPlane i j v) (e : coord i j u = coord i j v) : u = v := by
  have hi : u i = v i := by simpa [coord] using congrArg Complex.re e
  have hj : u j = v j := by simpa [coord] using congrArg Complex.im e
  exact (split ne hu).trans (by rw [hi, hj]; exact (split ne hv).symm)

theorem coord_mul_conj (ne : i ≠ j) (hu : OnPlane i j u) (unit : ‖u‖ = 1) :
    coord i j u * conj (coord i j u) = 1 := by
  have a : u i ^ 2 + u j ^ 2 = 1 := by
    rw [sq, sq, ← dot_coord ne hu, real_inner_self_eq_norm_sq, unit, one_pow]
  rw [Complex.mul_conj]
  simpa [Complex.normSq_apply, coord, sq] using congrArg Complex.ofReal a

theorem coord_inner (ne : i ≠ j) (hu : OnPlane i j u) (x : Space) :
    2 * (⟪x,u⟫ : ℂ) =
      coord i j x * conj (coord i j u) + conj (coord i j x) * coord i j u := by
  rw [dot_coord ne hu]
  apply Complex.ext <;> simp [coord] <;> ring

private theorem identity (ne : i ≠ j) (hu : OnPlane i j u) (unit : ‖u‖ = 1) (x : Space) :
    coord i j x + conj (coord i j x) * coord i j u ^ 2 =
      coord i j u * (2 * (⟪x,u⟫ : ℂ)) := by
  rw [coord_inner ne hu]
  linear_combination -coord i j x * coord_mul_conj ne hu unit

private def kernel (d k : ℕ) (a : ℂ) : ℂ[X] :=
  X ^ (d-k) * (C a + C (conj a) * X ^ 2)^k

private theorem degree_bound (hk : k ≤ d) (a : ℂ) :
    (kernel d k a).natDegree ≤ 2*d := by
  have q : (C a + C (conj a) * X ^ 2).natDegree ≤ 2 :=
    natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le ..).trans (by simp))
  apply (natDegree_mul_le_of_le (natDegree_X_pow (R := ℂ) (d-k)).le
    (natDegree_pow_le.trans (Nat.mul_le_mul_left k q))).trans
  omega

private theorem sample (ne : i ≠ j) (hu : OnPlane i j u) (unit : ‖u‖ = 1)
    (hk : k ≤ d) (x : Space) :
    (kernel d k (coord i j x)).eval (coord i j u) =
      coord i j u ^ d * (2:ℂ)^k * (⟪x,u⟫:ℂ)^k := by
  simp only [kernel, eval_mul, eval_add, eval_pow, eval_C, eval_X]
  rw [identity ne hu unit, mul_pow, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk,
    mul_assoc]

/-- The real part of the weighted evaluation at the center. -/
def sampleWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ℕ) (c : ℂ) (z : ι → ℂ) (l : ι) :=
  (c * 2^d * (Lagrange.basis univ z l).eval 0 * z l ^ d).re

theorem sampleWeight_exact {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → Space}
    (hp : Function.Injective p) (unit : ∀ l, ‖p l‖ = 1) (ne : i ≠ j)
    (plane : ∀ l, OnPlane i j (p l)) (size : 2*d < Fintype.card ι) (c : ℂ) :
    let w := sampleWeight d c (coord i j ∘ p)
    (∀ x : Space, ∀ k < d, ∑ l, w l * ⟪x,p l⟫^k = 0) ∧
      ∀ x : Space, ∑ l, w l * ⟪x,p l⟫^d =
        (c * HarmonicJet.plane i j (fun r => x r)^d).re := by
  let z l := coord i j (p l)
  have inj : Set.InjOn z ↑(univ : Finset ι) :=
    fun a _ b _ h => hp (coord_inj ne (plane a) (plane b) h)
  let L l := (Lagrange.basis univ z l).eval 0
  have at_zero (P : ℂ[X]) (hd : P.natDegree ≤ 2*d) :
      P.eval 0 = ∑ l, L l * P.eval (z l) := by
    have ht : P.degree < ↑(univ : Finset ι).card := by
      rw [card_univ]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast hd.trans_lt size)
    conv_lhs => rw [Lagrange.eq_interpolate inj ht, Lagrange.interpolate_apply, eval_finsetSum]
    exact sum_congr rfl fun _ _ => by rw [eval_mul, eval_C, mul_comm]
  let w := sampleWeight d c (coord i j ∘ p)
  have transfer (x : Space) (k : ℕ) (hk : k ≤ d) :
      ∑ l, w l * ⟪x,p l⟫^k = (c * 2^d / 2^k * (kernel d k (coord i j x)).eval 0).re := by
    rw [at_zero _ (degree_bound hk _), Finset.mul_sum, Complex.re_sum]
    refine sum_congr rfl fun l _ => ?_
    have he : c * 2^d / 2^k * (L l * (kernel d k (coord i j x)).eval (z l)) =
        c * 2^d * L l * z l ^ d * ((⟪x,p l⟫^k : ℝ) : ℂ) := by
      unfold z
      rw [sample ne (plane l) (unit l) hk, ofReal_pow]
      field_simp
    rw [he, Complex.mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    rfl
  refine ⟨fun x k hk => ?_, fun x => ?_⟩
  · rw [transfer x k hk.le]
    simp [kernel, zero_pow (Nat.sub_pos_of_lt hk).ne']
  rw [transfer x d le_rfl]
  rw [mul_div_cancel_right₀ _ (by norm_num : (2:ℂ)^d ≠ 0)]
  simp [kernel, HarmonicJet.plane_apply, coord]

/-- Any 2d+1 distinct circle points suffice, with no spacing condition. -/
theorem on_circle {ι : Type*} [Fintype ι] {p : ι → Space}
    (hp : Function.Injective p) (unit : ∀ l, ‖p l‖ = 1) (ne : i ≠ j)
    (plane : ∀ l, OnPlane i j (p l)) (size : 2*d < Fintype.card ι) (c : ℂ) :
    ∃ w : ι → ℝ, (∀ x : Space, ∀ k < d, ∑ l, w l * ⟪x,p l⟫^k = 0) ∧
      ∀ x : Space, ∑ l, w l * ⟪x,p l⟫^d =
        (c * HarmonicJet.plane i j (fun r => x r)^d).re := by
  classical
  exact ⟨_, sampleWeight_exact hp unit ne plane size c⟩

end
end Max.Hypotheses.PolyMax.Realization.Modes
