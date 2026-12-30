import Max.Hypotheses.PolyMax.Realization.Circle
import Max.Hypotheses.Electrostatics.SpherePadding

/-! # Putting a harmonic mode on a finite support

Either the support already contains enough points of the target circle,
or its evaluations reproduce every low-degree polynomial on the sphere.
Both routes use the same circle interpolation.
-/

namespace Max.Hypotheses.PolyMax.Realization

open Electrostatics Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

namespace Modes

variable {i j : Fin 3} {d k : ℕ}

def point (i j : Fin 3) (t : ℝ) : Space :=
  (1+t^2)⁻¹ • (EuclideanSpace.single i (1-t^2) + EuclideanSpace.single j (2*t))

private theorem dot (i j : Fin 3) (t : ℝ) (x : Space) :
    (1+t^2) * ⟪x,point i j t⟫ = (1-t^2)*x i + 2*t*x j := by
  rw [point,real_inner_smul_right,mul_inv_cancel_left₀ (by positivity : 1+t^2 ≠ 0)]
  simp [inner_add_right,EuclideanSpace.inner_single_right]

theorem unit (ne : i ≠ j) (t : ℝ) : ‖point i j t‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq]
  apply (mul_left_cancel₀ (by positivity : (1+t^2) ≠ 0))
  rw [dot]
  simp [point,ne,Ne.symm ne]
  field_simp
  ring

theorem flat (i j : Fin 3) (t : ℝ) : OnPlane i j (point i j t) := by
  intro a h k
  simp [point, h, k]

theorem point_injective (ne : i ≠ j) : Function.Injective (point i j) := by
  suffices Function.LeftInverse (fun y : Space => y j / (1 + y i)) (point i j) from
    this.injective
  intro t
  have x : 1 + point i j t i = 2 / (1+t^2) := by
    simp [point, ne]
    field_simp
    ring
  change point i j t j / (1 + point i j t i) = t
  rw [x]
  simp [point, Ne.symm ne]
  field_simp

private theorem pow_member {D : ℕ} (hk : k ≤ D) (x : Space) :
    (fun y => ⟪x,y⟫^k) ∈ SpherePolynomial.space Space D := by
  have lin : (fun y => ⟪x,y⟫) ∈ SpherePolynomial.space Space 1 := by
    rw [SpherePolynomial.space_one]
    exact SpherePolynomial.mem_affine.mpr ⟨0,(innerSL ℝ x).toLinearMap,by simp⟩
  exact SpherePolynomial.mono (by simpa using hk : 1 * k ≤ D) (SpherePolynomial.pow_mem lin k)

/-- Extract an arbitrary real phase of a complex coordinate power,
simultaneously cancelling all the lower moments. -/
theorem exists_plane {ι : Type*} [Fintype ι] {p : ι → Space} {D : ℕ}
    (grid : SpherePolynomial.Unisolvent p D) (hd : d ≤ D) (ne : i ≠ j) (c : ℂ) :
    ∃ w : ι → ℝ, (∀ x : Space, ∀ k < d, ∑ n, w n * ⟪x,p n⟫ ^ k = 0) ∧
      ∀ x : Space, ∑ n, w n * ⟪x,p n⟫ ^ d =
        (c * HarmonicJet.plane i j (fun l => x l) ^ d).re := by
  let u (l : Fin (2*d+1)) := point i j (l.val : ℝ)
  have inj : Function.Injective u :=
    (point_injective ne).comp (fun _ _ h => Fin.ext (Nat.cast_injective h))
  obtain ⟨b, lower, top⟩ := on_circle inj (fun l => unit ne _) ne (fun l => flat _ _ _)
    (by simp : 2*d < Fintype.card (Fin (2*d+1))) c
  choose a ha using fun l : Fin (2*d+1) => grid.signed_formula (unit ne (l.val : ℝ))
  let w n := ∑ l, b l * a l n
  have transfer (x : Space) (k : ℕ) (hk : k ≤ d) :
      ∑ n, w n * ⟪x,p n⟫^k = ∑ l, b l * ⟪x,u l⟫^k := by
    simp only [w, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun l _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    exact congrArg (b l * ·) (ha l _ (pow_member (hk.trans hd) x))
  exact ⟨w, fun x k hk => (transfer x k hk.le).trans (lower x k hk),
    fun x => (transfer x d le_rfl).trans (top x)⟩

/-- Extend a mode on a subset by zero on the remaining sites. -/
theorem extend_mode {N : ℕ} {p : Fin N → Space} (s : Finset (Fin N))
    (b : s → ℝ) {c : ℂ}
    (lower : ∀ x : Space, ∀ k < d, ∑ l, b l * ⟪x,p l.val⟫^k = 0)
    (top : ∀ x : Space, ∑ l, b l * ⟪x,p l.val⟫^d =
      (c * HarmonicJet.plane i j (fun r => x r)^d).re) :
    ∃ w : Fin N → ℝ, (∀ x : Space, ∀ k < d, ∑ l, w l * ⟪x,p l⟫^k = 0) ∧
      ∀ x : Space, ∑ l, w l * ⟪x,p l⟫^d =
        (c * HarmonicJet.plane i j (fun r => x r)^d).re := by
  let w l := if h : l ∈ s then b ⟨l,h⟩ else 0
  have eq (x : Space) (k : ℕ) : ∑ l, w l * ⟪x,p l⟫^k = ∑ l, b l * ⟪x,p l.val⟫^k := by
    rw [← sum_subset (subset_univ s) (by
      intro i _ h
      simp [w,h])]
    rw [← sum_attach]
    exact sum_congr rfl fun i _ => by simp [w, i.property]
  exact ⟨w, fun x k hk => (eq x k).trans (lower x k hk), fun x => (eq x d).trans (top x)⟩

/-- Use the given samples on one meridian and zero weights elsewhere. -/
theorem supported {N : ℕ} {p : Fin N → Space}
    (hp : Function.Injective p) (unit : ∀ l, ‖p l‖ = 1) (ne : i ≠ j)
    (s : Finset (Fin N)) (plane : ∀ l ∈ s, OnPlane i j (p l))
    (size : 2*d < s.card) (c : ℂ) :
    ∃ w : Fin N → ℝ, (∀ x : Space, ∀ k < d, ∑ l, w l * ⟪x,p l⟫^k = 0) ∧
      ∀ x : Space, ∑ l, w l * ⟪x,p l⟫^d =
        (c * HarmonicJet.plane i j (fun r => x r)^d).re := by
  let u (l : s) := p l.val
  have inj : Function.Injective u := hp.comp Subtype.val_injective
  obtain ⟨b, lower, top⟩ := on_circle inj (fun _ => unit _) ne
    (fun l => plane _ l.property) (by simpa using size : 2*d < Fintype.card s) c
  exact extend_mode (p := p) s b lower top

end Modes

/-- Realize the harmonic term used in the alternating jet construction
by signed weights on the prescribed spherical grid. -/
theorem exists_mode {N D d : ℕ} {p : Fin N → Space}
    (grid : SpherePolynomial.Unisolvent p D) (hd : d ≤ D) :
    ∃ w : Fin N → ℝ, (∀ x : Space, ∀ k < d, ∑ i, w i * ⟪x,p i⟫ ^ k = 0) ∧
      ∀ x : Space, ∑ i, w i * ⟪x,p i⟫ ^ d = HarmonicJet.piece d (fun i => x i) := by
  by_cases he : Even d
  · simpa only [HarmonicJet.piece, if_pos he] using
      Modes.exists_plane grid hd (show (0 : Fin 3) ≠ 1 by decide) HarmonicJet.α
  · simpa only [HarmonicJet.piece, if_neg he] using
      Modes.exists_plane grid hd (show (1 : Fin 3) ≠ 2 by decide) HarmonicJet.α

end
end Max.Hypotheses.PolyMax.Realization
