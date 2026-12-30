import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightRows
import Max.Hypotheses.PolyMax.Scratch.Resolution.FloorSum

/-! # A joint bit bound with singly exponential dependence on dimension

The interpolation matrix and its specialization are those of
Height.Quadratic. Counting the simplex rows by quotient codes gives a
height exponent (b + 2 + k) 2^k with k = ℓm, for integer equations in
m variables of degree ≤ d, coefficient weight ≤ 2^b and 4(d+1) ≤ 2^ℓ.
Only one such cost is paid over all distinct small observable values.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightSharp

open Height Quadratic Finset

set_option autoImplicit false
noncomputable section

def cost (m b ℓ : ℕ) := (b + 2 + ℓ * m) * 2 ^ (ℓ * m)

variable {ι : Type} [Fintype ι] {d b ℓ : ℕ} {P : Option ι → Poly ι}

theorem dependence (radix : 4 * (d + 1) ≤ 2 ^ ℓ)
    (deg : ∀ i, (P i).totalDegree ≤ d) (size : ∀ i, weight (P i) ≤ 2 ^ b) :
    ∃ Q : Poly (Option ι), Q ≠ 0 ∧ weight Q ≤ 2 ^ cost (Fintype.card ι) b ℓ ∧
      ∀ x, value Q (fun i => value (P i) x) = 0 := by
  classical
  choose idx shift factor le using fun a : Row ι d => divide a
  let M := Matrix.of fun a c : Row ι d => entry P a (idx a) (shift a) c
  have nz : M.det ≠ 0 := by
    have atOne : Matrix.of (fun a c => value (M a c) (point 1 0)) = 1 := by
      ext a c
      rw [Matrix.of_apply, Matrix.one_apply]
      exact identity P a (idx a) (shift a) c
    intro zero
    have h := value_det M (point 1 0)
    rw [atOne, Matrix.det_one, zero, value_zero] at h
    exact zero_ne_one h
  have rows : Fintype.card (Row ι d) ≤ 2 ^ (ℓ * Fintype.card ι) := by
    rw [pow_mul]
    exact (HeightRows.count ι d).trans (Nat.pow_le_pow_left radix _)
  have est := HeightRows.determinant (A := M) rows fun a c =>
    small size a (idx a) (shift a) c
  obtain ⟨Q, live, bound, graph⟩ := initial nz
  refine ⟨Q, live, bound.trans est, fun x => ?_⟩
  have cont (i) : ContinuousAt (fun t => output P d x t i) 0 := by unfold output; fun_prop
  have vanish_graph (t : ℝ) : value M.det (point t (output P d x t)) = 0 := by
    rw [value_det]
    let v (a : Row ι d) := value (mon a.val) x
    let a : Row ι d := ⟨0, by simp⟩
    have unit : v a = 1 := by simp [v, a, mon, value_monomial]
    apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors
      (v := v) _ (show v a ∈ nonZeroDivisors ℝ by rw [unit]; exact one_mem _)
    funext i
    exact vanish deg (factor i) (le i) x t
  rw [← show output P d x 0 = fun i => value (P i) x from by ext; simp [output]]
  exact graph _ cont vanish_graph

variable {α : Type*} {s : Finset α} {bits : α → ℕ} {x : α → ι → ℝ}
  {G : (ι → ℝ) → ι → ℝ}

theorem total (radix : 4 * (d + 1) ≤ 2 ^ ℓ)
    (deg : ∀ i, (P i).totalDegree ≤ d) (size : ∀ i, weight (P i) ≤ 2 ^ b)
    (eq : ∀ y i, value (P (some i)) y = G y i)
    (inv : ∀ i ∈ s, Floor.Section G (x i))
    (inj : Set.InjOn (fun i => value (P none) (x i)) (s : Set α))
    (live : ∀ i ∈ s, value (P none) (x i) ≠ 0)
    (small : ∀ i ∈ s, (2 : ℝ) ^ (bits i + 1) * |value (P none) (x i)| ≤ 1) :
    ∑ i ∈ s, bits i ≤ cost (Fintype.card ι) b ℓ := by
  obtain ⟨Q, nz, bound, rel⟩ := dependence radix deg size
  obtain ⟨p, anchor, hp, root⟩ := FloorSum.polynomial nz
  refine FloorProduct.bits inj small ?_ anchor (fun i => (hp i).trans ?_)
  · exact fun i hi => root _ (live i hi) (FloorRow.along (inv i hi) eq rel)
  exact_mod_cast bound

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightSharp
