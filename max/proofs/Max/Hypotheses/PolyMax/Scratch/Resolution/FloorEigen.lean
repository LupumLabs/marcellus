import Max.Hypotheses.PolyMax.Scratch.Resolution.FloorBlock
import Max.Hypotheses.PolyMax.Scratch.Resolution.FloorSum

/-! # A shared relation for all joint eigenvectors

There are m free spatial coordinates and N auxiliary directions.
The determinant size is at most N times (4(d+1))^m for matrices of
degree d. The resulting integer equation applies to every point and
every common eigenvector, even when the matrices fail to commute.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.FloorEigen

open Height Quadratic FloorBlock Finset

set_option autoImplicit false
noncomputable section

def cost (B K : ℕ) := (B + 2 + K) * 2 ^ K

variable {ι ξ : Type} [Fintype ι] [Fintype ξ] [DecidableEq ξ] {d B K : ℕ}
  {P : Inputs ι ξ} {R : Option ι → Poly ι}

def Point (P : Inputs ι ξ) (R : Option ι → Poly ι) (y : Option ι → ℝ) :=
  ∃ (x : ι → ℝ) (w : ξ → ℝ), (∃ s, w s = 1) ∧ (∀ i, value (R i) x ≠ 0) ∧
    ∀ i s, ∑ u, value (P i s u) x * w u = value (R i) x * y i * w s

omit [DecidableEq ξ] in
theorem dependence (rows : Fintype.card ξ * (4 * (d+1)) ^ Fintype.card ι ≤ 2^K)
    (dp : ∀ i s u, (P i s u).totalDegree ≤ d) (dr : ∀ i, (R i).totalDegree ≤ d)
    (hp : ∀ i s u, weight (P i s u) ≤ 2^B) (hr : ∀ i, weight (R i) ≤ 2^B) :
    ∃ Q : Poly (Option ι), Q ≠ 0 ∧ weight Q ≤ 2 ^ cost B K ∧
      ∀ y, Point P R y → value Q y = 0 := by
  classical
  choose idx shift eq le using fun a : Row ι d => divide a
  let V := ξ × Row ι d
  let A := Matrix.of fun a c : V =>
    FloorBlock.entry P R a.2 (idx a.2) (shift a.2) a.1 c.1 c.2
  have nz : A.det ≠ 0 := by
    have unit : Matrix.of (fun a c => value (A a c) (point 1 0)) = 1 := by
      ext a c
      rw [Matrix.of_apply, Matrix.one_apply]
      exact FloorBlock.identity P R a.2 _ _ a.1 c.1 c.2
    intro zero
    have h := value_det A (point 1 0)
    rw [unit, Matrix.det_one, zero, value_zero] at h
    exact zero_ne_one h
  have size : Fintype.card V ≤ 2^K := by
    rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_left _ (HeightRows.count _ _)).trans rows
  have est := HeightRows.determinant (A := A) size fun a c =>
    FloorBlock.small hp hr a.2 (idx a.2) (shift a.2) a.1 c.1 c.2
  obtain ⟨Q, live, bound, graph⟩ := initial nz
  refine ⟨Q, live, bound.trans est, ?_⟩
  rintro y ⟨x, w, ⟨s, hs⟩, den, eigen⟩
  have cont (i) : ContinuousAt (fun t => FloorBlock.output R d x y t i) 0 := by
    unfold FloorBlock.output
    fun_prop
  have zero (t : ℝ) : value A.det (point t (FloorBlock.output R d x y t)) = 0 := by
    rw [value_det]
    let v (a : V) := value (mon a.2.val) x * w a.1
    let u : V := (s, ⟨0, by simp⟩)
    have one : v u = 1 := by simp [u, v, mon, value_monomial, hs]
    apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors
      (v := v) _ (show v u ∈ nonZeroDivisors ℝ by rw [one]; exact one_mem _)
    funext a
    exact FloorBlock.vanish dp dr (eq a.2) (le a.2) (den _) a.1 (eigen _ _) t
  have start : FloorBlock.output R d x y 0 = y := by ext; simp [FloorBlock.output]
  rw [← start]
  exact graph _ cont zero

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.FloorEigen
