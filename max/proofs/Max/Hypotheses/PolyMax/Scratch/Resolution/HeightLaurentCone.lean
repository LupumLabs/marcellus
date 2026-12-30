import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentSum

/-! # A physical test for transverse contraction

Use any two rows of a left inverse of the exterior spatial derivative
on the transverse plane. They may couple weakly to the axis. The test
requires a small centre field, a distant exterior group, and little
interior mass even at the smallest admitted radius. It makes no
assumption on the actual number or separation of equilibria.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentCone

open HeightLaurentPoint HeightLaurentCost HeightLaurentWeight HeightLaurentSum
open HeightMomentSecant Electrostatics Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v : ι → Space} {z : ι → ℝ} {U T β G : ℝ} {c : Space}
  {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {B : Mat}

def coupling (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (U : ℝ) (B : Mat) (j : Fin 3) :=
  ∑ l, B j l * linear p q c U l 0

structure Control (p : Fin n → Space) (q : Fin n → ℝ) (c : Space)
    (U T β G : ℝ) (B : Mat) : Prop where
  positive : 0 < exterior p q c U
  scale : 0 ≤ β
  tiny : 128*β ≤ 1
  price : 2^26*β*G ≤ 1
  clear : ∀ l, ¬ dist c (p l) ≤ U/1024 → T ≤ β*dist c (p l)
  weak : interior p q c U ≤ β * exterior p q c U
  small : ∀ j, |datum p q c U j| ≤ β * U * exterior p q c U
  size : ∀ j, j ≠ 0 → ∀ k, |B j k| * exterior p q c U ≤ G
  cross : ∀ j, j ≠ 0 → |coupling p q c U B j| ≤ 1/4096
  left : ∀ j, j ≠ 0 → ∀ k, k ≠ 0 →
    ∑ l, B j l * linear p q c U l k = if j = k then 1 else 0

theorem Control.separated (ctrl : Control p q c U T β G B) : Clear p c U T := by
  intro l out
  linarith only [ctrl.clear l out,mul_le_mul_of_nonneg_right ctrl.tiny
    (dist_nonneg (x := c) (y := p l))]

theorem Control.mass (ctrl : Control p q c U T β G B) : interior p q c U ≤ exterior p q c U :=
  ctrl.weak.trans (mul_le_of_le_one_left ctrl.positive.le (by linarith [ctrl.tiny]))

theorem Control.live (ctrl : Control p q c U T β G B) : ∃ i, q i ≠ 0 := by
  by_contra! bad
  have pos := ctrl.positive
  simp [exterior,outerWeight,bad] at pos

theorem reconstruct (ctrl : Control p q c U T β G B) (w : Space) {j : Fin 3} (nj : j ≠ 0) :
    ∑ l, B j l * (∑ k, linear p q c U l k * dir w k) =
      coupling p q c U B j + (1024:ℝ)⁻¹*w j := by
  have eq : ∑ l, B j l * (∑ k, linear p q c U l k * dir w k) =
      ∑ k, (∑ l, B j l * linear p q c U l k) * dir w k := by
    simp only [sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  rw [eq,Fin.sum_univ_three,ctrl.left j nj 1 (by decide),ctrl.left j nj 2 (by decide)]
  fin_cases j <;> first | exact (nj rfl).elim | simp [dir,coupling]

theorem fit (h : Cone v z U T) (ctrl : Control p q c U T β G B)
    (roots : ∀ i, Equilibrium p q (point c T v i)) : HeightLaurentRank.Fit v z := by
  intro j nj
  have bp := ctrl.scale
  have row (l : Fin 3) : Multiplier v z
      (fun i => B j l * (∑ k, linear p q c U l k * dir (v i) k)) (3075*β*G) := by
    have err := estimate h (by linarith [ctrl.tiny] : 32*β ≤ 1)
      ctrl.clear ctrl.weak ctrl.small roots l
    refine (err.scale (B j l)).mono ?_
    linarith only [mul_le_mul_of_nonneg_left (ctrl.size j nj l) (by positivity : 0 ≤ 3075*β)]
  have cn := (literal v z (coupling p q c U B j)).mono (ctrl.cross j nj)
  refine ((((collect row).sub cn).scale 1024).mono ?_).congr ?_
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
      abs_of_pos (by norm_num : (0:ℝ) < 1024)]
    linarith only [ctrl.price]
  intro i
  rw [reconstruct ctrl _ nj]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentCone
