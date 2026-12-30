import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointApprox

/-! # Legal bounded readings at a resolved physical position

The approximation need only be accurate relative to the first field
coordinate by a factor of four. The auxiliary ratio is at most one
third. The two ordinary readings may exceed one and remain below two.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointHead

open Electrostatics JointProbe JointCompare JointApprox RaySurface RayAngle RayAtlas RayIntegral
open Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {ε : ℝ} {A : Model ι} {E : Fin 3 → Space → ℝ} {i : Fin 3}

theorem basic (h : Fits A ε p q x E) (i : Fin 3) :
    |field p q x i - ratio (A.P i) x| ≤ ε * ratio A.G x := by
  rw [(h.identity i).self_of_nhds,add_sub_cancel_left,abs_mul,abs_of_pos h.pos,mul_comm ε]
  exact mul_le_mul_of_nonneg_left (h.error _) h.pos.le

theorem floor (h : Fits A ε p q x E)
    (enough : 4 * ε * ratio A.G x ≤ field p q x 0) :
    3 * ε * ratio A.G x ≤ ratio (A.P 0) x := by
  linarith only [(le_of_abs_le (basic h 0)),enough]

theorem positive (h : Fits A ε p q x E) (ep : 0 < ε)
    (enough : 4 * ε * ratio A.G x ≤ field p q x 0) :
    0 < ratio (A.P 0) x :=
  lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) ep) h.pos) (floor h enough)

theorem weight (h : Fits A ε p q x E) (ep : 0 < ε)
    (enough : 4 * ε * ratio A.G x ≤ field p q x 0) :
    |ratio (head A ε 0) x| ≤ 1/3 := by
  have ap := positive h ep enough
  rw [head,if_pos rfl,evaluate,abs_of_pos (div_pos (mul_pos ep h.pos) ap),div_le_iff₀ ap]
  linarith only [floor h enough]

theorem active (h : Fits A ε p q x E) (ep : 0 < ε)
    (enough : 4 * ε * ratio A.G x ≤ field p q x 0)
    (dom : ∀ i, |field p q x i| ≤ field p q x 0) : Active (menu A ε) x := by
  have ap := positive h ep enough
  rintro (i|j)
  · change read (head A ε i).den x ≠ 0 ∧ |ratio (head A ε i) x| ≤ 2
    by_cases z : i = 0
    · subst i
      exact ⟨by rw [head,if_pos rfl]; exact legal _ h.scale ap.ne',
        (weight h ep enough).trans (by norm_num)⟩
    rw [head,if_neg z]
    refine ⟨legal _ (h.source _) ap.ne',?_⟩
    rw [evaluate,one_mul,abs_div,abs_of_pos ap,div_le_iff₀ ap]
    have a := abs_le.mp (basic h i)
    have b := abs_le.mp (dom i)
    apply abs_le.mpr
    constructor <;> linarith only [a.1,a.2,b.1,b.2,le_of_abs_le (basic h 0),enough]
  exact h.tests j

theorem components (hx : x ∈ JointLimited.Above p q) (inside : bearing p q x ∈ RayBudget.square)
    (i : Fin 3) : |field p q x i| ≤ field p q x 0 := by
  have left : |field p q x 1 / field p q x 0| ≤ 1 :=
    abs_le.mpr ⟨le_trans (by norm_num) inside.1.1.le,inside.1.2.le⟩
  have right : |field p q x 2 / field p q x 0| ≤ 1 :=
    abs_le.mpr ⟨le_trans (by norm_num) inside.2.1.le,inside.2.2.le⟩
  rw [abs_div,abs_of_pos hx.2,div_le_iff₀ hx.2,one_mul] at left right
  fin_cases i
  · exact (abs_of_pos hx.2).le
  · exact left
  exact right

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointHead
