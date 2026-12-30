import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionExteriorCap

/-! # Two radii already supplied by the source lengths

A fixed prefix determines both faces before any lifts are seen.
The lower face uses its last separation and cubic crossover. The
upper face uses the first separation outside the prefix. We require
a positive load and grade, so this exterior list is nonempty.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionInterval

open RaySplit RayCrossover RayLengths RayPruneSectionWide Finset

set_option autoImplicit false
noncomputable section

variable {n M : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {i j : Fin n} {R : ℝ}

def left (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (M : ℕ) :=
  max (2 * dist (p i) (p j)) (depth M * lengths p q i (j,1))

def first (p : Fin n → Space) (i j : Fin n) :=
  if h : (group p i j)ᶜ.Nonempty then
    (group p i j)ᶜ.inf' h (fun l => dist (p i) (p l)) else 0

def right (p : Fin n → Space) (i j : Fin n) (M : ℕ) :=
  first p i j / depth M

structure Active (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) : Prop where
  load : 0 < RaySplit.load q (group p i j)
  grade : 0 < RaySplit.grade p q (p i) (group p i j)

theorem occupied (h : Active p q i j) : (group p i j)ᶜ.Nonempty := by
  by_contra! e
  have a := h.grade
  simp [grade,e] at a

theorem next (h : Active p q i j) :
    ∃ k ∈ (group p i j)ᶜ, first p i j = dist (p i) (p k) := by
  rw [first,dif_pos (occupied h)]
  exact exists_mem_eq_inf' (occupied h) _

theorem cubic_eq (h : Active p q i j) :
    lengths p q i (j,1) ^ 3 = load q (group p i j) / grade p q (p i) (group p i j) :=
  RayCrossover.power (by decide : 1 ≤ 3) h.load.le h.grade

theorem positive (h : Active p q i j) : 0 < lengths p q i (j,1) := by
  apply lt_of_le_of_ne (RayLengths.nonneg ..)
  intro eq
  have hi := (div_pos h.load h.grade).trans_eq (cubic_eq h).symm
  rw [← eq] at hi
  norm_num at hi

theorem light {A B d : ℝ} (N : ℝ) (big : 2 ≤ N) (dp : 0 < d)
    (bp : 0 < B) (eq : d^3 = A/B) (lo : N*d ≤ R) :
    N * (A/R^3) ≤ B := by
  have np : 0 < N := by linarith only [big]
  have rp := (mul_pos np dp).trans_le lo
  have hi : N * d^3 ≤ R^3 := calc
    _ ≤ N^3 * d^3 := mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by linarith) (by decide)) (by positivity)
    _ ≤ R^3 := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) lo _
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  rw [(eq_div_iff bp.ne').mp eq |>.symm]
  exact (show N * (d^3 * B) = N * d^3 * B by ring).trans_le
    ((mul_le_mul_of_nonneg_right hi bp.le).trans_eq (mul_comm ..))

theorem wide (h : Active p q i j) (lo : left p q i j M ≤ R) (hi : R ≤ right p i j M) :
    Wide p q (p i) (group p i j) M R := by
  obtain ⟨inn,charge⟩ := max_le_iff.mp lo
  refine ⟨(mul_pos (pos M) (positive h)).trans_le charge,?_,?_,
    light _ (big M) (positive h) h.grade (cubic_eq h) charge⟩
  · intro k hk
    exact (mul_le_mul_of_nonneg_left (mem_filter.mp hk).2 (by norm_num)).trans inn
  intro k hk
  rw [right,le_div_iff₀' (pos M),first,dif_pos (occupied h)] at hi
  exact hi.trans (inf'_le _ hk)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionInterval
