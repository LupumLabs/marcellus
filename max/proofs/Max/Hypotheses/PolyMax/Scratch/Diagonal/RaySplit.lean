import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMagnitudes

/-! # A physical decomposition about a nearest site

Inside radius four times the gap take the exact field. Outside,
take the constant field at the centre and the exact change from
the centre separately. The constant is a signed vector sum.
No direction, kernel vector or rank hypothesis is used.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySplit

open Electrostatics RayEuler Finset
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x c : Space}
  {s : Finset (Fin n)} {e : ℝ}

structure Layout (p : Fin n → Space) (x c : Space) (s : Finset (Fin n)) : Prop where
  pos : 0 < dist x c
  least : ∀ i, dist x c ≤ dist x (p i)
  near : ∀ i ∈ s, dist c (p i) ≤ 4 * dist x c
  far : ∀ i ∈ sᶜ, 4 * dist x c < dist c (p i)

def load (q : Fin n → ℝ) (s : Finset (Fin n)) := ∑ i ∈ s, |q i|

def grade (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (s : Finset (Fin n)) :=
  ∑ i ∈ sᶜ, 8192 * mass (q i) c (p i)

def inside (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (s : Finset (Fin n)) :=
  ∑ i ∈ s, force (q i) x (p i)

def bias (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (s : Finset (Fin n)) :=
  ∑ i ∈ sᶜ, force (q i) c (p i)

def outside (p : Fin n → Space) (q : Fin n → ℝ) (x c : Space) (s : Finset (Fin n)) :=
  ∑ i ∈ sᶜ, (force (q i) x (p i) - force (q i) c (p i))

theorem load_nonneg (q : Fin n → ℝ) (s : Finset (Fin n)) : 0 ≤ load q s :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem grade_nonneg (p : Fin n → Space) (q : Fin n → ℝ) (c : Space)
    (s : Finset (Fin n)) : 0 ≤ grade p q c s :=
  sum_nonneg fun _ _ => mul_nonneg (by norm_num) (nonneg ..)

theorem field_sum (p : Fin n → Space) (q : Fin n → ℝ) (x c : Space) (s : Finset (Fin n)) :
    field p q x = inside p q x s + outside p q x c s + bias p q c s := by
  rw [inside,outside,bias,sum_sub_distrib,add_assoc,sub_add_cancel,sum_add_sum_compl]
  simp only [field,weight,force,Conditioned.WeakSite.source,dist_eq_norm]

theorem subtotal (q : Fin n → ℝ) (x c : Space) (s : Finset (Fin n)) :
    ∑ i ∈ s, 65536 * (dist x c * mass (q i) x (p i)) ≤
      65536 * (dist x c * Conditioned.slope p q x) := by
  rw [Conditioned.slope,mul_sum,mul_sum]
  exact sum_le_univ_sum_of_nonneg fun _ => by unfold mass; positivity

theorem inner (h : Layout p x c s) (q : Fin n → ℝ) :
    ‖inside p q x s‖ ≤ load q s / dist x c ^ 2 ∧
      load q s / dist x c ^ 2 ≤ 65536 * (dist x c * Conditioned.slope p q x) := by
  have g (i) (hi : i ∈ s) := RayMagnitudes.inner (q i) h.pos (h.least i) (h.near i hi)
  rw [inside,load,sum_div]
  exact ⟨(norm_sum_le ..).trans (sum_le_sum fun i hi => (g i hi).1),
    (sum_le_sum fun i hi => (g i hi).2).trans (subtotal q x c s)⟩

theorem outer (h : Layout p x c s) (q : Fin n → ℝ) :
    ‖outside p q x c s‖ ≤ dist x c * grade p q c s ∧
      dist x c * grade p q c s ≤ 65536 * (dist x c * Conditioned.slope p q x) := by
  have g (i) (hi : i ∈ sᶜ) := RayMagnitudes.outer (q i) h.pos (h.far i hi)
  rw [outside,grade,mul_sum]
  exact ⟨(norm_sum_le ..).trans (sum_le_sum fun i hi => (g i hi).1),
    (sum_le_sum fun i hi => (g i hi).2).trans (subtotal q x c sᶜ)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySplit
