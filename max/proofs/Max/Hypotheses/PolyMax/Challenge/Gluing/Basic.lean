import Max.Hypotheses.PolyMax.Persistence

/-! # Replacing a point charge by a small cluster

Site zero is the anchor. In macroscopic coordinates the cluster collapses
to the anchor at scale zero. In coordinates magnified about the anchor
the field of the remaining sites is suppressed by the square of the scale.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Gluing

open Electrostatics Filter Topology

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin (n+1) → Space} {q : Fin (n+1) → ℝ}
  {b : Fin m → Space} {r : Fin m → ℝ} {t : ℝ} {x y : Space}

/-- The outer array with its anchor deleted. -/
def rest {α : Type*} (a : Fin (n+1) → α) (i : Fin n) := a i.succ

def zoom (p : Fin (n+1) → Space) (t : ℝ) (y : Space) := p 0 + t • y

def place (p : Fin (n+1) → Space) (b : Fin m → Space) (t : ℝ) : Fin n ⊕ Fin m → Space :=
  Sum.elim (rest p) (zoom p t ∘ b)

def charge (q : Fin (n+1) → ℝ) (r : Fin m → ℝ) : Fin n ⊕ Fin m → ℝ :=
  Sum.elim (rest q) r

def micro (p : Fin (n+1) → Space) (q : Fin (n+1) → ℝ)
    (b : Fin m → Space) (r : Fin m → ℝ) (t : ℝ) (y : Space) :=
  field b r y + t^2 • field (rest p) (rest q) (zoom p t y)

@[simp] theorem zoom_zero (p : Fin (n+1) → Space) (y : Space) : zoom p 0 y = p 0 := by
  simp [zoom]

theorem zoom_injective (p : Fin (n+1) → Space) (ht : 0 < t) :
    Function.Injective (zoom p t) :=
  fun _ _ e => smul_right_injective Space ht.ne' (add_left_cancel e)

theorem anchor_away (hp : Function.Injective p) (i : Fin n) : p 0 ≠ rest p i :=
  hp.ne (Fin.succ_ne_zero i).symm

theorem charge_active (hq : ∀ i, q i ≠ 0) (hr : ∀ i, r i ≠ 0) :
    ∀ i, charge q r i ≠ 0 := by
  rintro (i|i)
  · exact hq i.succ
  · exact hr i

theorem charge_total (mass : ∑ i, r i = q 0) :
    ∑ i, charge q r i = ∑ i, q i := by
  simp only [Fintype.sum_sum_type, charge, rest, Sum.elim_inl, Sum.elim_inr,
    mass, Fin.sum_univ_succ q, add_comm]

theorem place_smooth (p : Fin (n+1) → Space) (b : Fin m → Space) (i : Fin n ⊕ Fin m) :
    ContDiff ℝ 1 (fun t => place p b t i) := by
  cases i <;> simp only [place, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, zoom] <;>
    fun_prop

theorem field_split (p : Fin (n+1) → Space) (q : Fin (n+1) → ℝ)
    (b : Fin m → Space) (r : Fin m → ℝ) (t : ℝ) (x : Space) :
    field (place p b t) (charge q r) x =
      field (rest p) (rest q) x + field (zoom p t ∘ b) r x := by
  rw [field, Fintype.sum_sum_type]
  rfl

theorem field_zero (p : Fin (n+1) → Space) (b : Fin m → Space)
    (mass : ∑ i, r i = q 0) : field (place p b 0) (charge q r) = field p q := by
  funext x
  rw [field_split, add_comm, field, field, field, Fin.sum_univ_succ (fun i =>
    weight p q x i • (x - p i))]
  simp only [weight, Function.comp_apply, zoom_zero, ← Finset.sum_smul, ← Finset.sum_div,
    mass, rest]

@[simp] theorem micro_zero (p : Fin (n+1) → Space) (q : Fin (n+1) → ℝ)
    (b : Fin m → Space) (r : Fin m → ℝ) : micro p q b r 0 = field b r := by
  funext y
  simp [micro]

private theorem cluster_field (p : Fin (n+1) → Space) (b : Fin m → Space)
    (r : Fin m → ℝ) (ht : 0 < t) (y : Space) :
    t^2 • field (zoom p t ∘ b) r (zoom p t y) = field b r y := by
  rw [field, field, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : dist (zoom p t y) (zoom p t (b i)) = t * dist y (b i) := by
    rw [dist_eq_norm, zoom, zoom, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg ht.le, dist_eq_norm]
  rw [weight, weight, Function.comp_apply, hd, zoom, zoom, add_sub_add_left_eq_sub,
    ← smul_sub, smul_smul, smul_smul, mul_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  congr 1
  field_simp

theorem micro_eq (p : Fin (n+1) → Space) (q : Fin (n+1) → ℝ) (b : Fin m → Space)
    (r : Fin m → ℝ) (ht : 0 < t) :
    micro p q b r t = fun y => t^2 • field (place p b t) (charge q r) (zoom p t y) := by
  funext y
  rw [micro, field_split, smul_add, cluster_field p b r ht, add_comm]

end
end Max.Hypotheses.PolyMax.Challenge.Gluing
