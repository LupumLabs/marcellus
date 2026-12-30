import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedNear

/-! # Summing a signed transfer plan over a spatial partition

Every transported pair is counted exactly once, including a pair
whose endpoints lie on different sides of the cutoff. The near and
far prices use different denominator scales. Only the retained charges
will require the original unsigned exterior derivative estimate.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedCloud

open Electrostatics RaySignedPlan RaySignedPair RayCrossover RaySplit Finset
set_option autoImplicit false
noncomputable section

variable {n l : ℕ} {p : Fin n → Space} {x c v : Space} {s : Finset (Fin n)} {e : ℝ}

def inner (T : Plan n l) (s : Finset (Fin n)) :=
  univ.filter fun j => T.left j ∈ s ∨ T.right j ∈ s

def carry (p : Fin n → Space) (T : Plan n l) (s : Finset (Fin n)) :=
  ∑ j ∈ inner T s, |T.strength j| * dist (p (T.left j)) (p (T.right j))

def far (p : Fin n → Space) (T : Plan n l) (c : Space) (s : Finset (Fin n)) :=
  ∑ j ∈ (inner T s)ᶜ, size (T.strength j) (p (T.left j)) (p (T.right j))
    (radius c (p (T.left j)) (p (T.right j)))

def value (p : Fin n → Space) (T : Plan n l) (x : Space) (g : Finset (Fin l)) :=
  ∑ j ∈ g, change (T.strength j) x (p (T.left j)) (p (T.right j))

def slope (p : Fin n → Space) (T : Plan n l) (x v : Space) (g : Finset (Fin l)) :=
  ∑ j ∈ g, response (T.strength j) x (p (T.left j)) (p (T.right j)) v

theorem carry_nonneg (p : Fin n → Space) (T : Plan n l) (s : Finset (Fin n)) :
    0 ≤ carry p T s := sum_nonneg fun _ _ => by positivity

theorem far_nonneg (p : Fin n → Space) (T : Plan n l) (c : Space) (s : Finset (Fin n)) :
    0 ≤ far p T c s :=
  sum_nonneg fun _ _ => RaySignedPair.nonneg _ _ _ _ <| le_min dist_nonneg dist_nonneg

theorem split (p : Fin n → Space) (q : Fin n → ℝ) (T : Plan n l) (x : Space)
    (g : Finset (Fin l)) :
    field p (add q T) x = field p q x + value p T x g + value p T x gᶜ := by
  rw [add_assoc,value,value,sum_add_sum_compl,← sub_eq_iff_eq_add',forces]
  rfl

theorem split_d (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (T : Plan n l) (v : Space)
    (g : Finset (Fin l)) :
    fderiv ℝ (field p (add q T)) x v =
    fderiv ℝ (field p q) x v + slope p T x v g + slope p T x v gᶜ := by
  rw [add_assoc,slope,slope,sum_add_sum_compl,← sub_eq_iff_eq_add',matrices off]
  rfl

theorem near_force (h : Layout p x c s) (T : Plan n l) :
    ‖value p T x (inner T s)‖ ≤ 8 * (carry p T s / dist x c ^ 3) := by
  rw [value,carry,sum_div,mul_sum]
  exact (norm_sum_le ..).trans (sum_le_sum fun _ _ =>
    (pair _ h.pos (le_min (h.least _) (h.least _))).1)

theorem near_jac (h : Layout p x c s) (T : Plan n l) (small : ‖v‖ ≤ dist x c) :
    ‖slope p T x v (inner T s)‖ ≤ 24 * (carry p T s / dist x c ^ 3) := by
  rw [slope,carry,sum_div,mul_sum]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro j _
  exact ((response _ _ _ _).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left small (norm_nonneg _)).trans
      (pair _ h.pos (le_min (h.least _) (h.least _))).2)

theorem near_drift (h : Layout p x c s) (T : Plan n l)
    (all : ∀ i, tail (dist x c) (dist c (p i)) ≤ e) :
    ‖slope p T x (x-c) (inner T s) - (-3:ℝ) • value p T x (inner T s)‖ ≤
    131072 * e * (carry p T s / dist x c ^ 3) := by
  rw [slope,value,smul_sum,← sum_sub_distrib,carry,sum_div,mul_sum]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro j hj
  apply RaySignedNear.inner _ h.pos (le_min (h.least _) (h.least _)) _ (all _) (all _)
  rcases (mem_filter.mp hj).2 with a|b
  · exact (min_le_left ..).trans (h.near _ a)
  exact (min_le_right ..).trans (h.near _ b)

theorem outer (h : Layout p x c s) (T : Plan n l)
    (all : ∀ i, tail (dist x c) (dist c (p i)) ≤ e) (small : ‖v‖ ≤ dist x c) :
    ‖value p T x (inner T s)ᶜ‖ ≤ 64 * far p T c s ∧
    ‖slope p T x v (inner T s)ᶜ‖ ≤ 384 * e * far p T c s := by
  have step (j) (hj : j ∈ (inner T s)ᶜ) := by
    have no := mem_compl.mp hj
    simp only [inner,mem_filter,mem_univ,true_and,not_or] at no
    have large : 4 * dist x c < radius c (p (T.left j)) (p (T.right j)) :=
      lt_min (h.far _ (mem_compl.mpr no.1)) (h.far _ (mem_compl.mpr no.2))
    have cost : tail (dist x c) (radius c (p (T.left j)) (p (T.right j))) ≤ e := by
      rcases le_total (dist c (p (T.left j))) (dist c (p (T.right j))) with lo|lo
      · rw [radius,min_eq_left lo]
        exact all _
      rw [radius,min_eq_right lo]
      exact all _
    exact both_far (T.strength j) h.pos large cost
  rw [value,slope,far,mul_sum,mul_sum]
  exact ⟨(norm_sum_le ..).trans (sum_le_sum fun j hj => (step j hj).1),
    (norm_sum_le ..).trans (sum_le_sum fun j hj => (step j hj).2 v small)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedCloud
