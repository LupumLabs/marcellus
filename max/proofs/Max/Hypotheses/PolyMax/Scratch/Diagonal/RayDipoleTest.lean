import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipolePair

/-! # A common physical charge vector with a close opposite pair

Write P = |qⱼ|·dist(pᵢ,pⱼ)/r³, r the distance to the nearer site pᵢ.
Suppose the other labels are exterior and their linear cost is ≤ P.
Allow an imbalance at the two sites and a background field whose
combined amplitude is at most P/32. All such critical positions cost
one absolute count polynomial, uniformly as the two strengths diverge
or the sites coalesce. No condition on the observed field is needed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleTest

open Electrostatics (field)
open RayAtlas RaySplit RayEuler RayDipoleInside RayDipoleBounds
open Set Finset
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x c : Space}
  {S : Set Space} {s : Finset (Fin n)} {i j : Fin n}

theorem unique (h : Layout p x c s) {t : Finset (Fin n)} (g : Layout p x c t) :
    s = t := by
  ext i
  constructor
  · exact fun hi => by_contra fun out =>
      (g.far i (mem_compl.mpr out)).not_ge (h.near i hi)
  exact fun hi => by_contra fun out =>
    (h.far i (mem_compl.mpr out)).not_ge (g.near i hi)

theorem segment (h : Layout p x (p i) s) : ∃ j, RayLengths.group p i j = s := by
  obtain ⟨j,b⟩ := RayLengths.layout (dist_pos.mp h.pos) h.least
  exact ⟨j,unique b h⟩

def first (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (i j : Fin n) :=
  |q j| * dist (p i) (p j) / dist x (p i) ^ 3

def restField (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (s : Finset (Fin n)) :=
  inside p q x sᶜ

structure Strong (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (i j : Fin n) : Prop where
  distinct : i ≠ j
  layout : Layout p x (p i) {i,j}
  small : 32 * (|q i + q j| / dist x (p i) ^ 2 + ‖restField p q x {i,j}‖) ≤ first p q x i j
  low : dist x (p i) * grade p q (p i) {i,j} ≤ first p q x i j

theorem split (ne : i ≠ j) (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :
    field p q x = force (q j) x (p j) - force (q j) x (p i) +
      (force (q i + q j) x (p i) + restField p q x {i,j}) := by
  have h := field_sum p q x (p i) {i,j}
  rw [outside,bias,sum_sub_distrib,add_assoc,sub_add_cancel] at h
  rw [h,restField,inside,inside,sum_pair ne]
  have m := forces q x (p i) {i,j}
  rw [sum_pair ne,mono,net,sum_pair ne] at m
  rw [← m]
  abel

theorem large (h : Strong p q x i j) : first p q x i j ≤ 32 * ‖field p q x‖ := by
  have off := dist_pos.mp (h.layout.pos.trans_le (h.layout.least j))
  have low := RayDipolePair.lower (q j) h.layout.pos off
    (h.layout.near j (by simp))
  let D := force (q j) x (p j) - force (q j) x (p i)
  let W := force (q i + q j) x (p i) + restField p q x {i,j}
  have le : ‖D‖ ≤ ‖field p q x‖ + ‖W‖ := by
    have eq : D = field p q x - W := by
      rw [split h.distinct]
      exact (add_sub_cancel_right D W).symm
    conv_lhs => rw [eq]
    exact norm_sub_le ..
  have control : ‖W‖ ≤ |q i + q j| / dist x (p i) ^ 2 + ‖restField p q x {i,j}‖ := by
    apply (norm_add_le ..).trans_eq
    rw [force,Conditioned.WeakSite.norm_source _
      (sub_ne_zero.mpr (dist_pos.mp h.layout.pos)),← dist_eq_norm]
  change first p q x i j ≤ 16 * ‖D‖ at low
  linarith only [low,le,control,h.small]

theorem budget (h : Strong p q x i j) :
    Budget p q x (p i) {i,j} (32 * ‖field p q x‖) := by
  refine ⟨?_,?_,h.low.trans (large h)⟩
  · rw [net,sum_pair h.distinct]
    linarith only [h.small,large h,norm_nonneg (restField p q x {i,j}),
      norm_nonneg (field p q x)]
  rw [moment,sum_pair h.distinct,dist_self,mul_zero,zero_add]
  exact large h

theorem area [NeZero n] (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (mass : (∑ i, q i) ≠ 0) (sub : S ⊆ Domain p q) (A : Atlas S)
    (ok : ∀ x ∈ S, ∃ i j, Strong p q x i j) :
    RayApart.charge p q S ≤ (32:ℝ≥0∞)^2 * RayDipoleMenu.price n := by
  rw [← ENNReal.ofReal_ofNat (n := 32)]
  apply RayDipoleArea.count hp hq mass sub A (by norm_num)
  intro x hx
  obtain ⟨i,j,h⟩ := ok x hx
  obtain ⟨k,e⟩ := segment h.layout
  exact ⟨i,k,e.symm ▸ h.layout,e.symm ▸ budget h⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleTest
