import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeak

/-! # A single proposed merge before observing the roots

Minimize absolute strength times distance over ordered distinct
labels. At an observation with nearest distance g, write S for
the unsigned inverse-cube slope. If the chosen edge exceeds δg
and its transported mass at either endpoint contributes more than
2δgS to the force scale, that endpoint has inverse-cube share at
least δ³. Every other site is at distance at least δ⁶ times its
observation radius from it. These conclusions allow arbitrary
strength ratios and no bound on the array diameter.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePair

open Electrostatics Conditioned Resolution.SplitScale Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j a : Fin n}
  {x : Space} {δ : ℝ}

structure Best (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) : Prop where
  ne : i ≠ j
  le : ∀ a b, a ≠ b → |q i| * dist (p i) (p j) ≤ |q a| * dist (p a) (p b)

theorem choose (hn : 2 ≤ n) (p : Fin n → Space) (q : Fin n → ℝ) :
    ∃ i j, Best p q i j := by
  let S := univ.filter fun e : Fin n × Fin n => e.1 ≠ e.2
  have pop : S.Nonempty := by
    refine ⟨(⟨0,by omega⟩,⟨1,by omega⟩),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    exact fun e => Nat.zero_ne_one (congrArg Fin.val e)
  obtain ⟨⟨i,j⟩,mem,low⟩ := exists_min_image S
    (fun e => |q e.1| * dist (p e.1) (p e.2)) pop
  exact ⟨i,j,(mem_filter.mp mem).2,fun a b h => low (a,b) (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

theorem mass (h : Best p q i j) (hp : Function.Injective p) (edge : a = i ∨ a = j) :
    |q i| ≤ |q a| := by
  rcases edge with rfl|rfl
  · exact le_rfl
  have u := h.le a i h.ne.symm
  rw [dist_comm (p a)] at u
  exact le_of_mul_le_mul_right u (dist_pos.mpr (hp.ne h.ne))

theorem unit (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (a : Fin n) :
    |q a| ≤ slope p q x * dist x (p a)^3 := by
  have rp := dist_pos.mpr (off a)
  rw [← div_le_iff₀ (by positivity)]
  exact single_le_sum (f := fun b => |q b| / dist x (p b)^3)
    (fun _ _ => by positivity) (mem_univ a)

variable [NeZero n]

theorem radius (h : Best p q i j) (off : ∀ i, x ≠ p i) (dp : 0 < δ) (one : δ ≤ 1)
    (wide : δ * gap p x ≤ dist (p i) (p j))
    (big : 2 * δ * gap p x * slope p q x * dist x (p a)^2 < |q i|) :
    δ^2 * dist x (p a) ≤ gap p x := by
  have gp := gap_pos off
  have rp := dist_pos.mpr (off a)
  have sn : 0 ≤ slope p q x := sum_nonneg fun _ _ => by positivity
  obtain ⟨b,_,eq⟩ := exists_mem_eq_inf' univ_nonempty fun b => dist x (p b)
  change gap p x = dist x (p b) at eq
  by_cases same : b = a
  · rw [← same,← eq]
    exact mul_le_of_le_one_left gp.le (pow_le_one₀ dp.le one)
  have pay := h.le b a same
  have top : dist (p b) (p a) ≤ 2 * dist x (p a) := by
    have tri := dist_triangle (p b) x (p a)
    rw [dist_comm (p b) x,← eq] at tri
    linarith [nearest p x a]
  have strict := ((mul_lt_mul_of_pos_right big (mul_pos dp gp)).trans_le
    (mul_le_mul_of_nonneg_left wide (abs_nonneg _))).trans_le
    (pay.trans (mul_le_mul (unit off q b) top dist_nonneg (by positivity)))
  rw [← eq] at strict
  by_contra! bad
  have rev := mul_le_mul_of_nonneg_left bad.le
    (show 0 ≤ 2 * gap p x ^ 2 * slope p q x * dist x (p a) by positivity)
  linarith only [strict,rev]

theorem share (dp : 0 < δ) (off : ∀ i, x ≠ p i)
    (near : δ^2 * dist x (p a) ≤ gap p x)
    (big : 2 * δ * gap p x * slope p q x * dist x (p a)^2 < |q i|) :
    δ^3 * (slope p q x * dist x (p a)^3) < |q i| := by
  have sn : 0 ≤ slope p q x := sum_nonneg fun _ _ => by positivity
  have rev := mul_le_mul_of_nonneg_left near
    (show 0 ≤ δ * slope p q x * dist x (p a)^2 by positivity)
  have := gap_pos off
  have nn : 0 ≤ δ * gap p x * slope p q x * dist x (p a)^2 := by positivity
  linarith only [rev,big,nn]

theorem apart (h : Best p q i j) (hp : Function.Injective p) (off : ∀ i, x ≠ p i)
    (edge : a = i ∨ a = j) (dp : 0 < δ) (one : δ ≤ 1)
    (wide : δ * gap p x ≤ dist (p i) (p j))
    (big : 2 * δ * gap p x * slope p q x * dist x (p a)^2 < |q i|) :
    δ^3 * (slope p q x * dist x (p a)^3) < |q a| ∧
      ∀ b, a ≠ b → δ^6 * dist x (p a) ≤ dist (p a) (p b) := by
  have near := radius h off dp one wide big
  have lt := share dp off near big
  refine ⟨lt.trans_le (mass h hp edge),fun b ne => ?_⟩
  have qa : 0 < |q a| := by
    have sn : 0 ≤ slope p q x := sum_nonneg fun _ _ => by positivity
    exact (show 0 ≤ δ^3 * (slope p q x * dist x (p a)^3) by positivity).trans_lt
      (lt.trans_le (mass h hp edge))
  have mul := (mul_le_mul_of_nonneg_left (unit off q a) (pow_nonneg dp.le 3)).trans lt.le
  have lo := (mul_le_mul_of_nonneg_left near dp.le).trans wide
  apply le_of_mul_le_mul_left _ qa
  refine le_trans ?_ ((mul_le_mul mul lo (by positivity) (abs_nonneg _)).trans (h.le a b ne))
  exact le_of_eq (by ring)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePair
