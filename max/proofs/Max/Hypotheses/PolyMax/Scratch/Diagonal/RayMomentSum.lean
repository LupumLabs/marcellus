import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentOuter

/-! # Four disjoint lists for a signed derivative

The retained charges are partitioned by their sites. The transfers
are partitioned by whether at least one endpoint belongs to the near
set. The exact field derivative uses the physical sum with the plan
applied. No separate signed-input equation is assumed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentSum

open Resolution.BranchCuspKernel RayMomentBase RaySignedPlan RaySignedCloud RaySplit
open RayMomentInner RayMomentOuter Finset

set_option autoImplicit false
noncomputable section

variable {n l k : ℕ} {p : Fin n → Space} {x y c : Space} {s : Finset (Fin n)}
  {ε C : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K F : Space → E} {q : Fin n → ℝ} {a : Plan n l}

def raw (p : Fin n → Space) (q : Fin n → ℝ) (K : Space → E) (y : Space) (s : Finset (Fin n)) :=
  ∑ i ∈ s, q i • K (y-p i)

def edges (p : Fin n → Space) (a : Plan n l) (K : Space → E) (y : Space) (u : Finset (Fin l)) :=
  ∑ j ∈ u, a.strength j • (K (y-p (a.left j))-K (y-p (a.right j)))

def last (p : Fin n → Space) (q : Fin n → ℝ) (a : Plan n l) (K : Space → E) (y : Space)
    (s : Finset (Fin n)) := raw p q K y sᶜ + edges p a K y (inner a s)ᶜ

theorem split (src : Sources p (add q a) K F) (off : ∀ i, y ≠ p i) (s : Finset (Fin n)) :
    F y = raw p q K y s + edges p a K y (inner a s) + last p q a K y s := by
  rw [src y off,last,add_add_add_comm,raw,raw,edges,edges,sum_add_sum_compl,
    sum_add_sum_compl,← sub_eq_iff_eq_add']
  simp only [add,add_smul,sum_smul,sum_add_distrib,add_sub_cancel_left]
  rw [sum_comm]
  simp [sub_smul,ite_smul,sum_sub_distrib,smul_sub]

theorem scale {I : Type} {u : Finset I} {r : ℝ} {f : I → E} {g : I → ℝ}
    (rp : 0 ≤ r) (w : I → ℝ) (h : ∀ i ∈ u, r * ‖f i‖ ≤ C * g i) :
    r * ‖∑ i ∈ u, w i • f i‖ ≤ C * ∑ i ∈ u, |w i| * g i := by
  apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) rp).trans
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [norm_smul,Real.norm_eq_abs,mul_left_comm,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)

theorem outer (b : Bounds K (k+3) C) (h : Layout p x c s)
    (hy : dist x y ≤ dist x c / 2) (far : Far p x c s ε) (q : Fin n → ℝ) (a : Plan n l) :
    dist x c^k * ‖last p q a K y s‖ ≤ 2^(k+4)*C*ε^k * exterior p q a c s := by
  have rp : 0 ≤ dist x c ^ k := by positivity
  have m := scale rp q (fun _ hi => RayMomentOuter.single b h hy far hi)
  have d := scale rp a.strength (fun _ hi => RayMomentOuter.transfer b h hy far a hi)
  apply (mul_le_mul_of_nonneg_left (norm_add_le ..) rp).trans
  rw [mul_add,exterior,mul_add]
  exact add_le_add (by simpa only [raw,atoms,mul_one_div] using m)
    (by simpa only [edges,pairs,← mul_div_assoc] using d)

theorem mono (b : Bounds K (k+3) C) (h : Quiet p x c s ε) (q : Fin n → ℝ) :
    dist x c^k * ‖raw p q K x s - RayDipoleInside.net q s • K (x-c)‖ ≤
      16*C*ε * (load q s / dist x c^3) := by
  rw [raw,RayDipoleInside.net,sum_smul,← sum_sub_distrib]
  simp_rw [← smul_sub]
  have est := scale (C := 16*C*ε) (g := fun _ => 1 / dist x c^3)
    (show 0 ≤ dist x c^k by positivity) q
    (fun i hi => (RayMomentInner.single b h hi).trans_eq (mul_one_div ..).symm)
  simpa only [load,mul_one_div,sum_div] using est

theorem dipole (b : Bounds K (k+3) C) (h : Quiet p x c s ε) (a : Plan n l) :
    dist x c^k * ‖edges p a K x (inner a s) - fderiv ℝ K (x-c) (vector p a s)‖ ≤
      4*C*ε * (carry p a s / dist x c^4) := by
  rw [edges,vector,map_sum]
  simp_rw [map_smul]
  rw [← sum_sub_distrib]
  simp_rw [← smul_sub]
  have est := scale (C := 4*C*ε)
    (g := fun j => dist (p (a.left j)) (p (a.right j)) / dist x c^4)
    (show 0 ≤ dist x c^k by positivity) a.strength
    (fun j hj => (RayMomentInner.transfer b h a hj).trans_eq (mul_div_assoc ..))
  simpa only [carry,sum_div,← mul_div_assoc] using est

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentSum
