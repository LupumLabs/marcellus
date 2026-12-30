import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRadialStrong

/-! # The two radial regimes of a single clear cone

The partition is made once, using the original lower scale U. Raising
that scale as far as T preserves the interior labels. The decision for
each row compares the common interior mass with the exterior slope
times its own cubed axial radius. Equality can use either estimate.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRadialSplit

open Electrostatics Conditioned HeightLaurentWeight HeightAdaptiveRadialInner
open HeightLaurentCount Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c x : Space} {U T a b : ℝ}

def inside (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (U : ℝ) (i : Fin n) :=
  if dist c (p i) ≤ U/1024 then q i else 0

def outside (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (U : ℝ) (i : Fin n) :=
  if dist c (p i) ≤ U/1024 then 0 else q i

def radius (c x : Space) := x 0 - c 0

def upper (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (U : ℝ) (x : Space) :=
  mass (inside p q c U) ≤ radius c x ^ 3 * exterior p q c U

theorem sum (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (U : ℝ) :
    q = inside p q c U + outside p q c U := by
  ext i
  simp only [inside,outside,Pi.add_apply]
  split <;> simp

theorem below (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (U : ℝ) (i : Fin n) :
    |inside p q c U i| ≤ |q i| := by
  unfold inside
  split <;> simp

theorem near (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (U : ℝ) :
    Near p (inside p q c U) c U := by
  intro i hi
  exact of_not_not fun bad => hi (if_neg bad)

theorem far (clear : Clear p c U T) (smaller : b ≤ T) (q : Fin n → ℝ) :
    Far p (outside p q c U) c b := by
  intro i hi
  have ext := clear i (fun h => hi (if_pos h))
  linarith

theorem interior_eq (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (U : ℝ) :
    interior p q c U = mass (inside p q c U) / U^3 := by
  unfold HeightLaurentWeight.interior mass
  rw [sum_div]
  exact sum_congr rfl fun i _ => by
    unfold innerWeight inside
    split <;> simp

theorem exterior_eq (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (U : ℝ) :
    exterior p q c U = slope p (outside p q c U) c := by
  rw [exterior,Conditioned.slope]
  exact sum_congr rfl fun i _ => by
    unfold outerWeight outside
    split <;> simp

theorem shrink (clear : Clear p c U T) (le : U ≤ a) (low : b ≤ T) : Clear p c a b :=
  fun i hi => (mul_le_mul_of_nonneg_left low (by norm_num)).trans
    (clear i fun h => hi (h.trans (by linarith)))

theorem stable (clear : Clear p c U T) (tp : 0 < T) (lo : U ≤ a) (hi : a ≤ T)
    (q : Fin n → ℝ) :
    inside p q c a = inside p q c U ∧ outside p q c a = outside p q c U := by
  have eq (i) : dist c (p i) ≤ a/1024 ↔ dist c (p i) ≤ U/1024 := by
    refine ⟨fun h => by_contra fun no => ?_,fun h => by linarith⟩
    linarith only [h,hi,tp,clear i no]
  constructor <;> ext i <;> simp [inside,outside,eq]

theorem light (clear : Clear p c U T) (tp : 0 < T) (ap : 0 < a) (lo : U ≤ a)
    (hi : a ≤ T) (valid : upper p q c U x) (s : radius c x = 4*a) :
    interior p q c a ≤ 64 * exterior p q c a := by
  obtain ⟨e,f⟩ := stable clear tp lo hi q
  rw [interior_eq,exterior_eq,e,f,← exterior_eq,div_le_iff₀ (by positivity)]
  rw [upper,s] at valid
  linarith only [valid]

theorem heavy (valid : ¬ upper p q c U x) (s : b = 4*radius c x) :
    b^3*slope p (outside p q c U) c ≤ 64 * mass (inside p q c U) := by
  rw [s,← exterior_eq]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (le_of_not_ge valid)
    (by norm_num : (0:ℝ) ≤ 64))

theorem range (h : Region c U T 2 x) : 0 < radius c x ∧
    4*U ≤ radius c x ∧ 4*radius c x ≤ T := by
  obtain ⟨s,w,pos,first,_,low,high,rfl⟩ := h
  simp only [radius,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,first,mul_one,add_sub_cancel_left]
  norm_num at low high
  exact ⟨pos,low,high⟩

theorem move (h : Region c U T 2 x) (lo : 4*a ≤ radius c x) (hi : 4*radius c x ≤ b) :
    Region c a b 2 x := by
  obtain ⟨s,w,pos,first,small,_,_,rfl⟩ := h
  simp only [radius,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,first,mul_one,
    add_sub_cancel_left] at lo hi
  exact ⟨s,w,pos,first,small,by norm_num; exact lo,by norm_num; exact hi,rfl⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRadialSplit
