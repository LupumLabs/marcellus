import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentMiss
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentPatch

/-! # A common grouped scale without selecting a nearest site

Under a prescribed clearance r, all spatial layouts, including those
with transfers crossing the cutoff, have grouped slope at most
the retained absolute charge divided by r³ plus the transported
first moment divided by r⁴. Neither term counts new labels separately.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentFull

open RayMomentBase RaySignedPlan RaySignedCloud RaySignedPair RaySplit RaySignedEmbed Finset

set_option autoImplicit false
noncomputable section

variable {n m l : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {P : Fin m → Space} {Q : Fin m → ℝ} {f : Fin n → Fin m}
  {x c : Space} {s : Finset (Fin m)} {r : ℝ}

def total (q : Fin n → ℝ) := ∑ i, |q i|

theorem retained (ext : Extends f p q P Q) : total Q = total q := by
  symm
  apply Fintype.sum_of_injective f ext.inj
  · intro i hi
    rw [ext.zero i hi,abs_zero]
  intro i
  rw [ext.charges]

theorem dual {α : Type} [Fintype α] [DecidableEq α] {d : ℕ} {u : Finset α}
    {F D : α → ℝ} {t : ℝ} (rp : 0 < r) (le : r ≤ t)
    (nn : ∀ i, 0 ≤ F i) (out : ∀ i ∈ uᶜ, r ≤ D i) :
    (∑ i ∈ u, F i) / t^d + (∑ i ∈ uᶜ, F i / D i^d) ≤ (∑ i, F i) / r^d := by
  rw [← sum_add_sum_compl u F,add_div]
  apply add_le_add (div_le_div_of_nonneg_left (sum_nonneg fun i _ => nn i)
    (by positivity) (pow_le_pow_left₀ rp.le le _))
  rw [sum_div]
  exact sum_le_sum fun i hi => div_le_div_of_nonneg_left (nn i)
    (by positivity) (pow_le_pow_left₀ rp.le (out i hi) _)

theorem bound (h : Layout P x c s) (rp : 0 < r) (le : r ≤ dist x c)
    (a : Plan m l) (Q : Fin m → ℝ) :
    gauge P Q a x c s ≤ total Q / r^3 + moment P a / r^4 := by
  have far (i) (hi : i ∈ sᶜ) : r ≤ dist c (P i) := by
    linarith only [le,rp,h.far i hi]
  have pair (j) (hj : j ∈ (inner a s)ᶜ) :
      r ≤ radius c (P (a.left j)) (P (a.right j)) := by
    have no := mem_compl.mp hj
    simp only [RaySignedCloud.inner,mem_filter,mem_univ,true_and,not_or] at no
    exact le_min (far _ (mem_compl.mpr no.1)) (far _ (mem_compl.mpr no.2))
  rw [RayMomentBase.gauge,exterior,add_add_add_comm]
  apply add_le_add
  · exact dual rp le (fun _ => abs_nonneg _) far
  exact dual rp le (fun _ => by positivity) pair

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentFull
