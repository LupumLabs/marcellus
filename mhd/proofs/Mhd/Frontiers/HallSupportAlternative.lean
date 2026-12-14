import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Real.Basic

/-!
# A positive normal from deletion witnesses

Eliminating coordinates preserves strict positivity away from one prescribed
exception. Leaving just two coordinates gives the exchange rates between
each coordinate and a fixed one, hence an equation for the entire subspace.
-/

namespace Mhd.HallContrast

section
variable {ι : Type*} {S : Submodule ℝ (ι → ℝ)}
  (hn : ¬ ∃ x ∈ S, ∀ i, 0 < x i)
  (hd : ∀ i, ∃ x ∈ S, ∀ j, j ≠ i → 0 < x j)

include hn hd

/-- A nonnegative vector with one positive entry could repair the corresponding
deletion witness. Thus the only possible negative entry must be negative. -/
private theorem negative_exception {x : ι → ℝ} (hx : x ∈ S) {i k : ι}
    (hi : 0 < x i) (hk : ∀ j, j ≠ k → 0 ≤ x j) : x k < 0 := by
  apply lt_of_not_ge
  intro h
  obtain ⟨y, hy, hpos⟩ := hd i
  let c := max 0 ((1 - y i) / x i)
  refine hn ⟨_, S.add_mem hy (S.smul_mem c hx), fun j => ?_⟩
  change 0 < y j + c * x j
  by_cases hj : j = i
  · subst j
    exact zero_lt_one.trans_le (sub_le_iff_le_add'.mp ((div_le_iff₀ hi).mp (le_max_right _ _)))
  · have hxj : 0 ≤ x j := by
      by_cases he : j = k
      · exact he.symm ▸ h
      · exact hk j he
    exact add_pos_of_pos_of_nonneg (hpos j hj) (mul_nonneg (le_max_left _ _) hxj)

/-- Null out any set of coordinates while retaining a witness for each
surviving deletion. A positive combination cancels the next pivot. -/
private theorem eliminate_coordinates [DecidableEq ι] (t : Finset ι) :
    ∀ k ∉ t, ∃ x ∈ S, (∀ j ∈ t, x j = 0) ∧ ∀ j ∉ t, j ≠ k → 0 < x j := by
  induction t using Finset.induction_on with
  | empty =>
    intro k _
    obtain ⟨x, hx, h⟩ := hd k
    exact ⟨x, hx, by simp, fun j _ => h j⟩
  | @insert a t ha ih =>
    intro k hk
    rw [Finset.mem_insert, not_or] at hk
    obtain ⟨x, hx, xz, xp⟩ := ih k hk.2
    obtain ⟨y, hy, yz, yp⟩ := ih a ha
    have xa := xp a ha (Ne.symm hk.1)
    have ya : y a < 0 := by
      apply negative_exception hn hd hy (yp k hk.2 hk.1)
      intro j hj
      by_cases ht : j ∈ t
      · exact (yz j ht).ge
      · exact (yp j ht hj).le
    refine ⟨_, S.add_mem (S.smul_mem (-y a) hx) (S.smul_mem (x a) hy), ?_, ?_⟩
    · intro j hj
      change -y a * x j + x a * y j = 0
      rcases Finset.mem_insert.mp hj with rfl | ht
      · rw [neg_mul, mul_comm, neg_add_cancel]
      · rw [xz j ht, yz j ht, mul_zero, mul_zero, add_zero]
    · intro j hj hjk
      rw [Finset.mem_insert, not_or] at hj
      exact add_pos (mul_pos (neg_pos.mpr ya) (xp j hj.2 hjk)) (mul_pos xa (yp j hj.2 hj.1))

variable [Fintype ι]

/-- For a finite family of coordinates, minimal failure of strict positivity
forces a single linear equation with positive coefficients. -/
theorem support_alternative_finite (k : ι) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∀ x : ι → ℝ, x ∈ S ↔ ∑ i, w i * x i = 0 := by
  classical
  let e := fun (i j : ι) => if j = i then (1 : ℝ) else 0
  have pairs : ∀ i, ∃ c : ℝ, 0 < c ∧ e i - c • e k ∈ S := by
    intro i
    by_cases hik : i = k
    · exact ⟨1, zero_lt_one, by rw [hik, one_smul, sub_self]; exact S.zero_mem⟩
    let t := Finset.univ.filter fun j => j ≠ i ∧ j ≠ k
    obtain ⟨x, hx, xz, xp⟩ := eliminate_coordinates hn hd t k (by simp [t])
    have xi := xp i (by simp [t]) hik
    have xk : x k < 0 := by
      apply negative_exception hn hd hx xi
      intro j hj
      by_cases ht : j ∈ t
      · exact (xz j ht).ge
      · exact (xp j ht hj).le
    refine ⟨-((x i)⁻¹ * x k), neg_pos.mpr (mul_neg_of_pos_of_neg (inv_pos.mpr xi) xk), ?_⟩
    have he : e i - -((x i)⁻¹ * x k) • e k = (x i)⁻¹ • x := by
      funext j
      by_cases hji : j = i
      · subst j
        simp [e, hik, inv_mul_cancel₀ xi.ne']
      by_cases hjk : j = k
      · subst j
        simp [e, hji]
      simp [e, hji, hjk, xz j (by simp [t, hji, hjk])]
    rw [he]
    exact S.smul_mem _ hx
  obtain ⟨w, hw⟩ := Classical.axiomOfChoice pairs
  refine ⟨w, fun i => (hw i).1, fun x => ?_⟩
  have hm : x - (∑ i, w i * x i) • e k ∈ S := by
    have he : x - (∑ i, w i * x i) • e k = ∑ i, x i • (e i - w i • e k) := by
      funext j
      simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib, ← mul_assoc]
      by_cases hjk : j = k <;> simp [e, hjk, mul_ite, mul_comm]
    rw [he]
    exact S.sum_mem fun i _ => S.smul_mem _ (hw i).2
  constructor
  · intro hx
    have h := S.sub_mem hx hm
    rw [sub_sub_cancel] at h
    by_contra hne
    have hk := (S.smul_mem_iff hne).mp h
    have hpos : 0 < e k k := by simp [e]
    exact (negative_exception hn hd hk hpos (k := k) (by intro j hj; simp [e, hj])).not_ge hpos.le
  · intro hz
    rwa [hz, zero_smul, sub_zero] at hm

end

theorem support_alternative (S : Submodule ℝ (Fin 4 → ℝ))
    (hn : ¬ ∃ x ∈ S, ∀ i, 0 < x i)
    (hd : ∀ i, ∃ x ∈ S, ∀ j, j ≠ i → 0 < x j) :
    ∃ w : Fin 4 → ℝ, (∀ i, 0 < w i) ∧ ∀ x : Fin 4 → ℝ, x ∈ S ↔ ∑ i, w i * x i = 0 :=
  support_alternative_finite hn hd 0

end Mhd.HallContrast
