import Max.Hypotheses.PolyMax.ComplexDegree.Finite.Basic
import Max.Hypotheses.PolyMax.ComplexDegree.Geometry.Gram

/-! # Bounded force coefficients away from all sites -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {j : Fin n} {a : Fin n → ℂ}
  {u : Ultrafilter ℂ} {z : ℂ → Lift.Point n}
  {x : V} {f : Fin n → ℂ} {b : ℂ → ℂ} {d : ℂ}

def nulls (p : Fin n → Space) (x : V) : Finset (Fin n) :=
  Finset.univ.filter (fun i => quad x (p i) = 0)

@[simp] theorem mem_nulls {i : Fin n} : i ∈ nulls p x ↔ quad x (p i) = 0 := by
  simp [nulls]

theorem General.nulls_bound (gp : General p) (x : V) : (nulls p x).card ≤ 3 :=
  gp.null_card fun _ hi => mem_nulls.mp hi

/-- Along a nonsite limit the null columns have no dependence, even
when there is only one null label. -/
theorem General.vanish (gp : General p) (away : ∀ i, x ≠ embed (p i))
    (eq : ∑ i, f i • arm p x i = 0) (sup : ∀ i, i ∉ nulls p x → f i = 0) : f = 0 := by
  have bal : ∑ i ∈ nulls p x, f i • arm p x i = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [sup i hi, zero_smul])]
    exact eq
  funext k
  by_cases hk : k ∈ nulls p x
  · by_cases many : 2 ≤ (nulls p x).card
    · exact gp.null_free many ((gp.nulls_bound x).trans (by decide))
        (fun _ hi => mem_nulls.mp hi) bal k hk
    have pos := Finset.card_pos.mpr ⟨k,hk⟩
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (show (nulls p x).card = 1 by omega)
    rw [hi, Finset.sum_singleton] at bal
    rw [hi, Finset.mem_singleton] at hk
    subst k
    exact (smul_eq_zero.mp bal).resolve_right (sub_ne_zero.mpr (away i))
  exact sup k hk

namespace Flow

theorem balance_limit (h : Flow p j a u z) (hx : Tendsto (fun t => pos (z t)) u (𝓝 x))
    (hf : Tendsto (fun t => b t • weights j a z t) u (𝓝 f)) :
    ∑ i, f i • arm p x i = 0 := by
  have eq := tendsto_nhds_unique_of_eventuallyEq ((lim_sum hf).smul hx)
    (lim_bary p hf) (h.scaled_balance b)
  simp only [arm, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, eq, bary, sub_self]

theorem radial_limit (h : Flow p j a u z) (hx : Tendsto (fun t => pos (z t)) u (𝓝 x))
    (hf : Tendsto (fun t => b t • weights j a z t) u (𝓝 f))
    (hb : Tendsto b u (𝓝 d)) (i : Fin n) :
    f i ^ 2 * quad x (p i) ^ 3 = d ^ 2 * (if i = j then (1 : ℂ) else 0)^2 := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (((tendsto_pi_nhds.mp hf i).pow 2).mul ((lim_quad hx (p i)).pow 3))
    ((hb.pow 2).mul ((h.strength_limit i).pow 2)) ?_
  filter_upwards [h.radial i] with t ht
  rw [Pi.smul_apply, smul_eq_mul, mul_pow, mul_assoc, ht]

theorem bounded_weights (h : Flow p j a u z) (gp : General p)
    (hx : Tendsto (fun t => pos (z t)) u (𝓝 x)) (away : ∀ i, x ≠ embed (p i)) :
    ∃ f, Tendsto (weights j a z) u (𝓝 f) := by
  obtain ⟨b,f,d,nz,hf,hb⟩ := Escape.compactify u (weights j a z)
  have ne : d ≠ 0 := by
    intro zero
    apply nz.resolve_right (not_not.mpr zero)
    refine gp.vanish away (h.balance_limit hx hf) fun i hi => ?_
    have qn := mt mem_nulls.mpr hi
    have eq := h.radial_limit hx hf hb i
    rw [zero, zero_pow (by decide : 2 ≠ 0), zero_mul] at eq
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp eq).resolve_right (pow_ne_zero _ qn))
  exact ⟨_,Escape.rescale hf hb ne⟩

end Flow

end
end Max.Hypotheses.PolyMax.ComplexDegree
