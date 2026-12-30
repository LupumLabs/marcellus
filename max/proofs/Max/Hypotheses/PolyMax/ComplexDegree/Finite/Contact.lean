import Max.Hypotheses.PolyMax.ComplexDegree.Finite.Weights
import Max.Hypotheses.PolyMax.ComplexDegree.Geometry.Support

/-! # Nonsite limits use every null label -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {j : Fin n} {a : Fin n → ℂ}
  {u : Ultrafilter ℂ} {z : ℂ → Lift.Point n}
  {x : V} {f : Fin n → ℂ}

/-- A single null column cannot cancel a displacement of nonzero
bilinear square. -/
theorem Contact.two {s : Finset (Fin n)} (h : Contact p j s x f)
    (nj : quad x (p j) ≠ 0) : 2 ≤ s.card := by
  by_contra! small
  apply nj
  have eq := eq_neg_of_add_eq_zero_left h.balance
  rw [quad_eq, ← arm, eq]
  rcases show s.card = 0 ∨ s.card = 1 by omega with c | c
  · rw [Finset.card_eq_zero.mp c]
    simp [square]
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp c
  have z := h.null i (by simp)
  rw [quad_eq, ← arm] at z
  rw [Finset.sum_singleton, ← neg_smul, square_smul, z, mul_zero]

namespace Flow

private theorem normalize_limit (h : Flow p j a u z)
    (hx : Tendsto (fun t => pos (z t)) u (𝓝 x))
    (hf : Tendsto (weights j a z) u (𝓝 f)) :
    f j ≠ 0 ∧ j ∉ nulls p x ∧ Contact p j (nulls p x) x (fun i => f i / f j) := by
  have rad (i) : f i ^ 2 * quad x (p i) ^ 3 = (if i = j then 1 else 0) := by
    have eq := h.radial_limit hx (b := fun _ => 1) (f := f)
      (by simpa only [one_smul] using hf) tendsto_const_nhds i
    by_cases e : i = j <;> simpa [e] using eq
  have key := rad j
  rw [if_pos rfl] at key
  have nz : f j ≠ 0 := by
    intro e
    rw [e] at key
    norm_num at key
  have weak : j ∉ nulls p x := by
    intro hit
    rw [mem_nulls.mp hit] at key
    norm_num at key
  have g : Tendsto (fun t => (f j)⁻¹ • weights j a z t) u (𝓝 (fun i => f i / f j)) := by
    have eq : (fun i => f i / f j) = (f j)⁻¹ • f := by
      funext i
      rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [eq]
    exact tendsto_const_nhds.smul hf
  have bal := h.balance_limit hx (b := fun _ => (f j)⁻¹) g
  have outside (i) (_ : i ∈ Finset.univ) (hi : i ∉ insert j (nulls p x)) :
      (f i / f j) • arm p x i = 0 := by
    simp only [Finset.mem_insert, mem_nulls, not_or] at hi
    have eq := rad i
    rw [if_neg hi.1] at eq
    have zero := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp eq).resolve_right
      (pow_ne_zero _ hi.2))
    rw [zero,zero_div,zero_smul]
  rw [← Finset.sum_subset (Finset.subset_univ _) outside, Finset.sum_insert weak,
    div_self nz, one_smul] at bal
  exact ⟨nz,weak,fun _ hi => mem_nulls.mp hi,bal⟩

theorem cut_weights (h : Flow p j a u z) (gp : General p)
    (hx : Tendsto (fun t => pos (z t)) u (𝓝 x)) (away : ∀ i, x ≠ embed (p i)) :
    j ∉ nulls p x ∧ 2 ≤ (nulls p x).card ∧
      ∃ f, Tendsto (weights j a z) u (𝓝 f) ∧ ∀ i ∈ nulls p x, f i ≠ 0 := by
  obtain ⟨f,hf⟩ := h.bounded_weights gp hx away
  obtain ⟨_,weak,contact⟩ := h.normalize_limit hx hf
  have lo := contact.two (mt mem_nulls.mpr weak)
  refine ⟨weak,lo,f,hf,fun i hi e => contact.nz gp weak lo i hi ?_⟩
  rw [e,zero_div]

end Flow

end
end Max.Hypotheses.PolyMax.ComplexDegree
