import Max.Hypotheses.PolyMax.Extremal.Directions
import Max.Hypotheses.PolyMax.Extremal.Moments
import Max.Hypotheses.PolyMax.JetOrder

/-! # Rigidity at the highest possible field order

Adjoin the origin to the inverted displacements, balancing the constant
moment there. A separating projection forces every weight to be nonzero.
Projection along any secant then precludes a singleton fiber.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics EuclideanGeometry

set_option autoImplicit false
noncomputable section

namespace Extremal

private theorem rigidity {ι : Type*} [Fintype ι] [Nontrivial ι] {n : ℕ}
    {w : ι → Space} {c : ι → ℂ} (card : Fintype.card ι = n + 1)
    (hw : Function.Injective w) (hc : ∃ i, c i ≠ 0)
    (mom : ∀ z : NullDirection, ∀ k < n, ∑ i, c i * z.coord (w i) ^ k = 0) :
    (∀ i, c i ≠ 0) ∧ Collinear ℝ (Set.range w) := by
  classical
  obtain ⟨a, ha⟩ := hc
  obtain ⟨z, hz⟩ := NullDirection.exists_injOn (Set.finite_range w)
  have inj : Function.Injective (fun i => z.coord (w i)) :=
    fun i j h => hw (hz (Set.mem_range_self i) (Set.mem_range_self j) h)
  have ne (i) : c i ≠ 0 := by
    intro h
    apply mul_ne_zero ha (product_ne_zero_at a (fun j hj => inj.ne hj))
    rw [weighted_product card (mom z), ← weighted_product card (mom z) i, h, zero_mul]
  refine ⟨ne, collinear_of_secants hw ?_⟩
  intro i j hij b
  obtain ⟨u, hu⟩ := axis_projection (sub_ne_zero.mpr (hw.ne hij))
  have eq : u.coord (w i) = u.coord (w j) := by
    rw [← sub_eq_zero, ← map_sub, hu]
    exact ⟨1, one_smul _ _⟩
  obtain ⟨l, hl, h⟩ := no_singleton card (mom u) hij eq b (ne b)
  have he : u.coord (w l - w b) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨r, hr⟩ := (hu _).mp he
  have hne : r ≠ 0 := by
    rintro rfl
    exact sub_ne_zero.mpr (hw.ne hl) (hr.symm.trans (zero_smul _ _))
  exact ⟨l, hl, r⁻¹, by rw [← hr, inv_smul_smul₀ hne]⟩

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

theorem moments (away : ∀ i, x ≠ p i)
    (zero : ∀ k < n - 1, iteratedFDeriv ℝ k (field p q) x = 0)
    (z : NullDirection) (k : ℕ) (hk : k < n - 1) :
    ∑ i, (q i / dist x (p i) : ℝ) * z.node x (p i) ^ (k + 1) = 0 := by
  have h := z.contract_field away q k
  rw [zero k hk, map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (NullDirection.factor_ne_zero _ _)

theorem rigidity_field (hp : Function.Injective p) (hq : ∃ i, q i ≠ 0)
    (away : ∀ i, x ≠ p i) (zero : ∀ k < n - 1, iteratedFDeriv ℝ k (field p q) x = 0) :
    (∀ i, q i ≠ 0) ∧ Kelvin.potential p q x ≠ 0 ∧ Collinear ℝ (insert x (Set.range p)) := by
  let w : Option (Fin n) → Space := fun i => i.elim 0 (fun j => inversion 0 1 (x - p j))
  let c : Option (Fin n) → ℂ := fun i =>
    i.elim (-(Kelvin.potential p q x : ℂ)) (fun j => (q j / dist x (p j) : ℝ))
  have hw : Function.Injective w := by
    have hn (i) : w (some i) ≠ 0 :=
      (inversion_eq_center one_ne_zero).not.mpr (sub_ne_zero.mpr (away i))
    rintro (_ | i) (_ | j) h
    · rfl
    · exact (hn j h.symm).elim
    · exact (hn i h).elim
    · exact congrArg some (hp (sub_right_injective (inversion_injective 0 one_ne_zero h)))
  have mom (z : NullDirection) (k : ℕ) (hk : k < n) : ∑ i, c i * z.coord (w i) ^ k = 0 := by
    rw [Fintype.sum_option]
    cases k with
    | zero => simp [c, Kelvin.potential]
    | succ k =>
      rw [show w none = 0 from rfl, map_zero, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_add]
      exact moments away zero z k (by omega)
  obtain ⟨a, ha⟩ := hq
  letI : Nontrivial (Option (Fin n)) := ⟨some a, none, Option.some_ne_none a⟩
  have hc : c (some a) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_ne_zero ha (dist_ne_zero.mpr (away a)))
  obtain ⟨all, line⟩ := rigidity (n := n) (by simp) hw ⟨some a, hc⟩ mom
  refine ⟨fun i hi => all (some i) (by simp [c, hi]), ?_, ?_⟩
  · intro hz
    exact all none (by simp [c, hz])
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (show (0 : Space) ∈ Set.range w from ⟨none, rfl⟩)).mp line
  rw [collinear_iff_of_mem (Set.mem_insert x (Set.range p))]
  refine ⟨v, ?_⟩
  rintro y (rfl | ⟨i, rfl⟩)
  · exact ⟨0, by simp⟩
  obtain ⟨r, hr⟩ := hv _ (Set.mem_range_self (some i))
  have eq : x - p i = inversion 0 1 (w (some i)) := (inversion_inversion 0 one_ne_zero _).symm
  rw [inversion, hr] at eq
  simp only [vadd_eq_add, vsub_eq_sub, add_zero, sub_zero, smul_smul] at eq
  refine ⟨-((1 / dist (r • v) 0) ^ 2 * r), ?_⟩
  rw [vadd_eq_add, neg_smul, ← eq]
  abel

end Extremal

end
end Max.Hypotheses.PolyMax
