import Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Arc

/-! # The spatial arc stays away from every genuine source

Multiply the signed moment equations by the product of cubed distances to the distinct
sites. The resulting continuous equations hold on the entire closure. At a source all
terms from other sites vanish, leaving a nonzero multiple of the source displacement
from the centre unless the total charge at this site cancels.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Clearance

open Chart Plane Cell Section Birth Growth Exit Centre Arc Filter Topology Set Challenge
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l : Fin n}
  {x : Param} {X P : Space} {j : Fin 3}

/-- Each source position appears only once, even with repeated labels. -/
def sites (p : Fin n → Space) : Finset Space := Finset.univ.image p

/-- Combined charge at P. -/
def charge (p : Fin n → Space) (q : Fin n → ℝ) (P : Space) : ℝ :=
  ∑ i, if p i = P then q i else 0

/-- Cleared equation for one coordinate of the signed barycentre. -/
def cleared (p : Fin n → Space) (q : Fin n → ℝ) (x : Param) (j : Fin 3)
    (X : Space) : ℝ :=
  ∑ i, q i * (p i j - snap x j) * ∏ P ∈ (sites p).erase (p i), dist X P ^ 3

theorem mem_sites : P ∈ sites p ↔ P ∈ range p := by simp [sites, Set.mem_range]

theorem charge_eq (hinj : Function.Injective p) (q : Fin n → ℝ) (i : Fin n) :
    charge p q (p i) = q i := by simp [charge, hinj.eq_iff]

theorem continuous (p : Fin n → Space) (q : Fin n → ℝ) (x : Param) (j : Fin 3) :
    Continuous (cleared p q x j) := by
  unfold cleared
  fun_prop

theorem clear (hX : X ∉ range p) (q : Fin n → ℝ) (x : Param) (j : Fin 3) :
    cleared p q x j X =
      ((∑ i, q i * p i j * (dist X (p i))⁻¹ ^ 3) - snap x j * total p q X) *
        ∏ P ∈ sites p, dist X P ^ 3 := by
  rw [cleared, total, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : dist X (p i) ≠ 0 := dist_ne_zero.mpr fun e => hX ⟨i, e.symm⟩
  rw [← Finset.mul_prod_erase _ _ (mem_sites.mpr (mem_range_self i))]
  field_simp

theorem at_site (hP : P ∈ range p) (q : Fin n → ℝ) (x : Param) (j : Fin 3) :
    cleared p q x j P = charge p q P * (P j - snap x j) *
      ∏ Q ∈ (sites p).erase P, dist P Q ^ 3 := by
  rw [cleared, charge, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases e : p i = P
  · simp [e]
  have g : P ∈ (sites p).erase (p i) := Finset.mem_erase.mpr ⟨Ne.symm e, mem_sites.mpr hP⟩
  rw [Finset.prod_eq_zero g (by simp), if_neg e, mul_zero, zero_mul, zero_mul]

/-- Throughout the trace the denominator is strictly negative and the centre is fixed. -/
theorem along (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (h : Start p q x) (m : X ∈ Arc.trace p q x) :
    total p q X < Contact.lap (Contact.physical p q) x ∧
      total p q X < 0 ∧ centre p q X = x := by
  obtain ⟨r, hr, run, mx⟩ := m
  obtain ⟨ht, he, _⟩ := origin hp hq h.away h.pos h.peak hr run mx
  obtain ⟨e, neg⟩ := moment hp h.away h.pos h.peak
  rw [e] at neg
  exact ⟨ht, ht.trans (neg_of_mul_neg_right neg h.pos.le), he⟩

theorem equation (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (h : Start p q x) (m : X ∈ closure (Arc.trace p q x)) (j : Fin 3) :
    cleared p q x j X = 0 := by
  refine closure_minimal ?_ (isClosed_eq (continuous p q x j) continuous_const) m
  intro Y hY
  obtain ⟨_, neg, e⟩ := along hp hq h hY
  obtain ⟨_, _, _, peak⟩ := hY
  have off : Y ∉ range p := by
    rintro ⟨i, hi⟩
    exact peak.1.1.ne' (by rw [← hi, hp.plane])
  change cleared p q x j Y = 0
  rw [clear off]
  refine mul_eq_zero_of_left (sub_eq_zero.mpr ?_) _
  fin_cases j
  · exact (div_eq_iff neg.ne).mp (congrArg Prod.fst e)
  · exact (div_eq_iff neg.ne).mp (congrArg Prod.snd e)
  simp [snap, hp.plane]

/-- A point of the closed arc that coincides with source labels must have zero
combined charge. This exclusion does not require an injective labelling. -/
theorem collision (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (h : Start p q x) (m : X ∈ closure (Arc.trace p q x)) (hX : X ∈ range p) :
    charge p q X = 0 := by
  by_contra hn
  have g : ∏ P ∈ (sites p).erase X, dist X P ^ 3 ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun P hP => ?_
    exact pow_ne_zero _ (dist_ne_zero.mpr (Finset.mem_erase.mp hP).1.symm)
  have e : X = snap x := by
    ext j
    have w := equation hp hq h m j
    rw [at_site hX] at w
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp w).resolve_right g)).resolve_left hn)
  exact h.away (e ▸ hX)

theorem away (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (hinj : Function.Injective p) (hne : ∀ i, q i ≠ 0) (h : Start p q x)
    (m : X ∈ closure (Arc.trace p q x)) : X ∉ range p := by
  rintro ⟨i, rfl⟩
  exact hne i ((charge_eq hinj q i).symm.trans (collision hp hq h m (mem_range_self i)))

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Clearance
