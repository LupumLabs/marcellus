import Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Growth

/-! # A finite obstruction to continuation

An upper-sphere maximum reached from a planar maximum must lie close to a positive source
of negative ordinate. This gives an explicit radial shell test and an upper bound on the
length of any uninterrupted family. No compactness or terminal regularity is assumed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Shell

open Chart Plane Cell Section Birth Growth Filter Topology Set Challenge

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l : Fin n}
  {x : Param} {r K : ℝ} {X : Space}

/-- The total magnitude of the negative vertical coefficients. -/
def mass (p : Fin n → Space) (q : Fin n → ℝ) : ℝ :=
  ∑ i, max (-(q i * p i 1)) 0

theorem mass_pos (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (hm : Contact.moment p q x < 0) : 0 < mass p q := by
  obtain ⟨i, hi, h⟩ := far_source hp hq hm
  exact Finset.sum_pos' (fun _ _ => le_max_right ..)
    ⟨i, Finset.mem_univ _, lt_max_of_lt_left (neg_pos.mpr (mul_neg_of_pos_of_neg hi h))⟩

theorem negative (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    {i : Fin n} (hi : q i * p i 1 < 0) : 0 < q i ∧ p i 1 < 0 := by
  have hk : i ≠ k := by rintro rfl; simp [hp.left] at hi
  have hl : i ≠ l := by rintro rfl; simp [hp.right] at hi
  exact (mul_neg_iff.mp hi).resolve_right fun h => (hq i hk hl).not_gt h.1

/-- At least one far source enters the distance threshold determined by the
initial moment, even if other far sources are arbitrarily distant. -/
theorem close (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (hm : Contact.moment p q x < 0) (hX : 0 < X 2)
    (h : (∑ i, q i * p i 1 * (dist X (p i))⁻¹ ^ 3) < Contact.moment p q x) :
    ∃ i, 0 < q i ∧ p i 1 < 0 ∧
      -Contact.moment p q x * dist X (p i) ^ 3 < mass p q := by
  have hw := mass_pos hp hq hm
  have g := mul_lt_mul_of_pos_right h hw
  rw [Finset.sum_mul, mul_comm (Contact.moment p q x)] at g
  have e : mass p q * Contact.moment p q x =
      ∑ i, max (-(q i * p i 1)) 0 * Contact.moment p q x := Finset.sum_mul ..
  rw [e] at g
  obtain ⟨i, _, hi⟩ := Finset.exists_lt_of_sum_lt g
  have hn : q i * p i 1 < 0 := by
    by_contra! bad
    exact hi.not_ge ((mul_nonpos_of_nonneg_of_nonpos (le_max_right ..) hm.le).trans
      (mul_nonneg (mul_nonneg bad (by positivity)) hw.le))
  obtain ⟨h₁, h₂⟩ := negative hp hq hn
  have hd : 0 < dist X (p i) :=
    dist_pos.mpr fun e => hX.ne' (by rw [e, hp.plane])
  rw [max_eq_left (neg_nonneg.mpr hn.le), mul_assoc, inv_pow, inv_mul_eq_div, neg_mul,
    ← mul_neg] at hi
  refine ⟨i, h₁, h₂, (lt_div_iff₀ (pow_pos hd 3)).mp ?_⟩
  by_contra! bad
  exact hi.not_ge (mul_le_mul_of_nonpos_left bad hn.le)

/-- Every radius reached before the first missing maximum lies in the union of
explicit open shells about the distances to the far sources. -/
theorem shell (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (hx : snap x ∉ range p) (hy : 0 < x.2)
    (mx : Local.NondegenerateLocalMax (Contact.physical p q) x)
    (hr : 0 < r) (run : Run p q x r) :
    ∃ i, 0 < q i ∧ p i 1 < 0 ∧
      -Contact.moment p q x * |r - dist (snap x) (p i)| ^ 3 < mass p q := by
  obtain ⟨X, m⟩ := run r ⟨hr, le_rfl⟩
  have h := (growth hp hq hx hy mx hr run m).1
  have hm := (moment hp hx hy mx).2
  obtain ⟨i, hi, hη, g⟩ := close hp hq hm m.1.1 h
  have hd : dist X (snap x) = r :=
    (show X ∈ hemisphere x r by rw [← sphere hy hr.le]; exact m.1).2
  have le := abs_dist_sub_le X (p i) (snap x)
  rw [hd, dist_comm (p i)] at le
  exact ⟨i, hi, hη, lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) le 3) (neg_nonneg.mpr hm.le)) g⟩

/-- A gap in these radial shells forces a hemisphere with no nondegenerate maximum. -/
theorem missing (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (hx : snap x ∉ range p) (hy : 0 < x.2)
    (mx : Local.NondegenerateLocalMax (Contact.physical p q) x)
    (hr : 0 < r)
    (gap : ∀ i, 0 < q i → p i 1 < 0 →
      mass p q ≤ -Contact.moment p q x * |r - dist (snap x) (p i)| ^ 3) :
    ∃ d ∈ Ioc 0 r, ¬ ∃ X, Maximum (potential q p) (A x) (B x) (level x d) X := by
  by_contra! cover
  obtain ⟨i, hi, h, lt⟩ := shell hp hq hx hy mx hr cover
  exact lt.not_ge (gap i hi h)

theorem bounded (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (hx : snap x ∉ range p) (hy : 0 < x.2)
    (mx : Local.NondegenerateLocalMax (Contact.physical p q) x) :
    BddAbove {r | 0 < r ∧ Run p q x r} := by
  obtain ⟨D, hd⟩ := (finite_range fun i => dist (snap x) (p i)).bddAbove
  have hm := neg_pos.mpr (moment hp hx hy mx).2
  let K := max 1 (mass p q / -Contact.moment p q x)
  have hk : 1 ≤ K := le_max_left ..
  refine ⟨D + K, ?_⟩
  rintro r ⟨hr, h⟩
  obtain ⟨i, _, _, lt⟩ := shell hp hq hx hy mx hr h
  have hi := hd (mem_range_self i)
  change dist (snap x) (p i) ≤ D at hi
  by_contra! bad
  have hk' : K ≤ |r - dist (snap x) (p i)| := le_trans (by linarith) (le_abs_self _)
  have le : mass p q / -Contact.moment p q x ≤ |r - dist (snap x) (p i)| ^ 3 :=
    (le_max_right _ _).trans (hk'.trans (le_self_pow₀ (hk.trans hk') (by decide)))
  rw [div_le_iff₀ hm, mul_comm] at le
  exact lt.not_ge le

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Shell
