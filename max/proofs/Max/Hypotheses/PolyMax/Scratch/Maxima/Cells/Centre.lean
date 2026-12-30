import Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Exit

/-! # Recovering a sphere from a constrained stationary point

The signed inverse-cube total and two horizontal moments recover the stationary
section through a spatial point whenever its vertical moment is nonzero. For spheres
of positive centre ordinate, the centre is the signed inverse-cube barycentre.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Centre

open Chart Plane Cell Section Birth Growth Filter Topology Set Challenge

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l : Fin n}
  {x y : Param} {a b c a' b' c' r s : ℝ} {X : Space}

def total (p : Fin n → Space) (q : Fin n → ℝ) (X : Space) : ℝ :=
  ∑ i, q i * (dist X (p i))⁻¹ ^ 3

def horizontal (p : Fin n → Space) (q : Fin n → ℝ) (X : Space) : ℝ :=
  ∑ i, q i * p i 0 * (dist X (p i))⁻¹ ^ 3

def vertical (p : Fin n → Space) (q : Fin n → ℝ) (X : Space) : ℝ :=
  ∑ i, q i * p i 1 * (dist X (p i))⁻¹ ^ 3

/-- Signed barycentre. The denominator will be proved negative along each branch. -/
def centre (p : Fin n → Space) (q : Fin n → ℝ) (X : Space) : Param :=
  (horizontal p q X / total p q X, vertical p q X / total p q X)

/-- The two scalar stationarity identities in physical distances. -/
def Balance (p : Fin n → Space) (q : Fin n → ℝ) (a b : ℝ) (X : Space) : Prop :=
  total p q X = 2 * a * vertical p q X ∧ horizontal p q X = -b * vertical p q X

theorem left (hp : Marks p k l) (hX : X ∈ upper a b c)
    (crit : fderiv ℝ (profile p q k l a b c) (coord X) = 0) :
    ∑ i, q i * (ca p a b i * (dist X (p i))⁻¹ ^ 3) = 0 := by
  have h := Cone.critical_a (Section.regular p hX) crit
  have pos := (coord_pos hX.1).1
  have e : ∑ i, weight q k l i * (ca p a b i * (dist X (p i))⁻¹ ^ 3) =
      -q k * (coord X).1 ^ 3 := by
    rw [← h, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [atom_eq hp hX]
    field_simp
  have hk : ca p a b k = 1 := by simp [ca, Circle.lamA, hp.left]
  have hl : ca p a b l = 0 := by simp [ca, Circle.lamA, hp.right]
  simp only [weight, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, hk, hl, mark_left hp] at e
  linarith

theorem right (hp : Marks p k l) (hX : X ∈ upper a b c)
    (crit : fderiv ℝ (profile p q k l a b c) (coord X) = 0) :
    ∑ i, q i * (cb p a b i * (dist X (p i))⁻¹ ^ 3) = 0 := by
  have h := Cone.critical_b (Section.regular p hX) crit
  have pos := (coord_pos hX.1).2
  have e : ∑ i, weight q k l i * (cb p a b i * (dist X (p i))⁻¹ ^ 3) =
      -q l * (coord X).2 ^ 3 := by
    rw [← h, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [atom_eq hp hX]
    field_simp
  have hk : cb p a b k = 0 := by simp [cb, Circle.lamB, hp.left]
  have hl : cb p a b l = 1 := by simp [cb, Circle.lamB, hp.right]
  simp only [weight, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, hk, hl, mark_right hp] at e
  linarith

/-- No sign or nondegeneracy condition is needed for the two moment identities. -/
theorem balance (hp : Marks p k l) (hX : X ∈ upper a b c)
    (crit : fderiv ℝ (profile p q k l a b c) (coord X) = 0) : Balance p q a b X := by
  have h₁ := left hp hX crit
  have h₂ := right hp hX crit
  constructor
  · rw [← sub_eq_zero, ← (congrArg₂ (· + ·) h₁ h₂).trans (add_zero _)]
    simp only [total, vertical, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold ca cb Circle.lamA Circle.lamB
    ring
  rw [← sub_eq_zero, ← (congrArg₂ (· - ·) h₂ h₁).trans (sub_zero _)]
  simp only [horizontal, vertical, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold ca cb Circle.lamA Circle.lamB
  ring

theorem at_max (hp : Marks p k l) (hX : X ∈ upper a b c)
    (m : IsLocalMaxOn (potential q p) (upper a b c) X) : Balance p q a b X := by
  have e := germ hp q hX
  exact balance hp hX (((localMax_iff hX).mp m).congr e).fderiv_eq_zero

/-- At nonzero vertical moment at most one section through X is stationary. -/
theorem unique (hX : X ∈ upper a b c) (hX' : X ∈ upper a' b' c')
    (v : vertical p q X ≠ 0) (h : Balance p q a b X) (h' : Balance p q a' b' X) :
    a = a' ∧ b = b' ∧ c = c' := by
  have ha : a = a' := by linarith [mul_right_cancel₀ v (h.1.symm.trans h'.1)]
  have hb := neg_inj.mp (mul_right_cancel₀ v (h.2.symm.trans h'.2))
  subst a' b'
  exact ⟨rfl, rfl, by linarith [hX.2, hX'.2]⟩

theorem recover (hy : 0 < x.2) (h : Balance p q (A x) (B x) X)
    (v : vertical p q X < 0) :
    total p q X < 0 ∧ centre p q X = x := by
  have ht : total p q X < 0 := by
    rw [h.1, A, Circle.oscA]
    exact mul_neg_of_pos_of_neg (by positivity) v
  refine ⟨ht, ?_⟩
  ext <;> simp only [centre, h.1, h.2, A, B, Circle.oscA, Circle.oscB] <;>
    field_simp [v.ne]

/-- The initial planar maximum is recovered from every spatial maximum on its
uninterrupted spherical family. The signed inverse-cube total is strictly
less than the planar Laplacian at the centre, hence negative. -/
theorem origin (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (hx : snap x ∉ range p) (hy : 0 < x.2)
    (mx : Local.NondegenerateLocalMax (Contact.physical p q) x)
    (hr : 0 < r) (run : Run p q x r)
    (m : Maximum (potential q p) (A x) (B x) (level x r) X) :
    total p q X < Contact.lap (Contact.physical p q) x ∧
      centre p q X = x ∧ dist X (snap x) = r := by
  have h := at_max hp m.1 m.2.1
  have g : vertical p q X < Contact.moment p q x := (growth hp hq hx hy mx hr run m).1
  have hm := moment hp hx hy mx
  have e := (recover hy h (g.trans hm.2)).2
  have he : X ∈ hemisphere x r := by rw [← sphere hy hr.le]; exact m.1
  refine ⟨?_, e, he.2⟩
  rw [hm.1] at g
  rw [h.1, A, Circle.oscA]
  field_simp
  linarith

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Centre
