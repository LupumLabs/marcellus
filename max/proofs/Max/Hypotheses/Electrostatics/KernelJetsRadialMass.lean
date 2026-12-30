import Max.Hypotheses.Electrostatics.KernelJetsRadialRank

/-! # Five contacts force an active site at the strip edge -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.OcticProfile

open JetControl Cubic Finset
set_option autoImplicit false
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {X : κ → UnitNode Ambient} {Y : ι → UnitNode Ambient}
  {w : κ → ℝ} {z : ι → ℝ} {r s t x y u v : ℝ} {D : ℕ} {c : OcticProfile}

private theorem shell_zero {f : Ambient → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, 0 < w i → 0 ≤ f (X i).val) :
    0 ≤ evaluate X w f ∧ (evaluate X w f = 0 → ∀ i, 0 < w i → f (X i).val = 0) := by
  have sign (i : κ) (_ : i ∈ univ) : 0 ≤ w i * f (X i).val := by
    rcases (hw i).eq_or_lt with h | h
    · simp [← h]
    exact mul_nonneg h.le (hf i h)
  exact ⟨sum_nonneg sign, fun h i hi =>
    (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg sign).mp h i (mem_univ _))).resolve_left hi.ne'⟩

/-- Sum over the contact classes. The first matching meridian takes precedence.
The edge mass counts only inner sites off the pole. -/
def collect (X : κ → UnitNode Ambient) (Y : ι → UnitNode Ambient)
    (w : κ → ℝ) (z : ι → ℝ) (x y : ℝ) : ContactMasses := by
  classical
  let mer (a : ℝ) (i : κ) := (X i).val 2 ^ 2 = a ∧ R (X i).val = (1-a)^2
  exact ⟨∑ i, if mer x i then w i else 0,
    ∑ i, if ¬ mer x i ∧ mer y i then w i else 0,
    ∑ i, if ¬ mer x i ∧ ¬ mer y i then w i else 0,
    ∑ i, if (Y i).val 2 ^ 2 = 1 then 0 else z i,
    ∑ i, if (Y i).val 2 ^ 2 = 1 then z i else 0⟩

/-- The profile is nonnegative on each shell. Balance therefore localizes
every positive weight, even if an entire shell is absent. -/
theorem Contacts.masses (contacts : c.Contacts (r^2) s x y u v)
    (mom : TwoRadius X Y w z r D) (budget : 8 ≤ D)
    (outer : ∀ i, 0 < w i → xy (X i).val = 0 ∨ (X i).val 2 ^ 2 ≤ s)
    (inner : ∀ i, 0 < z i → (Y i).val 2 ^ 2 = 1 ∨ (Y i).val 2 ^ 2 ≤ s) :
    let m := collect X Y w z x y
    m.total = 1 ∧ m.Balanced (r^2) s x y u v ∧
      (m.edge ≠ 0 → ∃ i, 0 < z i ∧ (Y i).val 2 ^ 2 ≠ 1 ∧
        (Y i).val 2 ^ 2 = s ∧ R (Y i).val = v) := by
  classical
  intro m
  have signs (p : UnitNode Ambient) :=
    contacts (sq_nonneg (p.val 2))
      (by linarith [sphere_eq p, sq_nonneg (p.val 0), sq_nonneg (p.val 1)])
      (horizontal_bounds p).1 (horizontal_bounds p).2
  have out (i : κ) (hi : 0 < w i) := (signs (X i)).1
    ((outer i hi).imp_left fun h => by
      change (X i).val 0 * (X i).val 1 = 0 at h
      rcases mul_eq_zero.mp h with h | h <;> simp [R, h])
  have inn (i : ι) (hi : 0 < z i) := (signs (Y i)).2 (inner i hi)
  obtain ⟨ho, zo⟩ := shell_zero (X := X) (f := c.test 1) mom.outer fun i h => (out i h).1
  obtain ⟨hi, zi⟩ := shell_zero (X := Y) (f := c.test (r^2)) mom.inner fun i h => (inn i h).1
  obtain ⟨a, b⟩ := (add_eq_zero_iff_of_nonneg ho hi).mp (c.balance mom budget)
  have A (f : ℝ → ℝ → ℝ) :
      (∑ i, w i * f ((X i).val 2 ^ 2) (R (X i).val)) =
        m.first * f x ((1-x)^2) + m.second * f y ((1-y)^2) + m.equator * f 0 u := by
    simp only [m, collect, sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases (mom.outer i).eq_or_lt with h | h
    · simp [← h]
    by_cases hx : (X i).val 2 ^ 2 = x ∧ R (X i).val = (1-x)^2
    · simp [hx.1, hx.2]
    by_cases hy : (X i).val 2 ^ 2 = y ∧ R (X i).val = (1-y)^2
    · have ne : y ≠ x := fun e => hx ⟨hy.1.trans e, by rw [hy.2, e]⟩
      simp [hy.1, hy.2, ne]
    simp [hx, hy]
    rcases (out i h).2 (zo a i h) with ⟨hx' | hy', e⟩ | ⟨p, q⟩
    · exact (hx ⟨hx', by rw [e, hx']⟩).elim
    · exact (hy ⟨hy', by rw [e, hy']⟩).elim
    · simp [p, q]
  have edge (i : ι) (h : 0 < z i) (ne : (Y i).val 2 ^ 2 ≠ 1) :=
    ((inn i h).2 (zi b i h)).resolve_left fun hp => ne hp.1
  have B (f : ℝ → ℝ → ℝ) :
      (∑ i, z i * f ((Y i).val 2 ^ 2) (R (Y i).val)) =
        m.edge * f s v + m.pole * f 1 0 := by
    simp only [m, collect, sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases (mom.inner i).eq_or_lt with h | h
    · simp [← h]
    by_cases p : (Y i).val 2 ^ 2 = 1
    · obtain ⟨lo, up⟩ := horizontal_bounds (Y i)
      rw [p] at lo up
      simp [p, show R (Y i).val = 0 by linarith]
    simp [p]
    simp [(edge i h p).1, (edge i h p).2]
  refine ⟨?_, fun d => ?_, fun nz => ?_⟩
  · have mass := mom.mass
    have ha := A (fun _ _ => 1)
    have hb := B (fun _ _ => 1)
    simp only [mul_one] at ha hb
    rw [ha, hb] at mass
    exact mass
  · rw [← A (d.value 1), ← B (d.value (r^2))]
    exact d.balance mom budget
  · by_contra h
    apply nz
    apply sum_eq_zero
    intro i _
    rcases (mom.inner i).eq_or_lt with hz | hz
    · simp [← hz]
    by_cases p : (Y i).val 2 ^ 2 = 1
    · simp [p]
    exact (h ⟨i, hz, p, edge i hz p⟩).elim

variable {m : ContactMasses}

/-- A nonzero reference edge forces an active off-pole inner contact. -/
theorem Contacts.edge (contacts : c.Contacts (r^2) s x y u v)
    (rank : (contactMatrix (r^2) s x y u v).det ≠ 0)
    (ref : m.Balanced (r^2) s x y u v) (positive : 0 < m.edge)
    (mom : TwoRadius X Y w z r D) (budget : 8 ≤ D)
    (outer : ∀ i, 0 < w i → xy (X i).val = 0 ∨ (X i).val 2 ^ 2 ≤ s)
    (inner : ∀ i, 0 < z i → (Y i).val 2 ^ 2 = 1 ∨ (Y i).val 2 ^ 2 ≤ s) :
    ∃ i, 0 < z i ∧ (Y i).val 2 ^ 2 ≠ 1 ∧ (Y i).val 2 ^ 2 = s ∧ R (Y i).val = v := by
  obtain ⟨mass, bal, active⟩ := contacts.masses mom budget outer inner
  have unique := bal.unique ref (pow_pos mom.radius.1 _) rank
    (fun h => positive.ne' (congrArg ContactMasses.edge h))
  apply active
  intro h
  rw [unique] at h mass
  have zero := (mul_eq_zero.mp h).resolve_right positive.ne'
  rw [zero] at mass
  simp [ContactMasses.total, ContactMasses.inner, ContactMasses.scale] at mass

/-- No rule can avoid the edge by shrinking the strip. -/
theorem Contacts.exclude (contacts : c.Contacts (r^2) s x y u v)
    (rank : (contactMatrix (r^2) s x y u v).det ≠ 0)
    (ref : m.Balanced (r^2) s x y u v) (edge : 0 < m.edge) (below : t < s) :
    ¬ SupportedRule r t := by
  rintro ⟨_, _, X, Y, w, z, mom, outer, inner⟩
  obtain ⟨i, hi, off, height, _⟩ := contacts.edge rank ref edge mom le_rfl
    (fun i h => (outer i h).imp_right fun ht => ht.trans below.le)
    (fun i h => (inner i h).imp_right fun ht => ht.trans below.le)
  exact below.not_ge (height ▸ (inner i hi).resolve_left off)

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.OcticProfile
