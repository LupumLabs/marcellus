import Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Cell

/-! # Quantitative domination and the pair inequality

The correction at z is the actual continued value minus the physical potential at z.
It can have either sign. Adding it to the two kernel pairings gives a lower bound on
the original tangent gap. At two stationary points in mutual cells the sum of the two
corrected bounds cannot be positive.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Compare

open Chart Plane Contact Cell Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l : Fin n} {x z : Param}

/-- Physical potential expressed in the inverse distances. -/
def chartValue (p : Fin n → Space) (q : Fin n → ℝ) : Param → ℝ := physical p q ∘ point

/-- The two kernel pairings for the section osculating at x, evaluated from x to z. -/
def certificate (p : Fin n → Space) (q : Fin n → ℝ) (k l : Fin n) (x z : Param) : ℝ :=
  Gap.lower (Section.weight q k l) (Section.ca p (A x) (B x)) (Section.cb p (A x) (B x))
    (Section.cc p (A x) (C x)) (u x) (u z)

/-- The contact correction has its physical sign, with no positivity assumption. -/
def corrected (p : Fin n → Space) (q : Fin n → ℝ) (k l : Fin n) (x z : Param) : ℝ :=
  certificate p q k l x z + (osc p q x z - physical p q z)

/-- Height of the tangent plane above the paraboloid at the test point. -/
def offset (x z : Param) : ℝ := normSq (z - x) / (2 * x.2)

theorem offset_eq (hy : 0 < x.2) (hz : 0 < z.2) :
    offset x z = z.2 * (Circle.chd z.1 z.2 x.1 x.2 - 1) := by
  unfold offset normSq Circle.chd
  simp only [Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left]
  field_simp

theorem away (hy : 0 < x.2) (hz : z ∈ cell p x) : snap z ∉ Set.range p := by
  rintro ⟨i, e⟩
  have h := hz.2 i
  have eq : flat (snap z) = z := rfl
  have hs : (snap z) 1 = z.2 := rfl
  rw [Contact.change, e, eq, hs, Contact.rad, sub_self] at h
  have he : normSq 0 = 0 := by simp [normSq]
  rw [he, zero_sub] at h
  have hy' := hz.1
  exact (neg_nonpos.mpr (mul_nonneg (div_pos hy' hy).le
    (by unfold normSq; positivity))) |>.not_gt h

theorem chart_value (p : Fin n → Space) (q : Fin n → ℝ) (hy : 0 < x.2) :
    chartValue p q (u x) = physical p q x := by
  rw [chartValue, Function.comp_apply, point_u hy]

theorem chart_critical (hp : ∀ i, p i 2 = 0) (hx : snap x ∉ Set.range p) (hy : 0 < x.2)
    (crit : fderiv ℝ (physical p q) x = 0) : fderiv ℝ (chartValue p q) (u x) = 0 := by
  have h : DifferentiableAt ℝ (physical p q) (point (u x)) := by
    rw [point_u hy]
    exact (physical_smooth hp hx q).differentiableAt (by decide)
  rw [chartValue, fderiv_comp _ h ((smooth_point (u_mem hy)).differentiableAt (by decide)),
    point_u hy, crit]
  rfl

theorem surface_eq (hp : Section.Marks p k l) (q : Fin n → ℝ) (hy : 0 < x.2)
    (z : Param) : surface p q k l x (u z) = osc p q x z := by
  rw [osc_eq hp q hy]
  rfl

theorem surface_contact (hp : Section.Marks p k l) (q : Fin n → ℝ)
    (hx : snap x ∉ Set.range p) (hy : 0 < x.2) :
    surface p q k l x (u x) = chartValue p q (u x) ∧
      fderiv ℝ (surface p q k l x) (u x) = fderiv ℝ (chartValue p q) (u x) := by
  have c := contact hp.plane hx q (Contact.change p x)
  refine ⟨by rw [surface_eq hp q hy, chart_value p q hy]; exact c.1, ?_⟩
  have e : (osc p q x ∘ point) =ᶠ[𝓝 (u x)] surface p q k l x := by
    filter_upwards [region_open.mem_nhds (u_mem hy)] with w hw
    simp only [osc_eq hp q hy, Function.comp_apply, u_point hw]
  have dg : DifferentiableAt ℝ (osc p q x) (point (u x)) := by
    rw [point_u hy]
    exact (osc_smooth hp.plane hx q).differentiableAt (by decide)
  have df : DifferentiableAt ℝ (physical p q) (point (u x)) := by
    rw [point_u hy]
    exact (physical_smooth hp.plane hx q).differentiableAt (by decide)
  have dp := (smooth_point (u_mem hy)).differentiableAt (by decide)
  rw [← e.fderiv_eq, chartValue, fderiv_comp _ dg dp, fderiv_comp _ df dp, point_u hy,
    osc, c.2]

/-- C4, including the sign of the contact correction. -/
theorem one_way (hp : Section.Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (hx : snap x ∉ Set.range p) (hy : 0 < x.2) (hz : z ∈ cell p x) :
    corrected p q k l x z ≤ Gap.gap (chartValue p q) (u x) (u z) := by
  have h : certificate p q k l x z ≤ Gap.gap (surface p q k l x) (u x) (u z) :=
    Gap.quantitative (Section.weights_nonneg hp hq) (-q k) (-q l)
      (Cell.regular hy (self_mem hp.plane hx hy)) (Cell.regular hy hz)
  obtain ⟨a, b⟩ := surface_contact hp q hx hy
  rw [Gap.gap, a, b, surface_eq hp q hy] at h
  rw [corrected, Gap.gap, chart_value p q hz.1]
  linarith

theorem domination (hp : Section.Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (hx : snap x ∉ Set.range p) (hy : 0 < x.2) (hz : z ∈ cell p x)
    (crit : fderiv ℝ (physical p q) x = 0) :
    corrected p q k l x z ≤ physical p q x - physical p q z := by
  have h := one_way hp hq hx hy hz
  rwa [Gap.gap, chart_critical hp.plane hx hy crit, zero_apply, add_zero,
    chart_value p q hy, chart_value p q hz.1] at h

/-- C5 for arbitrary points in mutual cells, with both physical gradients in the chart. -/
theorem pair (hp : Section.Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (hz : z ∈ cell p x) (hx : x ∈ cell p z) :
    corrected p q k l x z + corrected p q k l z x ≤
      -(fderiv ℝ (chartValue p q) (u x) - fderiv ℝ (chartValue p q) (u z)) (u x - u z) := by
  have h := add_le_add (one_way hp hq (away hz.1 hx) hx.1 hz)
    (one_way hp hq (away hx.1 hz) hz.1 hx)
  unfold Gap.gap at h
  rw [← neg_sub (u x) (u z), map_neg] at h
  rw [sub_apply]
  linarith

/-- Two critical points in mutual cells force a nonpositive sum of corrected bounds. -/
theorem pair_critical (hp : Section.Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (hz : z ∈ cell p x) (hx : x ∈ cell p z)
    (cx : fderiv ℝ (physical p q) x = 0) (cz : fderiv ℝ (physical p q) z = 0) :
    corrected p q k l x z + corrected p q k l z x ≤ 0 := by
  have h := pair hp hq hz hx
  rwa [chart_critical hp.plane (away hz.1 hx) hx.1 cx,
    chart_critical hp.plane (away hx.1 hz) hz.1 cz, sub_self, zero_apply, neg_zero] at h

/-- A geometric lower bound for the contact correction, valid with signed marks. -/
theorem tangent (hp : Section.Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (hy : 0 < x.2) (hz : z ∈ cell p x) :
    moment p q z * offset x z ≤ osc p q x z - physical p q z := by
  rw [le_sub_iff_add_le, physical_eq hp.plane q z]
  simp only [moment, osc, model, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h₀ := regular_at hp.plane (away hy hz) 0 i
  rw [rad_base] at h₀
  have eq : Contact.rad (flat (p i)) x (Contact.change p x i) z =
      normSq (z - flat (p i)) - 2 * p i 1 * offset x z := by
    unfold Contact.rad Contact.change offset
    ring
  by_cases h : p i 1 = 0
  · simp [atom, Contact.rad, Contact.change, h]
  have pos := hq i (fun he => h (by rw [he, hp.left]; rfl))
    (fun he => h (by rw [he, hp.right]; rfl))
  have ht := hz.2 i
  rw [eq] at ht
  have cmp := mul_le_mul_of_nonneg_left (Circle.source_ge_tangent h₀ ht) pos
  rw [atom_base, invDist, atom, eq]
  exact le_of_eq_of_le (by ring) (le_of_le_of_eq cmp (by ring))

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Compare
