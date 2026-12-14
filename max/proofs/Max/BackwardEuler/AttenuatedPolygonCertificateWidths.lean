import Max.BackwardEuler.AttenuatedPolygonCertificate

/-! # Widths for the direct unreduced rational formulas

These formulas describe a possible integer arithmetic schedule for replay.
The executable checker uses Lean's normalized rationals. The lemmas here bound
the displayed products and sums independently of that evaluator's implementation.
-/

namespace Max.AttenuatedPolygonCertificate

set_option autoImplicit false

theorem Candidate.HasShape.coefficientBits_pos {c : Candidate} {budget : Budget} {b : ℕ}
    (h : c.HasShape budget b) : 0 < budget.coefficientBits := by
  have hv := (h.vertex_bounds _ (Array.getElem_mem h.nonempty)).1
  exact (Nat.size_pos.mpr hv.1).trans_le hv.2.2

namespace Width

/-- Work width for a direct sparse replay record. -/
def allowance (b bits : ℕ) : ℕ := 16 * (bits + b + 8)

def multiply (p q : EncodedRat) : EncodedRat :=
  ⟨p.numerator * q.numerator, p.denominator * q.denominator⟩

/-- Products used for comparison and for addition of unreduced fractions. -/
def cross (p q : EncodedRat) : ℤ × ℤ :=
  (p.numerator * q.denominator, q.numerator * p.denominator)

def add (p q : EncodedRat) : EncodedRat :=
  ⟨(cross p q).1 + (cross p q).2, p.denominator * q.denominator⟩

def crossFits (p q : EncodedRat) (bits : ℕ) : Prop :=
  (cross p q).1.natAbs.size ≤ bits ∧ (cross p q).2.natAbs.size ≤ bits

theorem multiply_value (p q : EncodedRat) :
    (multiply p q).value = p.value * q.value := by
  simp [multiply, EncodedRat.value, mul_div_mul_comm]

theorem add_value {p q : EncodedRat} (hp : 0 < p.denominator) (hq : 0 < q.denominator) :
    (add p q).value = p.value + q.value := by
  have hp' : (p.denominator : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq' : (q.denominator : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold add cross EncodedRat.value
  push_cast
  rw [div_add_div _ _ hp' hq']
  ring

private theorem fits_mono {r : EncodedRat} {u v : ℕ} (h : r.Fits u) (huv : u ≤ v) : r.Fits v :=
  ⟨h.1.trans huv, h.2.trans huv⟩

private theorem size_mul_le {x y m n : ℕ} (hx : x.size ≤ m) (hy : y.size ≤ n) :
    (x * y).size ≤ m + n := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp hx) (Nat.size_le.mp hy)

theorem multiply_fits {p q : EncodedRat} {m n : ℕ} (hp : p.Fits m) (hq : q.Fits n) :
    (multiply p q).Fits (m + n) := by
  refine ⟨?_, size_mul_le hp.2 hq.2⟩
  simp only [multiply, Int.natAbs_mul]
  exact size_mul_le hp.1 hq.1

theorem cross_fits {p q : EncodedRat} {m n : ℕ} (hp : p.Fits m) (hq : q.Fits n) :
    crossFits p q (m + n) := by
  unfold crossFits cross
  simp only [Int.natAbs_mul, Int.natAbs_natCast]
  exact ⟨size_mul_le hp.1 hq.2, Nat.add_comm n m ▸ size_mul_le hq.1 hp.2⟩

theorem add_fits {p q : EncodedRat} {m n : ℕ} (hp : p.Fits m) (hq : q.Fits n) :
    (add p q).Fits (m + n + 1) := by
  have hc := cross_fits hp hq
  refine ⟨?_, (size_mul_le hp.2 hq.2).trans (Nat.le_succ _)⟩
  change ((cross p q).1 + (cross p q).2).natAbs.size ≤ _
  rw [Nat.size_le, pow_succ, Nat.mul_two]
  exact (Int.natAbs_add_le _ _).trans_lt
    (Nat.add_lt_add (Nat.size_le.mp hc.1) (Nat.size_le.mp hc.2))

def sum : List EncodedRat → EncodedRat
  | [] => ⟨0, 1⟩
  | p :: ps => add p (sum ps)

/-- The same bound applies to every recursive subtotal because it uses a suffix. -/
theorem sum_fits (rs : List EncodedRat) (bits : ℕ) (h : ∀ r ∈ rs, r.Fits bits) :
    (sum rs).Fits (1 + rs.length * (bits + 1)) := by
  induction rs with
  | nil => simp [sum, EncodedRat.Fits]
  | cons r rs ih =>
    have hr := h r (by simp)
    have hrs := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    refine fits_mono (add_fits hr hrs) ?_
    simp [Nat.succ_mul]
    omega

def affine (terms : List (EncodedRat × EncodedRat)) : EncodedRat :=
  sum (terms.map fun p => multiply p.1 p.2)

theorem affine_fits {terms : List (EncodedRat × EncodedRat)} {bits : ℕ}
    (hcount : terms.length ≤ 3) (hterms : ∀ t ∈ terms, t.1.Fits bits ∧ t.2.Fits bits) :
    (affine terms).Fits (6 * bits + 4) := by
  unfold affine
  refine fits_mono (sum_fits _ (bits + bits) ?_) ?_
  · intro r hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact multiply_fits (hterms t ht).1 (hterms t ht).2
  · simp only [List.length_map]
    calc
      1 + terms.length * (bits + bits + 1) ≤ 1 + 3 * (bits + bits + 1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hcount) _
      _ = 6 * bits + 4 := by omega

def expandedDamping (b : ℕ) : EncodedRat :=
  ⟨((2 ^ b - 1 : ℕ) : ℤ), 2 ^ b⟩

theorem expandedDamping_value (b : ℕ) : (expandedDamping b).value = damping b := by
  have hb : 1 ≤ (2 : ℕ) ^ b := one_le_pow₀ (by decide)
  simp only [expandedDamping, EncodedRat.value, damping, Int.cast_natCast]
  rw [Nat.cast_sub hb]
  push_cast
  rw [sub_div, div_self (by positivity : (2 : ℚ) ^ b ≠ 0)]

theorem expandedDamping_fits (b : ℕ) : (expandedDamping b).Fits (b + 1) := by
  unfold EncodedRat.Fits expandedDamping
  simp only [Int.natAbs_natCast, Nat.size_le, pow_succ, Nat.mul_two]
  have hp : 0 < (2 : ℕ) ^ b := by positivity
  omega

/-- For one transformed coordinate, use coefficients (3, 4) or (-4, 3). -/
def transformed (b : ℕ) (p q : ℤ) (u v : EncodedRat) : EncodedRat :=
  multiply (multiply (expandedDamping b) (add (multiply ⟨p, 1⟩ u) (multiply ⟨q, 1⟩ v)))
    ⟨1, 5⟩

theorem transformed_fits {b bits : ℕ} {p q : ℤ} {u v : EncodedRat}
    (hp : p.natAbs.size ≤ 3) (hq : q.natAbs.size ≤ 3) (hu : u.Fits bits) (hv : v.Fits bits) :
    (transformed b p q u v).Fits (2 * bits + b + 11) := by
  have hp' : (⟨p, 1⟩ : EncodedRat).Fits 3 := ⟨hp, (show Nat.size 1 ≤ 3 by decide +kernel)⟩
  have hq' : (⟨q, 1⟩ : EncodedRat).Fits 3 := ⟨hq, (show Nat.size 1 ≤ 3 by decide +kernel)⟩
  have h5 : (⟨1, 5⟩ : EncodedRat).Fits 3 := by decide
  have hs := add_fits (multiply_fits hp' hu) (multiply_fits hq' hv)
  unfold transformed
  exact fits_mono (multiply_fits (multiply_fits (expandedDamping_fits b) hs) h5) (by omega)

/-- This allowance covers the unreduced cross-products in a sparse affine identity. -/
theorem affine_comparison_fits {b bits : ℕ} {p q : ℤ} {u v : EncodedRat}
    {terms : List (EncodedRat × EncodedRat)} (hp : p.natAbs.size ≤ 3) (hq : q.natAbs.size ≤ 3)
    (hu : u.Fits bits) (hv : v.Fits bits) (hcount : terms.length ≤ 3)
    (hterms : ∀ t ∈ terms, t.1.Fits bits ∧ t.2.Fits bits) :
    crossFits (affine terms) (transformed b p q u v) (allowance b bits) := by
  have h := cross_fits (affine_fits hcount hterms)
    (transformed_fits (b := b) hp hq hu hv)
  have hbound : 6 * bits + 4 + (2 * bits + b + 11) ≤ allowance b bits := by
    unfold allowance
    omega
  exact ⟨h.1.trans hbound, h.2.trans hbound⟩

theorem simplex_comparison_fits {b bits : ℕ} {weights : List EncodedRat}
    (hcount : weights.length ≤ 3) (hweights : ∀ w ∈ weights, w.Fits bits) :
    crossFits (sum weights) ⟨1, 1⟩ (allowance b bits) := by
  have h := cross_fits (sum_fits weights bits hweights)
    (show (⟨1, 1⟩ : EncodedRat).Fits 1 by decide)
  have hbound : 1 + weights.length * (bits + 1) + 1 ≤ allowance b bits := by
    have hl := Nat.mul_le_mul_right (bits + 1) hcount
    unfold allowance
    omega
  exact ⟨h.1.trans hbound, h.2.trans hbound⟩

theorem disk_comparison_fits {b bits : ℕ} {u v : EncodedRat} (hu : u.Fits bits)
    (hv : v.Fits bits) :
    crossFits (add (multiply u u) (multiply v v)) ⟨1, 16⟩ (allowance b bits) := by
  have h := cross_fits (add_fits (multiply_fits hu hu) (multiply_fits hv hv))
    (show (⟨1, 16⟩ : EncodedRat).Fits 5 by decide)
  have hbound : bits + bits + (bits + bits) + 1 + 5 ≤ allowance b bits := by
    unfold allowance
    omega
  exact ⟨h.1.trans hbound, h.2.trans hbound⟩

theorem anchor_comparison_fits {b bits : ℕ} {u v : EncodedRat} (hu : u.Fits bits)
    (hv : v.Fits bits) :
    crossFits u ⟨1, 4⟩ (allowance b bits) ∧ crossFits v ⟨0, 1⟩ (allowance b bits) := by
  have hx := cross_fits hu (show (⟨1, 4⟩ : EncodedRat).Fits 3 by decide)
  have hy := cross_fits hv (show (⟨0, 1⟩ : EncodedRat).Fits 1 by decide)
  have hbound : bits + 3 ≤ allowance b bits := by unfold allowance; omega
  have hbound' : bits + 1 ≤ allowance b bits := by unfold allowance; omega
  exact ⟨⟨hx.1.trans hbound, hx.2.trans hbound⟩, ⟨hy.1.trans hbound', hy.2.trans hbound'⟩⟩

/-- Integer inputs to the two affine sums in one candidate record. -/
def rowInputs (c : Candidate) (r : Array Entry) : List (EncodedRat × EncodedVertex) :=
  r.toList.map fun e => (e.weight, c.vertices[e.index]?.getD (⟨0, 1⟩, ⟨0, 1⟩))

theorem rowInputs_fits {c : Candidate} {budget : Budget} {b : ℕ}
    (h : c.HasShape budget b) {r : Array Entry} (hr : r ∈ c.rotation)
    {input : EncodedRat × EncodedVertex} (hi : input ∈ rowInputs c r) :
    input.1.Fits budget.coefficientBits ∧ input.2.1.Fits budget.coefficientBits ∧
      input.2.2.Fits budget.coefficientBits := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hi
  have hb := (h.row_bounds r hr).2 e (by simpa using he)
  rw [Array.getD_getElem?, dif_pos hb.1]
  have hv := h.vertex_bounds _ (Array.getElem_mem hb.1)
  exact ⟨hb.2.2, hv.1.2, hv.2.2⟩

/-- These are the simplex and affine comparison widths for any checked record. -/
theorem rotation_row_fits {c : Candidate} {budget : Budget} {b : ℕ}
    (h : c.HasShape budget b) {r : Array Entry} (hr : r ∈ c.rotation)
    {v : EncodedVertex} (hv : v ∈ c.vertices) :
    let inputs := rowInputs c r
    let work := allowance b budget.coefficientBits
    crossFits (sum (inputs.map Prod.fst)) ⟨1, 1⟩ work ∧
      crossFits (affine (inputs.map fun e => (e.1, e.2.1))) (transformed b 3 4 v.1 v.2) work ∧
      crossFits (affine (inputs.map fun e => (e.1, e.2.2))) (transformed b (-4) 3 v.1 v.2) work := by
  have hc := (h.row_bounds r hr).1.2
  have hv := h.vertex_bounds v hv
  dsimp
  refine ⟨simplex_comparison_fits (by simpa [rowInputs] using hc) ?_,
    affine_comparison_fits (by decide +kernel) (by decide +kernel) hv.1.2 hv.2.2
      (by simpa [rowInputs] using hc) ?_,
    affine_comparison_fits (by decide +kernel) (by decide +kernel) hv.1.2 hv.2.2
      (by simpa [rowInputs] using hc) ?_⟩
  · intro w hw
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
    exact (rowInputs_fits h hr he).1
  · intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    have he := rowInputs_fits h hr he
    exact ⟨he.1, he.2.1⟩
  · intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    have he := rowInputs_fits h hr he
    exact ⟨he.1, he.2.2⟩

end Width

end Max.AttenuatedPolygonCertificate
