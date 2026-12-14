import Max.Arithmetic.FourLogSaturation
import Max.Arithmetic.FourLogNonaxial

/-! Start a bounded two-log search from a primitive relation and a raw plane. -/

namespace Max.Arithmetic.FourLogSeed

open FourLogProjection FourLogDescent FourLogMinors FourLogProducer FourLogSaturation
open FourLogNonaxial

set_option autoImplicit false

/-- Holding the relation as the first column simplifies every later
change of basis. Its coordinates are (1,0), including before reduction. -/
structure Seed (p q c : Vector4) where
  mate : Vector4
  rank : Independent p q
  basis : content c mate = 1
  span : Spans p q c mate

inductive InputError
  | dependent
  | outsidePlane
  | imprimitive
  deriving DecidableEq, Repr

variable {p q c : Vector4}

private def anchor (s : Basis p q) (ind : Independent p q) (x y : ℤ)
    (eq : c = combine s.u s.v x y) (hg : Int.gcd x y = 1) : Seed p q c :=
  let m := combine s.u s.v (-Int.gcdB x y) (Int.gcdA x y)
  let mate := packed (m 0) (m 1) (m 2) (m 3)
  have det : x * Int.gcdA x y - y * -Int.gcdB x y = 1 := by
    rw [mul_neg, sub_neg_eq_add, ← Int.gcd_eq_gcd_ab, hg, Nat.cast_one]
  have basis : content c mate = 1 := by
    rw [show mate = m from packed_eq m]
    unfold m
    rw [eq, content_combine, s.primitive, det]
    rfl
  have member : InPlane p q mate := by
    rw [show mate = m from packed_eq m]
    exact s.contains _ _
  ⟨mate, ind, basis, spans_of_content ind (s.span_iff.mpr ⟨_, _, eq⟩) member basis⟩

/-- Saturate before testing membership. A relation need not lie in the
integral span of the two original generators. -/
def prepare (p q c : Vector4) : Except InputError (Seed p q c) :=
  if ind : Independent p q then
    let s := saturate p q ind
    let x := dot s.a c
    let y := dot s.b c
    if eq : c = combine s.u s.v x y then
      if hg : Int.gcd x y = 1 then .ok (anchor s ind x y eq hg)
      else .error .imprimitive
    else .error .outsidePlane
  else .error .dependent

private theorem gcd_one {u v : Vector4} {x y : ℤ} (h : Primitive (combine u v x y)) :
    Int.gcd x y = 1 :=
  h _ fun _ => dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left x y) _)
    (dvd_mul_of_dvd_left (Int.gcd_dvd_right x y) _)

theorem prepare_spec (p q c : Vector4) :
    match prepare p q c with
    | .error .dependent => ¬ Independent p q
    | .error .outsidePlane => Independent p q ∧ ¬ InPlane p q c
    | .error .imprimitive => Independent p q ∧ InPlane p q c ∧ ¬ Primitive c
    | .ok _ => Independent p q ∧ InPlane p q c ∧ Primitive c := by
  unfold prepare
  by_cases ind : Independent p q
  case neg => rw [dif_neg ind]; exact ind
  rw [dif_pos ind]
  dsimp only
  let s := saturate p q ind
  by_cases eq : c = combine s.u s.v (dot s.a c) (dot s.b c)
  case neg =>
    rw [dif_neg eq]
    exact ⟨ind, fun hc => eq (s.coordinates hc)⟩
  have hc := s.span_iff.mpr ⟨_, _, eq⟩
  by_cases hg : Int.gcd (dot s.a c) (dot s.b c) = 1
  · rw [dif_pos eq, dif_pos hg]
    refine ⟨ind, hc, ?_⟩
    rw [eq]
    exact fun _ hd => s.inverse.primitive (Nat.coprime_iff_gcd_eq_one.mpr hg) hd
  · rw [dif_pos eq, dif_neg hg]
    exact ⟨ind, hc, fun h => hg (gcd_one (eq ▸ h))⟩

theorem prepare_iff :
    (∃ s, prepare p q c = .ok s) ↔ Independent p q ∧ InPlane p q c ∧ Primitive c := by
  have h := prepare_spec p q c
  cases he : prepare p q c with
  | ok s => rw [he] at h; exact iff_of_true ⟨s, rfl⟩ h
  | error err =>
    rw [he] at h
    cases err <;> simp only at h <;> simp [h]

def Seed.terms (s : Seed p q c) : Terms := ⟨c, s.mate, 1, 0⟩

theorem Seed.relation (s : Seed p q c) : s.terms.relation = c := by
  funext i
  simp [terms, Terms.relation, combine]

/-- An ordered pair with two nonzero coefficients in the intended plane. -/
structure Candidate (p q c : Vector4) (t : Terms) : Prop where
  span : Spans p q t.u t.v
  saturated : content t.u t.v = 1
  relation : t.relation = c
  first : t.x ≠ 0
  second : t.y ≠ 0
  coprime : Int.gcd t.x t.y = 1

variable (s : Seed p q c) {t : Terms}

/-- A unimodular change with the right coordinates suffices for all the
geometric invariants. Word sizes and budgets remain separate checks. -/
theorem Seed.candidate {a b d e : ℤ}
    (hu : t.u = combine c s.mate a b) (hv : t.v = combine c s.mate d e)
    (det : (a * e - b * d).natAbs = 1) (hx : t.x ≠ 0) (hy : t.y ≠ 0)
    (ex : t.x * a + t.y * d = 1) (ey : t.x * b + t.y * e = 0) :
    Candidate p q c t := by
  have hc : content t.u t.v = 1 := by rw [hu, hv, content_combine, s.basis, det, mul_one]
  have hr : t.relation = c := by
    funext i
    unfold Terms.relation
    rw [hu, hv]
    calc
      _ = (t.x * a + t.y * d) * c i + (t.x * b + t.y * e) * s.mate i := by
        simp only [combine]
        ring
      _ = _ := by rw [ex, ey, one_mul, zero_mul, add_zero]
  have hg : Int.gcd t.x t.y = 1 := by
    have hd := dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left t.x t.y) a)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_right t.x t.y) d)
    rw [ex] at hd
    exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hd)
  exact ⟨spans_of_content s.rank ((s.span _).mpr ⟨_, _, hu⟩)
    ((s.span _).mpr ⟨_, _, hv⟩) hc, hc, hr, hx, hy, hg⟩

/-- Conversely, every saturated competitor comes from such a change.
The coordinate equations follow from the left inverse on the seed. -/
theorem Seed.parameters (ht : Candidate p q c t) :
    ∃ a b d e : ℤ, t.u = combine c s.mate a b ∧ t.v = combine c s.mate d e ∧
      (a * e - b * d).natAbs = 1 ∧ t.x * a + t.y * d = 1 ∧ t.x * b + t.y * e = 0 := by
  have hu : InPlane p q t.u := (ht.span _).mpr ⟨1, 0, by funext i; simp [combine]⟩
  have hv : InPlane p q t.v := (ht.span _).mpr ⟨0, 1, by funext i; simp [combine]⟩
  obtain ⟨a, b, ha⟩ := (s.span _).mp hu
  obtain ⟨d, e, hd⟩ := (s.span _).mp hv
  have hdet := ht.saturated
  rw [ha, hd, content_combine, s.basis, mul_one] at hdet
  refine ⟨a, b, d, e, ha, hd, hdet, ?_⟩
  have he : combine c s.mate (t.x * a + t.y * d) (t.x * b + t.y * e) = c := by
    refine Eq.trans ?_ ht.relation
    funext i
    rw [Terms.relation, ha, hd]
    simp only [combine]
    ring
  obtain ⟨_, _, h⟩ := content_eq_one_iff.mp s.basis
  have hxy := h.coordinates (t.x * a + t.y * d) (t.x * b + t.y * e)
  rw [he, h.au, h.bu] at hxy
  exact ⟨hxy.1.symm, hxy.2.symm⟩

/-- The unrestricted two-exponent minimum, before machine-width checks. -/
def Seed.minimum (h : Fin 4 → ℕ) : Terms :=
  repair h (reduce h s.terms).terms

theorem Seed.minimum_spec (h : Fin 4 → ℕ) :
    Candidate p q c (s.minimum h) ∧
    (∀ t, Candidate p q c t → (s.minimum h).product h ≤ t.product h) := by
  obtain ⟨r, red⟩ := reduce_spec h s.terms
  obtain ⟨hr, hx, hy⟩ := repair_spec (h := h) (r.gcd.trans (by simp [terms] : Int.gcd s.terms.x s.terms.y = 1))
  obtain ⟨a, b, d, e, det, hu, hv, ex, ey⟩ := change_of_basis (chain r hr)
  refine ⟨s.candidate hu hv det hx hy ex ey, ?_⟩
  intro t ht
  obtain ⟨a, b, d, e, hu, hv, hd, ex, ey⟩ := s.parameters ht
  unfold Terms.product
  rw [hu, hv]
  exact rebased_minimum r red a b d e t.x t.y (by intro he; simp [he] at hd)
    ht.first ht.second ex ey

theorem Seed.exponent_bound (h : Fin 4 → ℕ) (hh : ∀ i, 0 < h i) :
    max (s.minimum h).x.natAbs (s.minimum h).y.natAbs ≤ FourLogReduction.supNorm c := by
  obtain ⟨_, _, _, hcap⟩ := reduce_saturated h s.terms s.basis hh
  rw [s.relation] at hcap
  rw [Seed.minimum, repair_max]
  exact hcap

-- Distinguish rank loss, a different plane, and failure of primitivity.
#guard
  let p : Vector4 := ![4, 6, 0, 0]
  let q : Vector4 := ![2, 3, 6, 9]
  let failure (v z : Vector4) := match prepare p v z with
    | .error e => some e
    | .ok _ => none
  (failure q ![-4, -6, 6, 9]).isNone && failure p q == some .dependent &&
    failure q ![1, 0, 0, 0] == some .outsidePlane &&
    failure q 0 == some .imprimitive && failure q p == some .imprimitive

end Max.Arithmetic.FourLogSeed
