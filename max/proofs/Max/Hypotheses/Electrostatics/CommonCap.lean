import Std

/-! # A sharp two-row obstruction for a common missing cap

The dual bound works for every physical radius between the two shells.
The matching rule uses only the endpoints of that radial interval.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.CommonCap

open Lean.Grind Std
open Lean.Grind.OrderedRing

set_option autoImplicit false

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
  {r b s x : R}

/-- The sign of the gap decides exclusion. -/
def gap (r b : R) := r - 2*b - 3*r*b^2

/-- A dual test with no constant harmonic. The scale clears the denominator
of the slope equating the two endpoint values. -/
def test (r b s x : R) :=
  (1+r*b) * (s^2 * (1-3*x^2)) - (2*(1+r*b) + r*gap r b) * (s*x)

private theorem south (hr : 0 < r) (hb : 0 ≤ b) (hs : r ≤ s) (hu : s ≤ 1)
    (hx : -1 ≤ x) (hn : x ≤ 0) : r * gap r b ≤ test r b s x := by
  have rs : 0 ≤ r := by grind
  have sp : 0 ≤ s := by grind
  have rb := mul_nonneg rs hb
  have base : 0 ≤ (1+r*b)*s^2 - r*gap r b := by
    have := mul_nonneg (show 0 ≤ s-r by grind) (show 0 ≤ s+r by grind)
    have := mul_nonneg rb (sq_nonneg (a := s))
    have := mul_nonneg rs (mul_nonneg rs (sq_nonneg (a := b)))
    unfold gap
    grind
  have edge : 0 ≤ 2*s*(1+r*b) - r*gap r b := by
    have := mul_nonneg (show 0 ≤ 1+r*b by grind)
      (mul_nonneg sp (show 0 ≤ 2-s by grind))
    grind
  have := mul_nonneg (show 0 ≤ 1+x by grind) base
  have := mul_nonneg (show 0 ≤ -x by grind) (mul_nonneg (show 0 ≤ 1-s by grind) edge)
  have := mul_nonneg (mul_nonneg (show 0 ≤ 1+r*b by grind) (sq_nonneg (a := s)))
    (mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ 1+x by grind))
  unfold test
  grind

private theorem north (hr : 0 < r) (hg : 0 ≤ gap r b) (hs : r ≤ s)
    (hx : 0 ≤ x) (hi : x ≤ b) : r * gap r b ≤ test r b s x := by
  have rs : 0 ≤ r := by grind
  have sp : 0 ≤ s := by grind
  have rb := mul_nonneg rs (show 0 ≤ b by grind)
  have a : 0 < 1+r*b := by grind
  have t := mul_nonneg rs hg
  have c : 0 ≤ 1-3*b^2 := by
    unfold gap at hg
    apply Classical.byContradiction
    intro h
    have := mul_pos hr (show 0 < 3*b^2-1 by grind)
    grind
  have endpt : (1+r*b)*r*(1-3*b^2) - (2*(1+r*b) + r*gap r b)*b = gap r b := by
    unfold gap
    grind
  have := mul_nonneg (show 0 ≤ s-r by grind) hg
  have := mul_nonneg (mul_nonneg (show 0 ≤ 1+r*b by grind) sp)
    (mul_nonneg (show 0 ≤ s-r by grind) c)
  have := mul_nonneg (mul_nonneg sp (show 0 ≤ b-x by grind))
    (show 0 ≤ 2*(1+r*b) + r*gap r b by grind)
  have := mul_nonneg (mul_nonneg (show 0 ≤ 1+r*b by grind) (sq_nonneg (a := s)))
    (mul_nonneg (show 0 ≤ b-x by grind) (show 0 ≤ b+x by grind))
  have := congrArg (s * ·) endpt
  unfold test
  grind

/-- A uniform margin on the entire annulus, including both closed edges. -/
theorem margin (hr : 0 < r) (hb : 0 ≤ b) (hg : 0 ≤ gap r b)
    (hs : r ≤ s) (hu : s ≤ 1) (lo : -1 ≤ x) (hi : x ≤ b) :
    r * gap r b ≤ test r b s x := by
  by_cases h : x ≤ 0
  · exact south hr hb hs hu lo h
  · exact north hr hg hs (by grind) hi

/-- Sharp among tests with this quadratic coefficient. Average the two
endpoint values with weights rb and 1 to cancel any linear term. -/
theorem optimal (hr : 0 < r) (hb : 0 ≤ b) {k t : R}
    (outer : t ≤ (1+r*b)*(-2) + k)
    (inner : t ≤ (1+r*b)*(r^2*(1-3*b^2)) - k*(r*b)) :
    t ≤ r * gap r b := by
  have rb := mul_nonneg (show 0 ≤ r by grind) hb
  have := mul_le_mul_of_nonneg_left outer rb
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (show 0 < 1+r*b by grind)).mp
  unfold gap
  grind

structure Atom (R : Type) where
  weight : R
  radius : R
  height : R

/-- Integrate a zonal test in physical units. -/
def moment (f : R → R → R) : List (Atom R) → R
  | [] => 0
  | a :: l => a.weight * f a.radius a.height + moment f l

def first (s x : R) := s*x
def second (s x : R) := s^2*(3*x^2-1)
def third (s x : R) := s^3*(5*x^3-3*x)

/-- Zero-weight sites impose no geometric constraints. -/
structure Supported (r b : R) (l : List (Atom R)) : Prop where
  weights : ∀ a ∈ l, 0 ≤ a.weight
  support : ∀ a ∈ l, 0 < a.weight →
    (a.radius = 1 ∨ a.radius = r) ∧ -1 ≤ a.height ∧ a.height ≤ b
  mass : moment (fun _ _ => 1) l = 1

/-- Projected harmonic balance through degree two. -/
structure Rule (r b : R) (l : List (Atom R)) : Prop extends Supported r b l where
  linear : moment first l = 0
  quadratic : moment second l = 0

variable {l : List (Atom R)}

theorem moment_nonneg {f : R → R → R} (weights : ∀ a ∈ l, 0 ≤ a.weight)
    (hf : ∀ a ∈ l, 0 < a.weight → 0 ≤ f a.radius a.height) :
    0 ≤ moment f l ∧ (moment f l = 0 → ∀ a ∈ l, 0 < a.weight → f a.radius a.height = 0) := by
  induction l with
  | nil => simp [moment]
  | cons a l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at weights hf ⊢
    obtain ⟨tail, zero⟩ := ih weights.2 hf.2
    rw [moment]
    by_cases h : 0 < a.weight
    · have := mul_nonneg weights.1 (hf.1 h)
      have hzero (e : a.weight * f a.radius a.height = 0) : f a.radius a.height = 0 := by
        by_cases hp : 0 < f a.radius a.height
        · have := mul_pos h hp
          grind
        · have := hf.1 h
          grind
      grind
    · grind

private theorem slack_eq (r b : R) (l : List (Atom R)) :
    moment (fun s x => test r b s x - r*gap r b) l =
    -(1+r*b)*moment second l - (2*(1+r*b)+r*gap r b)*moment first l -
    r*gap r b * moment (fun _ _ => 1) l := by
  induction l with
  | nil => simp only [moment]; grind
  | cons a l ih =>
    simp only [moment, test, first, second] at *
    grind

/-- A sharp error budget for the two measured rows, before cancellation. -/
theorem residual_bound (hr : 0 < r) (hb : 0 ≤ b) (hg : 0 ≤ gap r b)
    (weights : ∀ a ∈ l, 0 ≤ a.weight)
    (support : ∀ a ∈ l, 0 < a.weight →
      r ≤ a.radius ∧ a.radius ≤ 1 ∧ -1 ≤ a.height ∧ a.height ≤ b) :
    r*gap r b * moment (fun _ _ => 1) l ≤
      -(1+r*b)*moment second l - (2*(1+r*b)+r*gap r b)*moment first l := by
  have h := moment_nonneg (f := fun s x => test r b s x - r*gap r b) weights
    (fun a ha hw => by
      obtain ⟨hs, hs', lo, hi⟩ := support a ha hw
      have := margin hr hb hg hs hs' lo hi
      grind)
  rw [slack_eq] at h
  grind

theorem Rule.bound (rule : Rule r b l) (hr : 0 < r) (hu : r ≤ 1) (hb : 0 ≤ b) :
    gap r b ≤ 0 := by
  by_cases hg : 0 < gap r b
  · have h := residual_bound hr hb (show 0 ≤ gap r b by grind) rule.weights
      (fun a ha hw => by
        obtain ⟨hs, lo, hi⟩ := rule.support a ha hw
        exact ⟨by grind, by grind, lo, hi⟩)
    rw [rule.mass, rule.linear, rule.quadratic] at h
    have := mul_pos hr hg
    grind
  · grind

/-- On the feasible side an equatorial atom absorbs exactly the surplus.
At contact it disappears. No root isolation or division by a shell mass. -/
theorem exists_rule (hr : 0 < r) (hb : 0 ≤ b) (hg : gap r b ≤ 0) :
    ∃ l : List (Atom R), Rule r b l ∧ l.length ≤ 3 := by
  let q := -(r*gap r b)
  let z := 1+r*b+q
  have rb := mul_nonneg (show 0 ≤ r by grind) hb
  have hq : 0 ≤ q := by
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ r by grind) hg
    unfold q
    grind
  have hz : 0 < z := by unfold z; grind
  have inv := Field.IsOrdered.inv_pos_iff.mpr hz
  have norm := Field.mul_inv_cancel (show z ≠ 0 by grind)
  refine ⟨[⟨r*b*z⁻¹, 1, -1⟩, ⟨q*z⁻¹, 1, 0⟩, ⟨z⁻¹, r, b⟩], ?_, by simp⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · have := mul_nonneg rb (show 0 ≤ z⁻¹ by grind)
    have := mul_nonneg hq (show 0 ≤ z⁻¹ by grind)
    simp only [List.mem_cons, List.not_mem_nil]
    grind
  · simp only [List.mem_cons, List.not_mem_nil]
    grind
  · simp only [moment]
    change (1+r*b+q)*z⁻¹ = 1 at norm
    grind
  · simp only [moment, first]
    grind
  · simp only [moment, second]
    dsimp only [q, gap]
    grind

theorem feasible_iff (hr : 0 < r) (hu : r ≤ 1) (hb : 0 ≤ b) :
    (∃ l, Rule r b l) ↔ r ≤ 2*b + 3*r*b^2 := by
  constructor
  · rintro ⟨l, rule⟩
    have h := rule.bound hr hu hb
    unfold gap at h
    grind
  · intro h
    obtain ⟨l, rule, _⟩ := exists_rule hr hb (by unfold gap; grind)
    exact ⟨l, rule⟩

private theorem edge_pos (hr : 0 < r) (hb : 0 ≤ b) (hg : gap r b = 0) :
    0 < b ∧ 0 < 1-3*b^2 := by
  unfold gap at hg
  have hp : 0 < b := by
    by_cases h : b = 0
    · rw [h] at hg
      grind
    · grind
  have := (Field.IsOrdered.mul_lt_mul_iff_of_pos_left (a := 0) (b := 1-3*b^2) hr).mp
  exact ⟨hp, this (by grind)⟩

/-- At the transition there are just two possible (radius, height) pairs,
even if intermediate radii were allowed. -/
theorem contact (hr : 0 < r) (hb : 0 ≤ b) (hg : gap r b = 0)
    (hs : r ≤ s) (hu : s ≤ 1) (lo : -1 ≤ x) (hi : x ≤ b)
    (zero : test r b s x = 0) : (s = 1 ∧ x = -1) ∨ (s = r ∧ x = b) := by
  obtain ⟨bp, cp⟩ := edge_pos hr hb hg
  have sp : 0 < s := by grind
  have rb := mul_pos hr bp
  have eq : s*(1-3*x^2) - 2*x = 0 := by
    have pos := mul_pos (show 0 < 1+r*b by grind) sp
    unfold test at zero
    rw [hg] at zero
    have e : ((1+r*b)*s)*(s*(1-3*x^2)-2*x) = 0 := by grind
    have := congrArg (fun z => ((1+r*b)*s)⁻¹ * z) e
    rw [← Semiring.mul_assoc, Field.inv_mul_cancel (by grind), Semiring.one_mul,
      Semiring.mul_zero] at this
    exact this
  by_cases h : x ≤ 0
  · left
    have hx : x = -1 := by
      apply Classical.byContradiction
      intro ne
      have := mul_pos sp (mul_pos (show 0 < 1+x by grind) (show 0 < 1-3*x by grind))
      have := mul_nonneg (show 0 ≤ 1-s by grind) (show 0 ≤ -x by grind)
      grind
    rw [hx] at eq
    grind
  · right
    unfold gap at hg
    have hx : x = b := by
      apply Classical.byContradiction
      intro ne
      have := mul_pos sp (show 0 < b+x by grind)
      have := mul_pos (show 0 < b-x by grind) (show 0 < 2+3*s*(b+x) by grind)
      have := mul_nonneg (show 0 ≤ s-r by grind) (show 0 ≤ 1-3*b^2 by grind)
      grind
    rw [hx] at eq
    by_cases he : s = r
    · exact ⟨he, hx⟩
    · have := mul_pos (show 0 < s-r by grind) cp
      grind

theorem Rule.contact (rule : Rule r b l) (hr : 0 < r) (hu : r ≤ 1) (hb : 0 ≤ b)
    (hg : gap r b = 0) (a : Atom R) (ha : a ∈ l) (hw : 0 < a.weight) :
    (a.radius = 1 ∧ a.height = -1) ∨ (a.radius = r ∧ a.height = b) := by
  have h := moment_nonneg (f := fun s x => test r b s x - r*gap r b) rule.weights
    (fun p hp h => by
      obtain ⟨hs, lo, hi⟩ := rule.support p hp h
      have := margin hr hb (by grind) (s := p.radius) (by grind) (by grind) lo hi
      grind)
  have z := h.2 (by rw [slack_eq, rule.linear, rule.quadratic, hg]; grind) a ha hw
  obtain ⟨hs, lo, hi⟩ := rule.support a ha hw
  exact CommonCap.contact hr hb hg (by grind) (by grind) lo hi (by grind)

/-- Both contacts have strictly negative third row. Equality cannot survive
even one more moment, including at coincident radii. -/
theorem Rule.strict (rule : Rule r b l) (hr : 0 < r) (hu : r ≤ 1) (hb : 0 ≤ b)
    (cubic : moment third l = 0) : gap r b < 0 := by
  have bound := rule.bound hr hu hb
  by_cases hg : gap r b = 0
  · obtain ⟨bp, cp⟩ := edge_pos hr hb hg
    have neg (a : Atom R) (ha : a ∈ l) (hw : 0 < a.weight) :
        0 < -third a.radius a.height := by
      unfold third
      rcases rule.contact hr hu hb hg a ha hw with ⟨hs, hx⟩ | ⟨hs, hx⟩
      · rw [hs, hx]
        grind
      · rw [hs, hx]
        have := mul_pos (mul_pos hr (mul_pos hr hr)) (mul_pos bp (show 0 < 3-5*b^2 by grind))
        grind
    have zero : moment (fun s x => -third s x) l = -moment third l := by
      clear rule cubic bound neg
      induction l with
      | nil => simp only [moment]; grind
      | cons a l ih => simp only [moment]; grind
    have vanish := (moment_nonneg (f := fun s x => -third s x) rule.weights
      (fun a ha hw => Preorder.le_of_lt (neg a ha hw))).2 (by rw [zero, cubic]; grind)
    have empty : ∀ a ∈ l, a.weight = 0 := by
      intro a ha
      have := rule.weights a ha
      by_cases hw : 0 < a.weight
      · have := neg a ha hw
        have := vanish a ha hw
        grind
      · grind
    have mass := rule.mass
    suffices moment (fun _ _ => 1) l = 0 by grind
    clear rule cubic mass neg vanish zero
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.mem_cons, forall_eq_or_imp] at empty
      rw [moment, empty.1, ih empty.2]
      grind
  · grind

/-- The matrix checked by the signed common-unit predicate.
A singular block belongs to the feasible side. -/
theorem block_iff (hr : 0 < r) (hu : r ≤ 1) (hb : 0 ≤ b) :
    (0 < 3*r ∧ 0 < r-2*b ∧ (3*r*b)^2 < (3*r)*(r-2*b)) ↔ ¬ ∃ l, Rule r b l := by
  rw [feasible_iff hr hu hb]
  have := mul_nonneg (show 0 ≤ r by grind) (sq_nonneg (a := b))
  have h := Field.IsOrdered.mul_lt_mul_iff_of_pos_left (a := 2*b+3*r*b^2) (b := r)
    (show 0 < 3*r by grind)
  grind

/-- The first two required outer moments cannot be chosen independently.
This is the localizing test for (1+x)(b-x) in the Legendre basis. -/
theorem outer_localizer (b : R) (weights : ∀ a ∈ l, 0 ≤ a.weight)
    (support : ∀ a ∈ l, 0 < a.weight → a.radius = 1 ∧ -1 ≤ a.height ∧ a.height ≤ b) :
    moment second l ≤ (3*b-1)*moment (fun _ _ => 1) l + 3*(b-1)*moment first l := by
  have h := moment_nonneg (f := fun _ x => (1+x)*(b-x)) weights (by
    intro a ha hw
    obtain ⟨_, lo, hi⟩ := support a ha hw
    exact mul_nonneg (by grind) (by grind))
  have eq : 3*moment (fun _ x => (1+x)*(b-x)) l =
      (3*b-1)*moment (fun _ _ => 1) l + 3*(b-1)*moment first l - moment second l := by
    clear h
    induction l with
    | nil => simp only [moment]; grind
    | cons a l ih =>
      simp only [List.mem_cons, forall_eq_or_imp] at weights support
      have := ih weights.2 support.2
      by_cases hw : 0 < a.weight
      · have hs := (support.1 hw).1
        simp only [moment, first, second, hs]
        grind
      · have hz : a.weight = 0 := by grind
        simp only [moment, hz]
        grind
  grind

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.CommonCap
