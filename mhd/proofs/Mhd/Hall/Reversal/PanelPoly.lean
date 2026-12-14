import Mhd.Certificates.Arithmetic.Enclosure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Certified polynomial arithmetic on the unit panel

Coefficients are in ascending order. The interpretation uses Horner's rule
with a fixed choice of each real coefficient for the entire panel. It
therefore supports differentiation and exact integration of monomials.
-/

namespace Mhd.HallReversal.PanelPoly

open Mhd.Certificates

abbrev Poly := List Band

def grid : ℕ := 10 ^ 24

theorem grid_pos : 0 < grid := by decide

inductive Holds : Poly → (ℝ → ℝ) → Prop
  | nil : Holds [] (fun _ => 0)
  | cons {a : Band} {c : ℝ} {p : Poly} {f : ℝ → ℝ} :
      a.Holds c → Holds p f → Holds (a :: p) (fun x => c + x * f x)

variable {a b : Band} {c d x : ℝ} {p q : Poly} {f g : ℝ → ℝ}

theorem holds_const (ha : a.Holds c) : Holds [a] (fun _ => c) := by
  simpa only [mul_zero, add_zero] using Holds.cons ha .nil

theorem holds_affine (ha : a.Holds c) (hb : b.Holds d) :
    Holds [a,b] (fun x => c + d * x) := by
  simpa only [mul_comm _ d] using Holds.cons ha (holds_const hb)

def exact (l : List ℤ) : Poly := l.map fun z => Band.pt z grid

noncomputable def eval : List ℤ → ℝ → ℝ
  | [], _ => 0
  | z :: l, x => (z : ℝ) / grid + x * eval l x

theorem holds_exact (l : List ℤ) : Holds (exact l) (eval l) := by
  induction l with
  | nil => exact .nil
  | cons z l ih => exact .cons (Band.point z grid grid_pos) ih

theorem eval_zero (l : List ℤ) : eval l 0 = (l.headD 0 : ℝ) / grid := by
  cases l <;> simp [eval]

theorem eval_one (l : List ℤ) : eval l 1 = (l.sum : ℝ) / grid := by
  induction l with
  | nil => simp [eval]
  | cons z l ih => simp [eval, ih, add_div]

def add : Poly → Poly → Poly
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => a.add b :: add p q

def neg (p : Poly) : Poly := p.map Band.neg

def scale (a : Band) (p : Poly) : Poly := p.map a.mul

def shift (p : Poly) : Poly := Band.pt 0 :: p

theorem Holds.add (hf : Holds p f) (hg : Holds q g) :
    Holds (add p q) (fun x => f x + g x) := by
  induction hf generalizing q g with
  | nil => simpa only [PanelPoly.add, zero_add] using hg
  | @cons a c p f ha hf ih =>
    cases hg with
    | nil => simpa only [PanelPoly.add, add_zero] using cons ha hf
    | @cons b d q g hb hg =>
      rw [show (fun x => c + x * f x + (d + x * g x)) =
          (fun x => c + d + x * (f x + g x)) by funext x; ring]
      exact cons (ha.add hb) (ih hg)

theorem Holds.neg (hf : Holds p f) : Holds (neg p) (fun x => -f x) := by
  induction hf with
  | nil => simpa only [PanelPoly.neg, List.map_nil, neg_zero] using Holds.nil
  | @cons a c p f ha _ ih =>
    rw [show (fun x => -(c + x * f x)) = (fun x => -c + x * -f x) by funext x; ring]
    exact cons ha.neg ih

theorem Holds.scale (hf : Holds p f) (ha : a.Holds c) :
    Holds (scale a p) (fun x => c * f x) := by
  induction hf with
  | nil => simpa only [PanelPoly.scale, List.map_nil, mul_zero] using Holds.nil
  | @cons b d q g hb _ ih =>
    rw [show (fun x => c * (d + x * g x)) = (fun x => c * d + x * (c * g x))
      by funext x; ring]
    exact cons (ha.mul hb) ih

theorem Holds.shift (hf : Holds p f) : Holds (shift p) (fun x => x * f x) := by
  simpa only [PanelPoly.shift, zero_add] using cons Band.zero hf

theorem Holds.differentiable (hf : Holds p f) : Differentiable ℝ f := by
  induction hf with
  | nil => exact differentiable_const _
  | cons _ _ ih => exact (differentiable_id.mul ih).const_add _

theorem Holds.hasDerivAt (hf : Holds p f) (x : ℝ) : HasDerivAt f (deriv f x) x :=
  (hf.differentiable x).hasDerivAt

theorem Holds.continuous (hf : Holds p f) : Continuous f := hf.differentiable.continuous

private def weight : Poly → ℕ → Poly
  | [], _ => []
  | a :: p, n => (Band.pt n).mul a :: weight p (n + 1)

/-- Drop the constant coefficient and multiply each remaining coefficient by
its original index. -/
def diff (p : Poly) : Poly := weight p.tail 1

private theorem deriv_cons (hf : Holds p f) (c : ℝ) (x : ℝ) :
    deriv (fun t => c + t * f t) x = f x + x * deriv f x := by
  simpa only [Pi.mul_apply, one_mul] using (((hasDerivAt_id' x).mul (hf.hasDerivAt x)).const_add c).deriv

private theorem Holds.weight (hf : Holds p f) (n : ℕ) :
    Holds (weight p n) (fun x => n * f x + x * deriv f x) := by
  induction hf generalizing n with
  | nil => simpa only [PanelPoly.weight, deriv_const', mul_zero, add_zero] using Holds.nil
  | @cons a c p f ha hf ih =>
    have hn : (Band.pt n).Holds (n : ℝ) := by simpa using Band.point n 1 (by decide)
    rw [show (fun x => n * (c + x * f x) + x * deriv (fun t => c + t * f t) x) =
      (fun x => n * c + x * (↑(n + 1) * f x + x * deriv f x)) by
        funext x
        rw [deriv_cons hf, Nat.cast_add, Nat.cast_one]
        ring]
    exact cons (hn.mul ha) (ih (n + 1))

theorem Holds.diff (hf : Holds p f) : Holds (diff p) (deriv f) := by
  cases hf with
  | nil => simpa only [PanelPoly.diff, List.tail_nil, PanelPoly.weight, deriv_const'] using Holds.nil
  | @cons a c p f ha hf =>
    rw [show deriv (fun t => c + t * f t) = (fun x => f x + x * deriv f x)
      from funext (deriv_cons hf c)]
    simpa only [PanelPoly.diff, List.tail_cons, Nat.cast_one, one_mul] using hf.weight 1

/-- Horner evaluation with the input enclosed in the whole unit panel. -/
private def panelRange : Poly → Band
  | [] => Band.pt 0
  | a :: p => (a.add ((Band.mk 0 1 1).mul (panelRange p))).outward grid

def small (p : Poly) (n : ℕ) : Bool := (panelRange p).small n

private theorem Holds.panelRange (hf : Holds p f) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (panelRange p).Holds (f x) := by
  have hu : (Band.mk 0 1 1).Holds x := by
    refine ⟨by simp, ⟨?_, ?_⟩⟩
    · simpa using hx.1
    · simpa using hx.2
  induction hf with
  | nil => exact Band.zero
  | cons ha _ ih => exact (ha.add (hu.mul ih)).outward grid_pos

theorem Holds.small (hf : Holds p f) {n : ℕ} (hs : small p n = true)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : |f x| ≤ 1 / (n : ℝ) := by
  apply (hf.panelRange hx).abs _ hs
  simp only [PanelPoly.small, Band.small, Bool.and_eq_true, decide_eq_true_eq] at hs
  exact hs.1.1.1

/- The monomials of the squared polynomial have integrals 1/(k+1), with
k+1 bounded by twice the input length. Its factorial clears every such
denominator. After rounding each input to the grid, we can add the integer
numerators directly and defer all further rounding until the final result. -/

private def addAt (d : ℕ) (a b : Band) : Band := ⟨a.lo + b.lo, a.hi + b.hi, d⟩

private def AtDen (a : Band) (n : ℕ) (c : ℝ) : Prop := a.den = n ∧ a.Holds c

private theorem AtDen.add {n : ℕ} (ha : AtDen a n c) (hb : AtDen b n d) :
    AtDen (addAt n a b) n (c + d) := by
  refine ⟨rfl, ⟨ha.1 ▸ ha.2.pos, ?_⟩⟩
  simpa only [addAt, ha.1, hb.1, Int.cast_add, add_div] using ha.2.bounds.add hb.2.bounds

private theorem zero_at {n : ℕ} (hn : 0 < n) : AtDen (Band.pt 0 n) n 0 := by
  exact ⟨rfl, by simpa using Band.point 0 n hn⟩

private def monomial (n : ℕ) (a : Band) (k : ℕ) : Band :=
  let m : ℤ := ↑(n / (k + 1))
  let b := a.outward grid
  ⟨b.lo * m, b.hi * m, grid * n⟩

private theorem monomial_holds (ha : a.Holds c) {k N : ℕ} (hk : k + 1 ≤ N) :
    AtDen (monomial N.factorial a k) (grid * N.factorial)
      (c * ∫ x in (0 : ℝ)..1, x ^ k) := by
  let m := N.factorial / (k + 1)
  have hs : m * (k + 1) = N.factorial :=
    Nat.div_mul_cancel (Nat.dvd_factorial (Nat.succ_pos k) hk)
  have hp := Nat.factorial_pos N
  have hm : 0 < (m : ℝ) := by
    exact_mod_cast Nat.pos_of_mul_pos_right (hs.symm ▸ hp : 0 < m * (k + 1))
  have hs' : (m : ℝ) * (k + 1) = N.factorial := by exact_mod_cast hs
  have hg : 0 < (grid : ℝ) := by exact_mod_cast grid_pos
  have he (z : ℤ) : ((z * ↑(N.factorial / (k + 1)) : ℤ) : ℝ) / ↑(grid * N.factorial) =
      (z : ℝ) / grid * (1 / (k + 1 : ℝ)) := by
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    change (z : ℝ) * m / (grid * (N.factorial : ℝ)) = _
    rw [← hs']
    field_simp
  refine ⟨rfl, ⟨by exact_mod_cast Nat.mul_pos grid_pos hp, ?_⟩⟩
  simp only [monomial, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, he]
  have hb := (ha.outward grid_pos).bounds
  have hn : (0 : ℝ) ≤ 1 / (k + 1 : ℝ) := by positivity
  exact ⟨mul_le_mul_of_nonneg_right hb.lo hn, mul_le_mul_of_nonneg_right hb.hi hn⟩

private def moment (n : ℕ) : Poly → ℕ → Band
  | [], _ => Band.pt 0 (grid * n)
  | a :: p, k => addAt (grid * n) (monomial n a k) (moment n p (k + 1))

private theorem Holds.moment (hf : Holds p f) {k N : ℕ} (hk : k + p.length ≤ N) :
    AtDen (moment N.factorial p k) (grid * N.factorial) (∫ x in (0 : ℝ)..1, x ^ k * f x) := by
  induction hf generalizing k with
  | nil =>
    simpa only [PanelPoly.moment, mul_zero, intervalIntegral.integral_zero]
      using zero_at (Nat.mul_pos grid_pos (Nat.factorial_pos N))
  | @cons a c p f ha hf ih =>
    rw [List.length_cons] at hk
    rw [show (fun x => x ^ k * (c + x * f x)) =
        (fun x => c * x ^ k + x ^ (k + 1) * f x) by funext x; ring,
      intervalIntegral.integral_add (g := fun x => x ^ (k + 1) * f x)
        (((continuous_id'.pow k).const_mul c).intervalIntegrable _ _)
        (((continuous_id'.pow (k + 1)).mul hf.continuous).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
    exact (monomial_holds ha (k := k) (N := N) (by omega)).add (ih (k := k + 1) (by omega))

/-- Peel off the constant in the square. The mixed terms require just one
moment of the tail and each pair of indices is processed once. -/
private def squareMoment (n : ℕ) : Poly → ℕ → Band
  | [], _ => Band.pt 0 (grid * (grid * n))
  | a :: p, k =>
    let mixed := addAt (grid * n) (moment n (a :: p) k) (moment n p (k + 1))
    addAt (grid * (grid * n)) ((a.outward grid).mul mixed) (squareMoment n p (k + 2))

private theorem Holds.squareMoment (hf : Holds p f) {k N : ℕ} (hk : k + 2 * p.length ≤ N) :
    AtDen (squareMoment N.factorial p k) (grid * (grid * N.factorial))
      (∫ x in (0 : ℝ)..1, x ^ k * f x ^ 2) := by
  induction hf generalizing k with
  | nil =>
    simpa only [PanelPoly.squareMoment, zero_pow (by decide : 2 ≠ 0), mul_zero,
      intervalIntegral.integral_zero] using
      zero_at (Nat.mul_pos grid_pos (Nat.mul_pos grid_pos (Nat.factorial_pos N)))
  | @cons a c p f ha hf ih =>
    rw [List.length_cons] at hk
    have hm := ((cons ha hf).moment (k := k) (N := N) (by rw [List.length_cons]; omega)).add
      (hf.moment (k := k + 1) (N := N) (by omega))
    have hc := hf.continuous
    rw [show (fun x => x ^ k * (c + x * f x) ^ 2) =
        (fun x => c * (x ^ k * (c + x * f x) + x ^ (k + 1) * f x) +
          x ^ (k + 2) * f x ^ 2) by funext x; ring,
      intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add]
    · refine AtDen.add ⟨?_, (ha.outward grid_pos).mul hm.2⟩ (ih (k := k + 2) (by omega))
      simp only [Band.mul, Band.outward, hm.1]
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

def integralSq (p : Poly) : Band := (squareMoment (2 * p.length).factorial p 0).outward grid

theorem Holds.integralSq (hf : Holds p f) :
    (integralSq p).Holds (∫ x in (0 : ℝ)..1, f x ^ 2) := by
  simpa only [PanelPoly.integralSq, pow_zero, one_mul] using
    (hf.squareMoment (k := 0) (N := 2 * p.length) (by omega)).2.outward grid_pos

end Mhd.HallReversal.PanelPoly
