import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Physical-time Fourier equations about a maintained Kolmogorov flow

On the 2π torus take viscosity one and U = (A sin z, 0, 0). For wave
(a,b,c), the two terms before pressure projection are the advection
(A/2)a(q₋ − q₊) and the shear (A/2)(w₋ + w₊)eₓ. Both have real coefficients,
so the real and imaginary parts evolve separately. The kinetic energy
is half the sum of the squared complex Fourier coefficients.
-/

namespace Navier.Shear

set_option autoImplicit false
noncomputable section

abbrev Wave := ℤ × ℤ × ℤ

structure Mode where
  u : ℝ
  v : ℝ
  w : ℝ

def Mode.mass (q : Mode) := q.u ^ 2 + q.v ^ 2 + q.w ^ 2

def Mode.dot (q : Mode) (k : Wave) : ℝ :=
  k.1 * q.u + k.2.1 * q.v + k.2.2 * q.w

def weight (k : Wave) : ℝ := (k.1 : ℝ)^2 + (k.2.1 : ℝ)^2 + (k.2.2 : ℝ)^2

/-- At the zero mode the pressure correction vanishes. -/
def project (k : Wave) (q : Mode) : Mode :=
  let p := q.dot k / weight k
  ⟨q.u - k.1 * p, q.v - k.2.1 * p, q.w - k.2.2 * p⟩

abbrev Field := ℝ → Wave → Mode

def rhs (A : ℝ) (f : Wave → Mode) (k : Wave) : Mode :=
  let (a,b,c) := k
  let l := f (a,b,c-1)
  let h := f (a,b,c+1)
  let r := project k ⟨A / 2 * a * (l.u - h.u) + A / 2 * (l.w + h.w),
    A / 2 * a * (l.v - h.v), A / 2 * a * (l.w - h.w)⟩
  let d := weight k
  ⟨-d * (f k).u - r.u, -d * (f k).v - r.v, -d * (f k).w - r.w⟩

structure Evolves (A : ℝ) (f : Field) (T : ℝ) : Prop where
  solenoidal : ∀ t ∈ Set.Icc 0 T, ∀ k, (f t k).dot k = 0
  equation : ∀ t ∈ Set.Icc 0 T, ∀ k,
    HasDerivAt (fun s => (f s k).u) (rhs A (f t) k).u t ∧
    HasDerivAt (fun s => (f s k).v) (rhs A (f t) k).v t ∧
    HasDerivAt (fun s => (f s k).w) (rhs A (f t) k).w t

structure Flow where
  re : Field
  im : Field

def Flow.mass (q : Flow) (t : ℝ) (k : Wave) :=
  (q.re t k).mass + (q.im t k).mass

def Flow.energyLE (q : Flow) (t E : ℝ) : Prop :=
  ∀ s : Finset Wave, ∑ k ∈ s, q.mass t k ≤ 2 * E

structure Admissible (A : ℝ) (q : Flow) (T : ℝ) : Prop where
  nonneg : 0 ≤ T
  realPart : Evolves A q.re T
  imagPart : Evolves A q.im T
  even : ∀ t ∈ Set.Icc 0 T, ∀ k, q.re t (-k) = q.re t k
  odd : ∀ t ∈ Set.Icc 0 T, ∀ k,
    q.im t (-k) = ⟨-(q.im t k).u, -(q.im t k).v, -(q.im t k).w⟩
  finite : ∀ t ∈ Set.Icc 0 T, ∃ E, q.energyLE t E
  initial : q.energyLE 0 1

/-- Kinetic energy in the streamwise component of the pair ±(0,1,1). -/
def observed (q : Flow) (t : ℝ) :=
  (q.re t (0,1,1)).u ^ 2 + (q.im t (0,1,1)).u ^ 2

def seedCost (f : Field) :=
  (f 0 (0,1,1)).u ^ 2 + (f 0 (0,1,0)).w ^ 2 + 5 * (f 0 (0,1,2)).w ^ 2

def inputs : Finset Wave := {(0,1,1), (0,1,0), (0,1,2), (0,-1,-1), (0,-1,0), (0,-1,-2)}

theorem sum_inputs (f : Wave → ℝ) :
    ∑ k ∈ inputs, f k = f (0,1,1) + (f (0,1,0) + (f (0,1,2) +
      (f (0,-1,-1) + (f (0,-1,0) + f (0,-1,-2))))) := by
  unfold inputs
  iterate 5 rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]

private theorem cost_le {A : ℝ} (f : Field) {T : ℝ} (hT : 0 ≤ T) (h : Evolves A f T) :
    seedCost f ≤ (f 0 (0,1,1)).mass + ((f 0 (0,1,0)).mass + (f 0 (0,1,2)).mass) := by
  have v := h.solenoidal 0 ⟨le_rfl, hT⟩ (0,1,2)
  norm_num [Mode.dot] at v
  unfold seedCost Mode.mass
  rw [show (f 0 (0,1,2)).v = -2 * (f 0 (0,1,2)).w by linarith]
  nlinarith [sq_nonneg (f 0 (0,1,1)).v, sq_nonneg (f 0 (0,1,1)).w,
    sq_nonneg (f 0 (0,1,0)).u, sq_nonneg (f 0 (0,1,0)).v, sq_nonneg (f 0 (0,1,2)).u]

theorem Admissible.budget {A : ℝ} {q : Flow} {T : ℝ} (h : Admissible A q T) :
    seedCost q.re + seedCost q.im ≤ 1 := by
  have hT := h.nonneg
  have sym (k : Wave) : q.mass 0 (-k) = q.mass 0 k := by
    simp [Flow.mass, h.even 0 ⟨le_rfl, hT⟩, h.odd 0 ⟨le_rfl, hT⟩, Mode.mass]
  have e := h.initial inputs
  rw [sum_inputs, show (0,-1,-1) = (-(0,1,1) : Wave) by decide,
    show (0,-1,0) = (-(0,1,0) : Wave) by decide,
    show (0,-1,-2) = (-(0,1,2) : Wave) by decide, sym, sym, sym] at e
  unfold Flow.mass at e
  linarith only [e, cost_le q.re hT h.realPart, cost_le q.im hT h.imagPart]

end
end Navier.Shear

/-- info: 'Navier.Shear.Admissible.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Admissible.budget
