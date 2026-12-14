import Mhd.Frontiers.RankOneKypMomentQuadrature

/-! Soundness of a weighted B9 certificate at fixed parameters. -/

namespace Mhd.RankOneKypMomentRigidity.Moments.Dual

open Matrix Quadrature
open scoped RealInnerProductSpace MatrixOrder

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]
variable {s : Moments E} {β ρ t ε : ℝ}

inductive PencilId
  | lower14 | lower23 | upper14 | upper23

def PencilId.eval (s : Moments E) (β ρ t : ℝ) : PencilId → Pencil E
  | .lower14 => s.L14 β 1
  | .lower23 => s.L23 β 1 t
  | .upper14 => s.L14 β ρ
  | .upper23 => s.L23 β ρ t

/-- Tensor directions are unrestricted. The mixed test only uses the lower endpoint. -/
inductive Test
  | minusG₁
  | g₂
  | self (a : PencilId) (v : Fin 3 × Fin 3 → ℝ)
  | mixed (v : Fin 3 × Fin 3 → ℝ)
  | y (a : PencilId) (v : Fin 3 → ℝ)

def Test.eval (s : Moments E) (β ρ t : ℝ) : Test → ℝ
  | .minusG₁ => -s.g₁ t
  | .g₂ => s.g₂ t
  | .self a v => star v ⬝ᵥ tensor (a.eval s β ρ t) (a.eval s β ρ t) *ᵥ v
  | .mixed v => star v ⬝ᵥ tensor (s.L14 β 1) (s.L23 β 1 t) *ᵥ v
  | .y a v => star v ⬝ᵥ withY s (a.eval s β ρ t) *ᵥ v

theorem Test.nonneg (h : s.Nine β ρ t) (r : Test) : 0 ≤ r.eval s β ρ t := by
  cases r with
  | minusG₁ => exact neg_nonneg.mpr h.first
  | g₂ => exact h.second
  | self a v =>
    cases a
    · exact h.lower.left.dotProduct_mulVec_nonneg v
    · exact h.lower.right.dotProduct_mulVec_nonneg v
    · exact h.upper14.dotProduct_mulVec_nonneg v
    · exact h.upper23.dotProduct_mulVec_nonneg v
  | mixed v => exact h.lower.mixed.dotProduct_mulVec_nonneg v
  | y a v =>
    cases a
    · exact h.y14.dotProduct_mulVec_nonneg v
    · exact h.y23.dotProduct_mulVec_nonneg v
    · exact h.y14u.dotProduct_mulVec_nonneg v
    · exact h.y23u.dotProduct_mulVec_nonneg v

def sum (w : ι → ℝ) (tests : ι → Test) (s : Moments E) (β ρ t : ℝ) : ℝ :=
  ∑ i, w i * (tests i).eval s β ρ t

variable {w : ι → ℝ} {tests : ι → Test}

theorem nonneg (hw : ∀ i, 0 ≤ w i) (h : s.Nine β ρ t) :
    0 ≤ sum w tests s β ρ t :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) ((tests i).nonneg h)

variable {x : Index → Point ℝ}

/-- A Gram vector and the values of the same affine expression on the samples. -/
private inductive Aff (s : Moments E) (x : Index → Point ℝ) : E → (Index → ℝ) → Prop
  | coord (i : Option (Fin 7)) : Aff s x (row s i) (fun k => row (pointMass (x k)) i)
  | add {a b f g} : Aff s x a f → Aff s x b g → Aff s x (a + b) (fun k => f k + g k)
  | sub {a b f g} : Aff s x a f → Aff s x b g → Aff s x (a - b) (fun k => f k - g k)
  | neg {a f} : Aff s x a f → Aff s x (-a) (fun k => -f k)
  | smul (c : ℝ) {a f} : Aff s x a f → Aff s x (c • a) (fun k => c • f k)

private theorem Aff.pair {a b : E} {f g : Index → ℝ}
    (hf : Aff s x a f) (hg : Aff s x b g) (hm : Matches s x) :
    avg (fun k => ⟪f k, g k⟫) = ⟪a, b⟫ := by
  induction hf with
  | coord i =>
    induction hg with
    | coord j => exact hm i j
    | _ => simp only [inner_add_right, inner_sub_right, inner_neg_right, real_inner_smul_right,
        avg_add, avg_sub, avg_neg, avg_mul, *]
  | _ => simp only [inner_add_left, inner_sub_left, inner_neg_left, real_inner_smul_left,
      avg_add, avg_sub, avg_neg, avg_mul, *]

private theorem Aff.block_entry {a e b u v z : E} {A B C U V Z : Index → ℝ}
    (ha : Aff s x a A) (he : Aff s x e C) (hb : Aff s x b B)
    (hu : Aff s x u U) (hv : Aff s x v V) (hz : Aff s x z Z) (i j : Fin 3) :
    Aff s x (block a e b u v z i j)
      (fun k => block (A k) (C k) (B k) (U k) (V k) (Z k) i j) := by
  fin_cases i <;> fin_cases j <;>
    first | exact ha | exact he | exact hb | exact hu | exact hv | exact hz

private theorem PencilId.entry (a : PencilId) (s : Moments E) (x : Index → Point ℝ)
    (β ρ t : ℝ) (i j : Fin 3) :
    Aff s x (a.eval s β ρ t i j) (fun k => a.eval (pointMass (x k)) β ρ t i j) := by
  have c := Aff.coord (s := s) (x := x)
  have o := c none
  have y := c (some 1)
  have z := c (some 2)
  have p := c (some 3)
  have b := c (some 4)
  have h := c (some 5)
  have k := c (some 6)
  have left (r : ℝ) := Aff.block_entry (((z.sub p).smul (4*r)).sub o) (h.smul (2*r))
    ((o.smul (7/5)).sub (b.smul (4*r))) z y.neg (o.smul β) i j
  have right (r : ℝ) := Aff.block_entry ((p.smul (4*r)).sub o) (k.smul (2*r))
    ((o.smul (7/5)).sub ((z.sub b).smul (4*r))) (z.smul t) y.neg (o.smul β) i j
  cases a
  · exact left 1
  · exact right 1
  · exact left ρ
  · exact right ρ

private theorem avg_sum (f : Index → ι → ℝ) :
    avg (fun k => ∑ i, f k i) = ∑ i, avg (fun k => f k i) := by
  simp only [avg, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_div]

private theorem avg_contract (v : ι → ℝ) {M : Matrix ι ι ℝ} {A : Index → Matrix ι ι ℝ}
    (h : ∀ i j, avg (fun k => A k i j) = M i j) :
    avg (fun k => star v ⬝ᵥ A k *ᵥ v) = star v ⬝ᵥ M *ᵥ v := by
  have mul (f : Index → ℝ) (c : ℝ) : avg (fun k => f k * c) = avg f * c := by
    simpa only [mul_comm c] using avg_mul c f
  simp only [mulVec, dotProduct, avg_sum, avg_mul, mul, h]

theorem Test.average (r : Test) (hm : Matches s x) (β ρ t : ℝ) :
    avg (fun k => r.eval (pointMass (x k)) β ρ t) = r.eval s β ρ t := by
  have c := Aff.coord (s := s) (x := x)
  have X := c (some 0)
  have Y := c (some 1)
  have Z := c (some 2)
  have P := c (some 3)
  have B := c (some 4)
  have H := c (some 5)
  have K := c (some 6)
  have e (a : PencilId) := a.entry s x β ρ t
  cases r with
  | minusG₁ =>
    simp only [Test.eval, g₁, avg_neg, avg_sub, avg_mul]
    exact congrArg Neg.neg (congrArg₂ (· - ·) (X.pair ((X.add K).add ((Y.add H).smul t)) hm)
      (congrArg ((1-t^2) * ·) (Z.pair P hm)))
  | g₂ =>
    simp only [Test.eval, Moments.g₂, avg_sub, avg_mul]
    exact congrArg₂ (· - ·) (Y.pair ((Y.add H).add ((X.add K).smul t)) hm)
      (congrArg ((1-t^2) * ·) (Z.pair B hm))
  | self a v =>
    exact avg_contract v fun i j => (e a i.1 j.1).pair (e a i.2 j.2) hm
  | mixed v =>
    exact avg_contract v fun i j => (e .lower14 i.1 j.1).pair (e .lower23 i.2 j.2) hm
  | y a v =>
    exact avg_contract v fun i j => Y.pair (e a i j) hm

/-- The scalar bound must hold even on samples that fail the pencil tests. -/
theorem lift_lower (s : Moments E)
    (h : ∀ p : Point ℝ, ε ≤ -sum w tests (pointMass p) β ρ t) :
    ε ≤ -sum w tests s β ρ t := by
  obtain ⟨x, hm⟩ := exists_points s
  simpa only [sum, avg_const, avg_neg, avg_sum, avg_mul, Test.average _ hm] using
    avg_mono (fun k => h (x k))

theorem exclude (s : Moments E) (hw : ∀ i, 0 ≤ w i) (hε : 0 < ε)
    (h : ∀ p : Point ℝ, ε ≤ -sum w tests (pointMass p) β ρ t) :
    ¬ s.Nine β ρ t := by
  intro hs
  exact (hε.trans_le (lift_lower s h)).not_ge (neg_nonpos.mpr (nonneg hw hs))

end
end Mhd.RankOneKypMomentRigidity.Moments.Dual
