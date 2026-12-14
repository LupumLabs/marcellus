import Mhd.Joule.JouleSpectrum
import Mathlib.Tactic.Linarith

/-!
# A coercive transverse transfer for a periodic shear

Restrict to unit spacing, constant material and field along y, with velocity
`u_z(x,y)` independent of z. Such velocities are discretely solenoidal. Only the
x-directed drive enters the circuit. We reverse both drive and potential signs
to write its input as `+u`. Heat is divided by conductivity, cell volume and
squared field strength, and force by the same factor. The four-point gather
reduces to an x midpoint here. Instead, evaluate the quadratic through x offsets
-1, 0, 1 at 1/2 and scatter with its transpose. The drive drops reflection
covariance, as required by the obstruction in `JouleSpectrum`.

These are finite physical-space identities, with no Fourier correspondence
assumption. They model the optional oriented quadratic transfer in exact
arithmetic. Other polarizations, oblique fields and rounding are outside scope.
-/

namespace Mhd.ResolvedShear

noncomputable section

variable {ι : Type*}

def mid (X : Equiv.Perm ι) (u : ι → ℝ) (i : ι) : ℝ :=
  (u i + u (X i)) / 2

def gather (X : Equiv.Perm ι) (u : ι → ℝ) (i : ι) : ℝ :=
  (-u (X.symm i) + 6 * u i + 3 * u (X i)) / 8

/-- Exactness through degree two despite using an oriented stencil. -/
theorem quadratic_exact (a b c : ℝ) :
    (-(a - b + c) + 6 * c + 3 * (a + b + c)) / 8 =
      a * (1 / 2) ^ 2 + b * (1 / 2) + c := by ring

def diff (X : Equiv.Perm ι) (u : ι → ℝ) (i : ι) : ℝ := u (X i) - u i

def currentX (X : Equiv.Perm ι) (v p : ι → ℝ) (i : ι) : ℝ :=
  v i - diff X p i

def currentY (Y : Equiv.Perm ι) (p : ι → ℝ) (i : ι) : ℝ := -diff Y p i

/-- The sum of outgoing minus incoming currents vanishes at each site. -/
def Closed (X Y : Equiv.Perm ι) (v p : ι → ℝ) : Prop :=
  ∀ i, currentX X v p i - currentX X v p (X.symm i) +
    (currentY Y p i - currentY Y p (Y.symm i)) = 0

/-- Negative transpose load, with magnetic and material factors removed. -/
def force (X : Equiv.Perm ι) (u p : ι → ℝ) (i : ι) : ℝ :=
  -gather X.symm (currentX X (gather X u) p) i

variable [Fintype ι]

def sqSum (u : ι → ℝ) : ℝ := ∑ i, (u i) ^ 2

def heat (X Y : Equiv.Perm ι) (v p : ι → ℝ) : ℝ :=
  sqSum (currentX X v p) + sqSum (currentY Y p)

private theorem shift_pair (X : Equiv.Perm ι) (u v : ι → ℝ) :
    ∑ i, u (X i) * v i = ∑ i, u i * v (X.symm i) := by
  simpa using Equiv.sum_comp X (fun i => u i * v (X.symm i))

theorem transpose (X : Equiv.Perm ι) (u v : ι → ℝ) :
    ∑ i, gather X u i * v i = ∑ i, u i * gather X.symm v i := by
  have row (a b c d : ℝ) : (-a + 6 * b + 3 * c) / 8 * d =
      (-(a * d) + 6 * (b * d) + 3 * (c * d)) * (8 : ℝ)⁻¹ := by ring
  have col (a b c d : ℝ) : d * ((-a + 6 * b + 3 * c) / 8) =
      (-(d * a) + 6 * (d * b) + 3 * (d * c)) * (8 : ℝ)⁻¹ := by ring
  simp only [gather, row, col, ← Finset.sum_mul, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [shift_pair X u v, shift_pair X.symm u v]

/-- Exact lower remainder. The constant 1/4 is attained on alternating lines. -/
theorem gather_lower_identity (X : Equiv.Perm ι) (u : ι → ℝ) :
    64 * sqSum (gather X u) = 16 * sqSum u +
      12 * sqSum (fun i => u i + u (X i)) +
      3 * sqSum (fun i => u (X i) - u (X.symm i)) := by
  let flux (i : ι) := 2 * u i ^ 2 - 6 * u (X i) ^ 2 + 12 * u i * u (X i)
  have h : (∑ i, (flux i - flux (X.symm i))) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp, sub_self]
  rw [← add_zero (_ + _ + _), ← h]
  unfold sqSum
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [flux, gather, Equiv.apply_symm_apply]
  ring

theorem gather_upper_identity (X : Equiv.Perm ι) (u : ι → ℝ) :
    64 * sqSum (gather X u) +
      3 * sqSum (fun i => u (X.symm i) - 2 * u i + u (X i)) = 64 * sqSum u := by
  let flux (i : ι) := -4 * u i ^ 2 + 12 * u (X i) ^ 2 + 24 * u i * u (X i)
  have h : (∑ i, (flux i - flux (X.symm i))) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp, sub_self]
  rw [← add_zero (64 * sqSum u), ← h]
  unfold sqSum
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [flux, gather, Equiv.apply_symm_apply]
  ring

theorem sqSum_nonneg (u : ι → ℝ) : 0 ≤ sqSum u :=
  Finset.sum_nonneg fun i _ => sq_nonneg (u i)

theorem gather_bounds (X : Equiv.Perm ι) (u : ι → ℝ) :
    sqSum u / 4 ≤ sqSum (gather X u) ∧ sqSum (gather X u) ≤ sqSum u := by
  constructor
  · linarith [gather_lower_identity X u, sqSum_nonneg (fun i => u i + u (X i)),
      sqSum_nonneg (fun i => u (X i) - u (X.symm i))]
  · linarith [gather_upper_identity X u,
      sqSum_nonneg (fun i => u (X.symm i) - 2 * u i + u (X i))]

private theorem summation_by_parts (X : Equiv.Perm ι) (p j : ι → ℝ) :
    ∑ i, diff X p i * j i = ∑ i, p i * (j (X.symm i) - j i) := by
  simp only [diff, sub_mul, mul_sub, Finset.sum_sub_distrib, shift_pair X p j]

theorem orthogonal {X Y : Equiv.Perm ι} {v p : ι → ℝ} (h : Closed X Y v p)
    (q : ι → ℝ) :
    ∑ i, diff X q i * currentX X v p i + ∑ i, diff Y q i * currentY Y p i = 0 := by
  rw [summation_by_parts, summation_by_parts, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [← mul_add]
  have e := h i
  rw [show currentX X v p (X.symm i) - currentX X v p i +
      (currentY Y p (Y.symm i) - currentY Y p i) = 0 by linarith, mul_zero]

theorem power {X Y : Equiv.Perm ι} {u p : ι → ℝ} (h : Closed X Y (gather X u) p) :
    ∑ i, u i * force X u p i = -heat X Y (gather X u) p := by
  simp only [force, mul_neg, Finset.sum_neg_distrib, ← transpose]
  congr 1
  rw [← add_zero (heat _ _ _ _), ← orthogonal h p]
  simp only [heat, sqSum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold currentX currentY
  ring

theorem heat_minimal {X Y : Equiv.Perm ι} {v p : ι → ℝ} (h : Closed X Y v p)
    (q : ι → ℝ) : heat X Y v p ≤ heat X Y v q := by
  rw [← add_zero (heat X Y v p), ← mul_zero (2 : ℝ), ← orthogonal h (p - q)]
  simp only [heat, sqSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [currentX, currentY, diff, Pi.sub_apply]
  nlinarith only [sq_nonneg (p (X i) - p i - (q (X i) - q i)),
    sq_nonneg (p (Y i) - p i - (q (Y i) - q i))]

omit [Fintype ι] in
private theorem commute_inv {X Y : Equiv.Perm ι} (c : Function.Commute X Y) :
    Function.Commute X.symm Y := by
  intro i
  apply X.injective
  rw [Equiv.apply_symm_apply, c, Equiv.apply_symm_apply]

omit [Fintype ι] in
private theorem diff_gather {X Y : Equiv.Perm ι} (c : Function.Commute X Y)
    (p : ι → ℝ) : diff Y (gather X p) = gather X (diff Y p) := by
  funext i
  unfold diff gather
  rw [c i, commute_inv c i]
  ring

omit [Fintype ι] in
private theorem gather_current {X Y : Equiv.Perm ι} (c : Function.Commute X Y)
    (u p : ι → ℝ) :
    currentX X (gather X u) (gather X p) = gather X (currentX X u p) ∧
    currentY Y (gather X p) = gather X (currentY Y p) := by
  constructor
  · funext i
    simp only [currentX, diff_gather (Function.Commute.refl (X : ι → ι)), gather]
    ring
  · funext i
    simp only [currentY, diff_gather c, gather]
    ring

omit [Fintype ι] in
theorem closed_gather {X Y : Equiv.Perm ι} (c : Function.Commute X Y)
    {u p : ι → ℝ} (h : Closed X Y u p) :
    Closed X Y (gather X u) (gather X p) := by
  intro i
  rw [(gather_current c u p).1, (gather_current c u p).2]
  unfold gather
  have ci : Function.Commute X Y.symm := (commute_inv c.symm).symm
  rw [ci i, commute_inv ci i]
  have h₁ := h (X i)
  have h₂ := h (X.symm i)
  simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at h₁ h₂ ⊢
  linarith [h i]

/-- The comparison survives the charge projection. The two potentials can have
different gauges. The reference drive is the unfiltered discrete array. In particular no extra electric null mode is introduced. -/
theorem projected_bounds {X Y : Equiv.Perm ι} (c : Function.Commute X Y)
    {u p q : ι → ℝ} (h : Closed X Y u p) (k : Closed X Y (gather X u) q) :
    heat X Y u p / 4 ≤ heat X Y (gather X u) q ∧
      heat X Y (gather X u) q ≤ heat X Y u p := by
  have hg := closed_gather c h
  rw [le_antisymm (heat_minimal k (gather X p)) (heat_minimal hg q)]
  unfold heat
  rw [(gather_current c u p).1, (gather_current c u p).2]
  obtain ⟨a, b⟩ := gather_bounds X (currentX X u p)
  obtain ⟨d, e⟩ := gather_bounds X (currentY Y p)
  constructor <;> linarith

private theorem diff_bound (X : Equiv.Perm ι) (v : ι → ℝ) :
    sqSum (diff X v) ≤ 4 * sqSum v := by
  calc
    _ ≤ ∑ i, (2 * v (X i) ^ 2 + 2 * v i ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [diff]
      nlinarith only [sq_nonneg (v (X i) + v i)]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Equiv.sum_comp X (fun i => (v i) ^ 2), sqSum]
      ring

/-- Even an arbitrary trial potential cannot erase variation along the field.
The discrete curl cancels the gradient exactly. This lower bound needs neither
a reference solve nor an assumption of charge balance. -/
theorem along_field_bound {X Y : Equiv.Perm ι} (c : Function.Commute X Y)
    (u p : ι → ℝ) :
    sqSum (diff Y u) ≤ 32 * heat X Y (gather X u) p := by
  let v := gather X u
  let j := currentX X v p
  let k := currentY Y p
  have curl (i : ι) : diff Y v i = diff Y j i - diff X k i := by
    simp only [j, k, currentX, currentY, diff, c i]
    ring
  have b : sqSum (diff Y v) ≤ 2 * sqSum (diff Y j) + 2 * sqSum (diff X k) := by
    simp only [sqSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [curl]
    nlinarith only [sq_nonneg (diff Y j i + diff X k i)]
  have a : sqSum (diff Y u) / 4 ≤ sqSum (diff Y v) := by
    unfold v
    rw [diff_gather c]
    exact (gather_bounds X (diff Y u)).1
  change _ ≤ 32 * (sqSum j + sqSum k)
  linarith [diff_bound Y j, diff_bound X k]

/-- On the x checkerboard times a y quarter wave the midpoint yields a
closed, cold circuit. The oriented transfer gives an explicit potential,
strict damping and matched heat. These equations need no choice of gauge. -/
theorem checkerboard {X Y : Equiv.Perm ι} {u : ι → ℝ}
    (hx : ∀ i, u (X i) = -u i) (hy : ∀ i, u (Y i) + u (Y.symm i) = 0) :
    Closed X Y (mid X u) 0 ∧ heat X Y (mid X u) 0 = 0 ∧
    Closed X Y (gather X u) (fun i => -u i / 6) ∧
    (∀ i, force X u (fun j => -u j / 6) i = -u i / 12) ∧
    heat X Y (gather X u) (fun i => -u i / 6) = sqSum u / 12 := by
  have back (i : ι) : u (X.symm i) = -u i := by
    simpa using (congrArg Neg.neg (hx (X.symm i))).symm
  have old : mid X u = 0 := by funext i; simp [mid, hx]
  have gx (i : ι) : gather X u i = u i / 2 := by
    rw [gather, hx, back]
    ring
  have j (i : ι) : currentX X (gather X u) (fun k => -u k / 6) i = u i / 6 := by
    rw [currentX, gx, diff, hx]
    ring
  have h : Closed X Y (gather X u) (fun i => -u i / 6) := by
    intro i
    simp only [j, currentY, diff, back, Equiv.apply_symm_apply]
    linarith [hy i]
  have f (i : ι) : force X u (fun k => -u k / 6) i = -u i / 12 := by
    rw [force, gather]
    simp only [j, Equiv.symm_symm, hx, back]
    ring
  refine ⟨by simp [old, Closed, currentX, currentY, diff],
    by simp [old, heat, sqSum, currentX, currentY, diff], h, f, ?_⟩
  have w := power h
  have wf : (∑ i, u i * force X u (fun k => -u k / 6) i) = -(sqSum u / 12) := by
    rw [sqSum, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [f]
    ring
  exact neg_injective (w.symm.trans wf)

section Sample

abbrev Site := ZMod 4 × ZMod 4

def xStep : Equiv.Perm Site := Equiv.addRight (1, 0)

def yStep : Equiv.Perm Site := Equiv.addRight (0, 1)

def sample (i : Site) : ℝ :=
  (![1, -1, 1, -1] : Fin 4 → ℝ) i.1 * (![1, 0, -1, 0] : Fin 4 → ℝ) i.2

private theorem sample_x (i : Site) : sample (xStep i) = -sample i := by
  rcases i with ⟨x, y⟩
  let a : ZMod 4 → ℝ := ![1, -1, 1, -1]
  let b : ZMod 4 → ℝ := ![1, 0, -1, 0]
  change a (x + 1) * b (y + 0) = -(a x * b y)
  rw [add_zero, ← neg_mul]
  have hx : a (x + 1) = -a x := by
    fin_cases x
    · rfl
    · change (1 : ℝ) = - -1
      ring
    · rfl
    · change (1 : ℝ) = - -1
      ring
  rw [hx]

private theorem sample_y (i : Site) : sample (yStep i) + sample (yStep.symm i) = 0 := by
  rcases i with ⟨x, y⟩
  let a : ZMod 4 → ℝ := ![1, -1, 1, -1]
  let b : ZMod 4 → ℝ := ![1, 0, -1, 0]
  change a (x + 0) * b (y + 1) + a (x + -0) * b (y + -1) = 0
  rw [neg_zero, add_zero, ← mul_add]
  have hy : b (y + 1) + b (y + -1) = 0 := by
    fin_cases y
    · exact add_zero (0 : ℝ)
    · exact neg_add_cancel (1 : ℝ)
    · exact add_zero (0 : ℝ)
    · exact add_neg_cancel (1 : ℝ)
  rw [hy, mul_zero]

theorem sample_loss :
    heat xStep yStep (mid xStep sample) 0 = 0 ∧
    0 < heat xStep yStep (gather xStep sample) (fun i => -sample i / 6) := by
  have h := checkerboard sample_x sample_y
  refine ⟨h.2.1, ?_⟩
  rw [h.2.2.2.2]
  apply div_pos _ (by norm_num)
  exact Finset.sum_pos' (fun i _ => sq_nonneg (sample i))
    ⟨(0, 0), Finset.mem_univ _, by change 0 < ((1 : ℝ) * 1) ^ 2; norm_num⟩

/-- Sharpness after projection, on a nonzero closed reference current. -/
theorem sample_sharp :
    Closed xStep yStep sample (fun i => -sample i / 3) ∧
    heat xStep yStep (gather xStep sample) (fun i => -sample i / 6) =
      heat xStep yStep sample (fun i => -sample i / 3) / 4 := by
  have gx (i : Site) : gather xStep sample i = sample i / 2 := by
    have hb : sample (xStep.symm i) = -sample i := by
      simpa using (congrArg Neg.neg (sample_x (xStep.symm i))).symm
    rw [gather, hb, sample_x]
    ring
  constructor
  · intro i
    have h := (checkerboard sample_x sample_y).2.2.1 i
    simp only [currentX, currentY, diff, gx] at h ⊢
    linarith
  · simp only [heat, sqSum, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [currentX, currentY, diff, gx]
    ring

/-- Velocity Laplacian in the z-independent sector at unit spacing. -/
def lap (u : Site → ℝ) (i : Site) : ℝ :=
  u (xStep i) + u (xStep.symm i) + u (yStep i) + u (yStep.symm i) - 4 * u i

def endpoint (i : Site) : ℝ := (128 / 135) * sample i

/-- At the parameters of the periodic Nyquist test, this amplitude solves the
coupled backward Euler momentum and charge equations with the oriented stencil.
The pressure gradient vanishes in this shear sector. -/
theorem sample_step :
    Closed xStep yStep (gather xStep endpoint) (fun i => -endpoint i / 6) ∧
    ∀ i, (endpoint i - sample i) / (1 / 16) =
      (1 / 8) * lap endpoint i +
      (3 / 2) * force xStep endpoint (fun j => -endpoint j / 6) i := by
  have hx (i : Site) : endpoint (xStep i) = -endpoint i := by
    simp [endpoint, sample_x]
  have hy (i : Site) : endpoint (yStep i) + endpoint (yStep.symm i) = 0 := by
    rw [endpoint, endpoint, ← mul_add, sample_y, mul_zero]
  have h := checkerboard hx hy
  refine ⟨h.2.2.1, fun i => ?_⟩
  have hb : endpoint (xStep.symm i) = -endpoint i := by
    simpa using (congrArg Neg.neg (hx (xStep.symm i))).symm
  have l : lap endpoint i = -6 * endpoint i := by
    rw [lap, hx, hb]
    linarith [hy i]
  rw [l, h.2.2.2.1 i, endpoint]
  ring

end Sample

end

/-- info: 'Mhd.ResolvedShear.power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms power

/-- info: 'Mhd.ResolvedShear.projected_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms projected_bounds

/-- info: 'Mhd.ResolvedShear.along_field_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms along_field_bound

/-- info: 'Mhd.ResolvedShear.checkerboard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkerboard

/-- info: 'Mhd.ResolvedShear.sample_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sample_loss

/-- info: 'Mhd.ResolvedShear.sample_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sample_sharp

/-- info: 'Mhd.ResolvedShear.sample_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sample_step

end Mhd.ResolvedShear
