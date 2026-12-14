import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-!
# The harmonic cubic on the empty-layout three-by-three grid

On the physical box `(-1,2)²` put `t=2x−1, u=2y−1`. The marked unit square
becomes `(-1,1)²` in these coordinates. For the common potential
`t³−3tu²`, its negative gradient is the rotated gradient of `s=u³−3t²u`
(rotation `(a,b) ↦ (b,-a)`). The source is zero. Stream gradient energies
are invariant under this two-dimensional dilation.

Replace `u³` by its continuous rowwise quadratic interpolant at the three
old nodes. The old residual stream is `(u−m)³−(u−m)` in row center `m`.
Its only nonzero gradient component is `3(u−m)²−1`.

In one dimension there are seven old nodes and three new interior bubble
nodes. In two dimensions use all 49 old tensor products and the nine new
bubble tensor products. The latter vanish on the entire parent boundary.
The constant and one duplicated parent bubble cause no difficulty.
Quadrature includes all exterior intervals and physical boundary nodes.

The statements below concern this explicit finite nodal model. The
identification of the complete physical divergence-free RT₁ space with rotated
gradients of continuous piecewise Q₂ streams is a separate exact-sequence
argument. A global stream exists on the simply connected box. Each local RT₁
primitive belongs to Q₂: integrate the first flux component vertically, then
subtract the horizontal integral of the second component along the bottom.
Zero divergence gives the required second partial identity. Equality of
normals gives matching tangential derivatives. A fresh stream restricts to an old exterior stream, whose eight
parent boundary nodes extend by a Q₂ polynomial. Subtracting this extension
leaves a zero-boundary four-child stream determined by its nine interior nodes.
For a frozen variation the stream is constant on the connected exterior; fix
that constant to zero. Cellwise tensor Boole integration is exact because
every gradient product has coordinate degree at most four; the endpoint
samples use the derivative on the corresponding closed cell.
-/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.FrozenRepair.EmptyLayoutControl

open Matrix
open scoped BigOperators Matrix Kronecker

abbrev Axis := Fin 10
abbrev Dof := Fin 58

/-- The union of old-old and bubble-bubble tensor products. -/
def pair (i : Dof) : Axis × Axis :=
  if i.val < 49 then (⟨i.val / 7, by omega⟩, ⟨i.val % 7, by omega⟩)
  else (⟨7 + (i.val-49)/3, by omega⟩, ⟨7 + (i.val-49)%3, by omega⟩)

/-- One-dimensional composite Boole quadrature, with four intervals of lengths
2,1,1,2. The integer weight here is 90 times the integration weight. -/
def weight (r : Fin 20) : ℤ :=
  (if r.val/5 = 0 ∨ r.val/5 = 3 then 2 else 1) *
    (![7,32,12,32,7] : Fin 5 → ℤ) ⟨r.val%5, by omega⟩

/-- Four times the old reference coordinate on the sampling interval. -/
def oldRef (r : Fin 20) : ℤ :=
  let p : ℤ := r.val % 5
  if r.val/5 = 1 then p-4 else if r.val/5 = 2 then p else 2*(p-2)

/-- A Q₂ nodal basis polynomial at coordinate `a/4`, scaled by 32, or
its derivative scaled by 4. The derivative includes the child mapping. -/
def shape (der : Bool) (node a scale : ℤ) : ℤ :=
  if der then scale * (if node = 0 then a-2 else if node = 1 then -2*a
    else if node = 2 then a+2 else 0)
  else if node = 0 then a*(a-4) else if node = 1 then 32-2*a*a
    else if node = 2 then a*(a+4) else 0

noncomputable def basis (n : ℤ) : ℝ → ℝ :=
  if n = 0 then fun v => v*(v-1)*(1/2) else if n = 1 then fun v => 1-v^2
  else if n = 2 then fun v => v*(v+1)*(1/2) else fun _ => 0

/-- The integer stencil evaluates the exact nodal polynomial and its mapped
derivative, including the factor of two on the child chart. -/
theorem shape_exact (n a h : ℤ) :
    (shape false n a h : ℝ) = 32 * basis n (a/4) ∧
    (shape true n a h : ℝ) = 4 * h * deriv (basis n) (a/4) := by
  by_cases h₀ : n = 0 <;> by_cases h₁ : n = 1 <;> by_cases h₂ : n = 2 <;>
    constructor <;> simp (disch := fun_prop) [basis, shape, h₀, h₁, h₂,
      deriv_fun_mul, deriv_fun_sub, deriv_fun_add] <;> ring

def sample (der : Bool) (r : Fin 20) (i : Axis) : ℤ :=
  let k := r.val/5
  if i.val < 7 then
    let a : ℤ := if k = 0 then 0 else if k = 3 then 4 else 2
    shape der ((i.val : ℤ)-a) (oldRef r) 1
  else if k = 1 ∨ k = 2 then
    shape der ((i.val : ℤ) - (if k = 1 then 6 else 8)) (2*((r.val%5 : ℕ) - (2 : ℤ))) 2
  else 0

/-- 60 times the one-dimensional mass matrix. -/
def mass : Matrix Axis Axis ℤ :=
  !![16, 8, -4, 0, 0, 0, 0, 0, 0, 0;
    8, 64, 8, 0, 0, 0, 0, 0, 0, 0;
    -4, 8, 32, 8, -4, 0, 0, 16, -1, -4;
    0, 0, 8, 64, 8, 0, 0, 28, 22, 28;
    0, 0, -4, 8, 32, 8, -4, -4, -1, 16;
    0, 0, 0, 0, 8, 64, 8, 0, 0, 0;
    0, 0, 0, 0, -4, 8, 16, 0, 0, 0;
    0, 0, 16, 28, -4, 0, 0, 32, 4, 0;
    0, 0, -1, 22, -1, 0, 0, 4, 16, 4;
    0, 0, -4, 28, 16, 0, 0, 0, 4, 32]

/-- 6 times the one-dimensional stiffness matrix. -/
def stiff : Matrix Axis Axis ℤ :=
  !![7, -8, 1, 0, 0, 0, 0, 0, 0, 0;
    -8, 16, -8, 0, 0, 0, 0, 0, 0, 0;
    1, -8, 14, -8, 1, 0, 0, -4, -2, -4;
    0, 0, -8, 16, -8, 0, 0, 8, 4, 8;
    0, 0, 1, -8, 14, -8, 1, -4, -2, -4;
    0, 0, 0, 0, -8, 16, -8, 0, 0, 0;
    0, 0, 0, 0, 1, -8, 7, 0, 0, 0;
    0, 0, -4, 8, -4, 0, 0, 32, -16, 0;
    0, 0, -2, 4, -2, 0, 0, -16, 28, -16;
    0, 0, -4, 8, -4, 0, 0, 0, -16, 32]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem axis_assembly : ∀ i j : Axis,
    (∑ r, weight r * sample false r i * sample false r j) = 1536 * mass i j ∧
    (∑ r, weight r * sample true r i * sample true r j) = 240 * stiff i j := by
  decide +kernel

/-- 360 times the two-dimensional Dirichlet Gram matrix. -/
def gram (i j : Dof) : ℤ :=
  let a := pair i
  let b := pair j
  stiff a.1 b.1 * mass a.2 b.2 + mass a.1 b.1 * stiff a.2 b.2

/-- 360 times the load against the gradient of the old residual stream. -/
def load (i : Dof) : ℤ :=
  if i.val < 49 then 0 else
    (![480,0,-480,240,0,-240,480,0,-480] : Fin 9 → ℤ) ⟨i.val-49, by omega⟩

def residual16 (r : Fin 20) : ℤ := 3 * (oldRef r)^2 - 16

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem load_assembly : ∀ i : Dof,
    (∑ r, weight r * sample false r (pair i).1) *
      (∑ r, weight r * residual16 r * sample true r (pair i).2) =
      46080 * load i := by decide +kernel

/-- The pre-correction squared norm is `144/5`. -/
theorem initial_energy : 6 * (∑ r, weight r * (residual16 r)^2 : ℤ) * 5 =
    144 * (90 * 16^2) := by decide +kernel

def oldPart : Matrix (Fin 7) (Fin 7) ℤ := !![2268800, 1208200, 2709600, 0, -2709600, -1208200, -2268800;
    429800, 2081275, 2971500, 0, -2971500, -2081275, -429800;
    1872800, -1355900, 16688400, 0, -16688400, 1355900, -1872800;
    -3866800, -3410750, -23986200, 0, 23986200, 3410750, 3866800;
    1872800, -1355900, 16688400, 0, -16688400, 1355900, -1872800;
    429800, 2081275, 2971500, 0, -2971500, -2081275, -429800;
    2268800, 1208200, 2709600, 0, -2709600, -1208200, -2268800]
def bubblePart : Matrix (Fin 3) (Fin 3) ℤ := !![93035250, 0, -93035250;
    104199480, 0, -104199480;
    93035250, 0, -93035250]

/-- Numerators of the fresh correction stream (denominator 300032616). -/
def fresh (i : Dof) : ℤ :=
  if h : i.val < 49 then oldPart ⟨i.val/7, by omega⟩ ⟨i.val%7, by omega⟩
  else bubblePart ⟨(i.val-49)/3, by omega⟩ ⟨(i.val-49)%3, by omega⟩

/-- Numerators of the frozen correction stream (denominator 1264). -/
def frozen (i : Dof) : ℤ :=
  if i.val < 49 then 0 else
    (![375,0,-375,420,0,-420,375,0,-375] : Fin 9 → ℤ) ⟨i.val-49, by omega⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem fresh_normal : ∀ i : Dof, (∑ j, gram i j * fresh j) = 300032616 * load i := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem frozen_normal : ∀ i : Dof, 49 ≤ i.val →
    (∑ j, gram i j * frozen j) = 1264 * load i := by decide +kernel

theorem old_normal (i : Dof) (hi : i.val < 49) : load i = 0 := by simp [load, hi]

/-- Actual tensor evaluations at the two west vertices pick the indicated
degrees of freedom; the factor 1024 comes from the two scaled basis values. -/
theorem west_vertices : ∀ i : Dof,
    sample false 5 (pair i).1 * sample false 5 (pair i).2 = (if i = 16 then 1024 else 0) ∧
    sample false 5 (pair i).1 * sample false 14 (pair i).2 = (if i = 18 then 1024 else 0) := by
  decide +kernel

/-- At the lower and upper west parent vertices, every child bubble vanishes.
The difference in these two exterior correction stream values is the change
of integrated outward normal, up to the orientation of the west side. -/
theorem west_trace_moves :
    ((fresh 16 - fresh 18 : ℤ) : ℚ) / 300032616 = 1390700/12501359 := by
  decide +kernel

theorem squared_errors :
    (144/5 : ℚ) - ((∑ i, load i * frozen i : ℤ) : ℚ)/(360*1264) = 10576/395 ∧
    (144/5 : ℚ) - ((∑ i, load i * fresh i : ℤ) : ℚ)/(360*300032616) =
      1667878896/62506795 ∧
    (10576/395 : ℚ) - 1667878896/62506795 = 90388000/987607361 ∧
    (0 : ℚ) < 1667878896/62506795 ∧ (0 : ℚ) < 90388000/987607361 := by
  decide +kernel

/-- Boole's positive rule, normalized on [0,1], integrates every monomial
through degree five. Products of Q₂ values have degree at most four per axis. -/
theorem boole_moments : ∀ k : Fin 6,
    (∑ i : Fin 5, ((![7,32,12,32,7] : Fin 5 → ℚ) i) *
      ((i.val : ℚ)/4)^k.val) / 90 = 1/(k.val+1 : ℚ) := by decide +kernel

/-- The three seams of the common one-dimensional refinement agree at both
endpoint samples. All three enrichment functions vanish at the ends of the
parent. The tensor-product traces thus agree on each whole overlap. -/
theorem seams_and_support :
    (∀ i : Axis, sample false 4 i = sample false 5 i ∧
      sample false 9 i = sample false 10 i ∧ sample false 14 i = sample false 15 i) ∧
    (∀ i : Axis, 7 ≤ i.val → sample false 5 i = 0 ∧ sample false 14 i = 0) := by
  decide +kernel

/-- Negative potential gradient, rotated stream gradient, and zero divergence
in normalized coordinates; physical coordinates introduce the common factor 2. -/
theorem cubic_data (t u : ℝ) :
    -(deriv (fun x : ℝ => x^3 - 3*x*u^2) t) = 3*u^2 - 3*t^2 ∧
    -(deriv (fun y : ℝ => t^3 - 3*t*y^2) u) = 6*t*u ∧
    deriv (fun y : ℝ => y^3 - 3*t^2*y) u = 3*u^2 - 3*t^2 ∧
    -(deriv (fun x : ℝ => u^3 - 3*x^2*u) t) = 6*t*u ∧
    deriv (fun x : ℝ => 3*u^2 - 3*x^2) t + deriv (fun y : ℝ => 6*t*y) u = 0 := by
  repeat' apply And.intro
  all_goals simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_mul] <;> ring_nf <;> simp

/-- Parent-only pieces of the scaled axis matrices restricted to old nodes.
Fine basis functions are supported wholly on the parent interval. -/
def parentAxis (der : Bool) (i j : Axis) : ℤ :=
  if 7 ≤ i.val ∨ 7 ≤ j.val then (if der then stiff i j else mass i j)
  else if 2 ≤ i.val ∧ i.val ≤ 4 ∧ 2 ≤ j.val ∧ j.val ≤ 4 then
    let m : Matrix (Fin 3) (Fin 3) ℤ :=
      if der then !![7,-8,1; -8,16,-8; 1,-8,7] else !![16,8,-4; 8,64,8; -4,8,16]
    m ⟨(i.val-2)%3, by omega⟩ ⟨(j.val-2)%3, by omega⟩
  else 0

set_option maxHeartbeats 0 in
theorem parent_assembly : ∀ (der : Bool) (i j : Axis),
    (∑ r : Fin 20, if 5 ≤ r.val ∧ r.val < 15 then
      weight r * sample der r i * sample der r j else 0) =
      (if der then 240 else 1536) * parentAxis der i j := by decide +kernel

def outsideGram (i j : Dof) : ℤ :=
  let a := pair i
  let b := pair j
  gram i j - (parentAxis true a.1 b.1 * parentAxis false a.2 b.2 +
    parentAxis false a.1 b.1 * parentAxis true a.2 b.2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
/-- The exterior quadratic form of the correction contains no frozen term since
the frozen correction has zero exterior gradient. Its complement in the
squared gap is the parent contribution. -/
theorem gap_split :
    ((∑ i : Dof, fresh i * ∑ j : Dof, outsideGram i j * fresh j : ℤ) : ℚ) /
      (360 * 300032616^2) = 8067159740000/156283976846881 ∧
    (90388000/987607361 : ℚ) - 8067159740000/156283976846881 =
      492667217832000/12346434170903599 := by decide +kernel

noncomputable section

def realGram : Matrix Dof Dof ℝ := fun i j => (gram i j : ℝ)
def realLoad (i : Dof) : ℝ := load i

/-- Weighted samples give positive semidefiniteness even in the presence of
the constant stream and the duplicated center bubble. -/
private theorem axis_psd (d : Bool) :
    Matrix.PosSemidef (n := Axis) (fun i j => ((if d then stiff i j else mass i j : ℤ) : ℝ)) := by
  let A : Matrix (Fin 20) Axis ℝ := fun r i => sample d r i
  let w : Fin 20 → ℝ := fun r => weight r
  let c : ℝ := if d then 240 else 1536
  have hpos : ∀ r : Fin 20, 0 ≤ weight r := by decide +kernel
  have hw : ∀ r, 0 ≤ w r := fun r => by dsimp [w]; exact_mod_cast hpos r
  have h := (Matrix.PosSemidef.diagonal hw).conjTranspose_mul_mul_same A
  have hc : 0 < c := by cases d <;> norm_num [c]
  have he : (fun i j : Axis => ((if d then stiff i j else mass i j : ℤ) : ℝ)) =
      (c⁻¹ • (Aᴴ * diagonal w * A) : Matrix Axis Axis ℝ) := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply (M := Aᴴ * diagonal w) (N := A),
      Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial, A, w]
    have hsum : (∑ r, (weight r : ℝ) * (sample d r i : ℝ) * (sample d r j : ℝ)) =
        c * ((if d then stiff i j else mass i j : ℤ) : ℝ) := by
      cases d
      · simp only [c, Bool.false_eq_true, ↓reduceIte]; exact_mod_cast (axis_assembly i j).1
      · simp only [c, ↓reduceIte]; exact_mod_cast (axis_assembly i j).2
    simp_rw [mul_comm (sample d _ i : ℝ) (weight _ : ℝ)]
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  rw [he]
  exact h.smul (inv_nonneg.mpr hc.le)

theorem gram_psd : realGram.PosSemidef := by
  have hm := axis_psd false
  have hk := axis_psd true
  let M : Matrix Axis Axis ℝ := fun i j => mass i j
  let K : Matrix Axis Axis ℝ := fun i j => stiff i j
  change M.PosSemidef at hm
  change K.PosSemidef at hk
  have h := ((hk.kronecker hm).add (hm.kronecker hk)).submatrix pair
  have he : realGram = ((K ⊗ₖ M + M ⊗ₖ K).submatrix pair pair) := by
    ext i j
    simp [realGram, gram, Matrix.submatrix, M, K, Matrix.kroneckerMap]
  rw [he]
  exact h

def energy (v : Dof → ℝ) : ℝ :=
  144/5 + (v ⬝ᵥ (realGram *ᵥ v) - 2 * (v ⬝ᵥ realLoad))/360

def coeff (v : Dof → ℤ) (scale : ℤ) (i : Dof) : ℝ := (v i : ℝ)/(scale : ℝ)

private theorem real_normal {a : Dof → ℤ} {s : ℤ} (hs : s ≠ 0) {i : Dof}
    (h : (∑ j, gram i j * a j) = s * load i) :
    (realGram *ᵥ coeff a s) i = realLoad i := by
  have h' : (∑ j, (gram i j : ℝ) * (a j : ℝ)) = (s : ℝ) * (load i : ℝ) := by
    exact_mod_cast h
  simp only [Matrix.mulVec, dotProduct, realGram, coeff, realLoad, mul_div_assoc',
    ← Finset.sum_div, h']
  field_simp

private theorem minimizes {a d : Dof → ℝ}
    (hn : d ⬝ᵥ (realGram *ᵥ a) = d ⬝ᵥ realLoad) : energy a ≤ energy (a + d) := by
  have hp := gram_psd.dotProduct_mulVec_nonneg d
  have hsym : realGramᵀ = realGram := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact gram_psd.isHermitian
  have he := Matrix.dotProduct_transpose_mulVec realGram a d
  rw [hsym] at he
  simp only [energy, Matrix.mulVec_add, add_dotProduct, dotProduct_add]
  simp only [star_trivial] at hp
  linarith

/-- The old, frozen and fresh candidates minimize over every real coefficient
variation allowed by their respective spaces. -/
theorem minimize_all :
    (∀ d : Dof → ℝ, (∀ i, 49 ≤ i.val → d i = 0) → energy 0 ≤ energy d) ∧
    (∀ d : Dof → ℝ, (∀ i, i.val < 49 → d i = 0) →
      energy (coeff frozen 1264) ≤ energy (coeff frozen 1264 + d)) ∧
    (∀ d : Dof → ℝ,
      energy (coeff fresh 300032616) ≤ energy (coeff fresh 300032616 + d)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    simpa using (minimizes (a := 0) (d := d) (by
      simp only [Matrix.mulVec_zero, dotProduct_zero]
      symm
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i.val < 49
      · simp [realLoad, old_normal i hi]
      · simp [hd i (by omega)]))
  · intro d hd
    apply minimizes
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val < 49
    · simp [hd i hi]
    · rw [real_normal (by decide) (frozen_normal i (by omega))]
  · intro d
    apply minimizes
    have hn : realGram *ᵥ coeff fresh 300032616 = realLoad :=
      funext fun i => real_normal (by decide) (fresh_normal i)
    rw [hn]

private theorem energy_value (a : Dof → ℤ) (s : ℤ)
    (hn : coeff a s ⬝ᵥ (realGram *ᵥ coeff a s) = coeff a s ⬝ᵥ realLoad) :
    energy (coeff a s) = 144/5 - ((∑ i, load i * a i : ℤ) : ℝ)/(360 * (s : ℝ)) := by
  have hd : coeff a s ⬝ᵥ realLoad = (∑ i, (load i : ℝ) * (a i : ℝ))/(s : ℝ) := by
    simp only [coeff, realLoad, dotProduct, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [energy, hn, hd]
  push_cast
  ring

/-- Actual values of the real finite minimization problems, with a strictly
positive fresh error and strictly positive frozen-to-fresh squared gap. -/
theorem energy_levels :
    energy 0 = 144/5 ∧ energy (coeff frozen 1264) = 10576/395 ∧
    energy (coeff fresh 300032616) = 1667878896/62506795 ∧
    0 < energy (coeff fresh 300032616) ∧
    energy (coeff frozen 1264) - energy (coeff fresh 300032616) = 90388000/987607361 := by
  have hf := energy_value frozen 1264 (by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val < 49
    · simp [coeff, frozen, hi]
    · rw [real_normal (by decide) (frozen_normal i (by omega))])
  have hg := energy_value fresh 300032616 (by
    rw [show realGram *ᵥ coeff fresh 300032616 = realLoad from
      funext fun i => real_normal (by decide) (fresh_normal i)])
  have f : energy (coeff frozen 1264) = 10576/395 := by
    rw [hf, show (∑ i, load i * frozen i : ℤ) = 921600 by decide +kernel]; norm_num
  have g : energy (coeff fresh 300032616) = 1667878896/62506795 := by
    rw [hg, show (∑ i, load i * fresh i : ℤ) = 228643430400 by decide +kernel]; norm_num
  exact ⟨by simp [energy], f, g, by rw [g]; norm_num, by rw [f,g]; norm_num⟩

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.FrozenRepair.EmptyLayoutControl
