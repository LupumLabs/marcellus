import Mhd.Frontiers.RankOneKypCollisionBase
import Mhd.Frontiers.RankOneKypRotation
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Module

/-!
Conditional rigidity for a degree-two moment matrix at one endpoint.
Use the report's normalization β = 4q/15. A Gram vector represents an affine
form, so its inner product with a second vector is the expected product.
No representing measure is assumed.

At the exact collision the three tensor tests suffice given a lower bound
on E[Y]. With two further tests from R, an upper bound on E[Z] suffices
instead. Neither bound is assumed to follow from the parameters alone.
-/

namespace Mhd.RankOneKypMomentRigidity

open Matrix
open scoped RealInnerProductSpace MatrixOrder

noncomputable section

/-- The seven coordinates in the fixed-ratio chart, with V = tZ. -/
structure Point (E : Type*) where
  X : E
  Y : E
  Z : E
  P : E
  B : E
  H : E
  K : E

namespace Point

variable (p : Point ℝ)

/-- Both Schur complements vanish. Only the constant pivot β is cleared. -/
structure ZeroBlocks (β r t : ℝ) : Prop where
  top14 : β * (4 * r * (p.Z - p.P) - 1) = p.Z ^ 2
  bot14 : β * (7 / 5 - 4 * r * p.B) = (-p.Y) ^ 2
  off14 : β * (2 * r * p.H) = p.Z * (-p.Y)
  top23 : β * (4 * r * p.P - 1) = (t * p.Z) ^ 2
  bot23 : β * (7 / 5 - 4 * r * (p.Z - p.B)) = (-p.Y) ^ 2
  off23 : β * (2 * r * p.K) = (t * p.Z) * (-p.Y)

def g₁ (t : ℝ) := p.X * (p.X + p.K + t * (p.Y + p.H)) - (1 - t ^ 2) * p.Z * p.P

def g₂ (t : ℝ) := p.Y * (p.Y + p.H + t * (p.X + p.K)) - (1 - t ^ 2) * p.Z * p.B

def vec : Fin 8 → ℝ := ![1, p.X, p.Y, p.Z, p.P, p.B, p.H, p.K]

end Point

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A normalized PSD moment matrix via a Gram realization. -/
structure Moments (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] extends Point E where
  one : E
  unit : ⟪one, one⟫ = 1

abbrev Pencil (E : Type*) := Matrix (Fin 3) (Fin 3) E

def block (a e b u v w : E) : Pencil E := !![a, e, u; e, b, v; u, v, w]

/-- Entrywise expansion of E[L ⊗ N], with no product of means. -/
def tensor (L N : Pencil E) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
  Matrix.of fun i j => ⟪L i.1 j.1, N i.2 j.2⟫

namespace Moments

variable (s : Moments E)

def S := gram ℝ ![s.one, s.X, s.Y, s.Z, s.P, s.B, s.H, s.K]

theorem psd : s.S.PosSemidef := posSemidef_gram ℝ _

theorem normalized : s.S 0 0 = 1 := s.unit

def mean (x : E) := ⟪x, s.one⟫

def g₁ (t : ℝ) := ⟪s.X, s.X + s.K + t • (s.Y + s.H)⟫ - (1 - t ^ 2) * ⟪s.Z, s.P⟫

def g₂ (t : ℝ) := ⟪s.Y, s.Y + s.H + t • (s.X + s.K)⟫ - (1 - t ^ 2) * ⟪s.Z, s.B⟫

def L14 (β r : ℝ) : Pencil E :=
  block ((4 * r) • (s.Z - s.P) - s.one) ((2 * r) • s.H)
    ((7 / 5 : ℝ) • s.one - (4 * r) • s.B) s.Z (-s.Y) (β • s.one)

def L23 (β r t : ℝ) : Pencil E :=
  block ((4 * r) • s.P - s.one) ((2 * r) • s.K)
    ((7 / 5 : ℝ) • s.one - (4 * r) • (s.Z - s.B)) (t • s.Z) (-s.Y) (β • s.one)

/-- Only three of the pencil tensor tests in R, all at the same endpoint. -/
structure Tests (β r t : ℝ) : Prop where
  left : (tensor (s.L14 β r) (s.L14 β r)).PosSemidef
  mixed : (tensor (s.L14 β r) (s.L23 β r t)).PosSemidef
  right : (tensor (s.L23 β r t) (s.L23 β r t)).PosSemidef

end Moments

/-- Conversely every normalized PSD moment matrix has this form. -/
theorem exists_moments {S : Matrix (Fin 8) (Fin 8) ℝ} (hs : S.PosSemidef) (h : S 0 0 = 1) :
    ∃ s : Moments (EuclideanSpace ℝ (Fin 8)), s.S = S := by
  obtain ⟨B, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hs.nonneg
  let v (j : Fin 8) : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 fun i => B i j
  have he (i j : Fin 8) : ⟪v i, v j⟫ = S i j := by
    rw [hb, star_eq_conjTranspose, mul_apply]
    simp [v, EuclideanSpace.inner_toLp_toLp, dotProduct, mul_comm]
  refine ⟨⟨⟨v 1, v 2, v 3, v 4, v 5, v 6, v 7⟩, v 0, (he 0 0).trans h⟩, ?_⟩
  have hv : ![v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] = v := by
    funext i
    fin_cases i <;> rfl
  change gram ℝ ![v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] = S
  rw [hv]
  exact Matrix.ext he

/-- A two-coordinate antisymmetric test gives an expected principal minor. -/
private theorem minor {L : Pencil E} (h : (tensor L L).PosSemidef) (i j : Fin 3)
    (hs : L j i = L i j) : ⟪L i j, L i j⟫ ≤ ⟪L i i, L j j⟫ := by
  have ht := (h.submatrix ![(i, j), (j, i)]).dotProduct_mulVec_nonneg ![1, -1]
  simp [dotProduct, mulVec, tensor, Fin.sum_univ_two, hs, real_inner_comm (L j j) (L i i)] at ht
  simpa only [real_inner_self_eq_norm_sq, real_inner_comm (L i i) (L j j)] using ht

/-- Test the mixed tensor on (βeᵢ − xe₃) ⊗ (βeⱼ − ye₃). -/
def compress (L : Pencil E) (i : Fin 3) (β x : ℝ) :=
  (β ^ 2) • L i i - (β * x) • (L i 2 + L 2 i) + (x ^ 2) • L 2 2

theorem cross {L N : Pencil E} (h : (tensor L N).PosSemidef) (i j : Fin 3)
    (β x y : ℝ) : 0 ≤ ⟪compress L i β x, compress N j β y⟫ := by
  have ht := (h.submatrix ![(i, j), (i, 2), (2, j), (2, 2)]).dotProduct_mulVec_nonneg
    ![β ^ 2, -(β * y), -(β * x), x * y]
  simp [dotProduct, mulVec, tensor, Fin.sum_univ_four, cons_val_two, cons_val_three] at ht
  simp only [compress, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  linarith only [ht]

/-- Four scalar tests on the antisymmetric subspace of one self tensor.
The fourth uses the two directions e₁ + c e₂ and e₃. -/
structure Minors (L : Pencil E) (c : ℝ) : Prop where
  top : ⟪L 0 2, L 0 2⟫ ≤ ⟪L 0 0, L 2 2⟫
  bot : ⟪L 1 2, L 1 2⟫ ≤ ⟪L 1 1, L 2 2⟫
  plane : ⟪L 0 1, L 0 1⟫ ≤ ⟪L 0 0, L 1 1⟫
  tilted : ⟪L 0 2 + c • L 1 2, L 0 2 + c • L 1 2⟫ ≤
    ⟪L 0 0 + (2 * c) • L 0 1 + (c ^ 2) • L 1 1, L 2 2⟫

theorem minors_of_psd {a e b u v w : E}
    (h : (tensor (block a e b u v w) (block a e b u v w)).PosSemidef) (c : ℝ) :
    Minors (block a e b u v w) c := by
  refine ⟨minor h 0 2 rfl, minor h 1 2 rfl, minor h 0 1 rfl, ?_⟩
  have ht := (h.submatrix ![(0, 2), (2, 0), (1, 2), (2, 1)]).dotProduct_mulVec_nonneg
    ![1, -1, c, -c]
  simp [dotProduct, mulVec, tensor, block, Fin.sum_univ_four, cons_val_two, cons_val_three,
    real_inner_comm a w, real_inner_comm b w, real_inner_comm e w, real_inner_comm u v] at ht
  simp only [← real_inner_self_eq_norm_sq] at ht
  change ⟪u + c • v, u + c • v⟫ ≤ ⟪a + (2 * c) • e + (c ^ 2) • b, w⟫
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm u v]
  linarith only [ht]

variable {s : Moments E} {p : Point ℝ} {β r t : ℝ}

namespace Moments

/-- A smaller sufficient subsystem of the three PSD tests, at a specified target.
The two mixed directions are chosen in the kernels of the target pencils. -/
structure Directions (s : Moments E) (p : Point ℝ) (β r t : ℝ) : Prop where
  left : Minors (s.L14 β r) (2 * r * p.H)
  right : Minors (s.L23 β r t) (2 * r * p.K)
  top : 0 ≤ ⟪compress (s.L14 β r) 0 β p.Z, compress (s.L23 β r t) 0 β (t * p.Z)⟫
  bot : 0 ≤ ⟪compress (s.L14 β r) 1 β (-p.Y), compress (s.L23 β r t) 1 β (-p.Y)⟫

theorem Tests.directions (h : s.Tests β r t) (p : Point ℝ) : s.Directions p β r t :=
  ⟨minors_of_psd h.left _, minors_of_psd h.right _, cross h.mixed 0 0 _ _ _, cross h.mixed 1 1 _ _ _⟩

/-- Sum the upper and lower Schur diagonals separately. -/
theorem budgets_of_minors {a b : ℝ} (l : Minors (s.L14 β r) a) (u : Minors (s.L23 β r t) b) :
    (1 + t ^ 2) * ⟪s.Z, s.Z⟫ ≤ β * (4 * r * s.mean s.Z - 2) ∧
    2 * ⟪s.Y, s.Y⟫ ≤ β * (14 / 5 - 4 * r * s.mean s.Z) := by
  have h₁ := l.top
  have h₂ := u.top
  have h₃ := l.bot
  have h₄ := u.bot
  change ⟪s.Z, s.Z⟫ ≤ ⟪(4 * r) • (s.Z - s.P) - s.one, β • s.one⟫ at h₁
  change ⟪t • s.Z, t • s.Z⟫ ≤ ⟪(4 * r) • s.P - s.one, β • s.one⟫ at h₂
  change ⟪-s.Y, -s.Y⟫ ≤ ⟪(7 / 5 : ℝ) • s.one - (4 * r) • s.B, β • s.one⟫ at h₃
  change ⟪-s.Y, -s.Y⟫ ≤ ⟪(7 / 5 : ℝ) • s.one - (4 * r) • (s.Z - s.B), β • s.one⟫ at h₄
  simp only [inner_neg_left, inner_neg_right, inner_sub_left, real_inner_smul_left, real_inner_smul_right,
    s.unit, mean] at h₁ h₂ h₃ h₄ ⊢
  constructor
  · linarith only [h₁, h₂]
  · linarith only [h₃, h₄]

theorem Directions.budgets (h : s.Directions p β r t) :
    (1 + t ^ 2) * ⟪s.Z, s.Z⟫ ≤ β * (4 * r * s.mean s.Z - 2) ∧
    2 * ⟪s.Y, s.Y⟫ ≤ β * (14 / 5 - 4 * r * s.mean s.Z) :=
  budgets_of_minors h.left h.right

end Moments

theorem Point.ZeroBlocks.budgets (h : p.ZeroBlocks β r t) :
    (1 + t ^ 2) * p.Z ^ 2 = β * (4 * r * p.Z - 2) ∧
    2 * p.Y ^ 2 = β * (14 / 5 - 4 * r * p.Z) := by
  constructor
  · linarith only [h.top14, h.top23]
  · linarith only [h.bot14, h.bot23]

/-- The upper budget is strictly increasing at Z*, independently of t.
The positivity uses both diagonal sums. -/
theorem Point.ZeroBlocks.slope (h : p.ZeroBlocks β r t) (hb : 0 < β) (hr : 0 < r) :
    0 < 4 * β * r - 2 * (1 + t ^ 2) * p.Z := by
  have hz : 0 < p.Z := by
    apply pos_of_mul_pos_right _ (show 0 ≤ 4 * β * r by positivity)
    linarith only [h.budgets.1, hb, mul_nonneg (show 0 ≤ 1 + t ^ 2 by positivity) (sq_nonneg p.Z)]
  apply pos_of_mul_pos_right _ hz.le
  linarith only [h.budgets.1, h.budgets.2, hb, sq_nonneg p.Y]

namespace Moments

private theorem square (s : Moments E) (x : E) (a : ℝ) :
    ⟪x - a • s.one, x - a • s.one⟫ = ⟪x, x⟫ - a ^ 2 - 2 * a * (s.mean x - a) := by
  simp only [mean, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, s.unit, real_inner_comm x s.one]
  ring

/-- Quantitative bounds for the squared Gram errors. For positive β and r
they give E[Z] ≥ Z* and Y* E[Y] ≤ Y*². Equality in the second bound forces
both Gram errors to vanish. -/
theorem Directions.errors (h : s.Directions p β r t) (hp : p.ZeroBlocks β r t) :
    (1 + t ^ 2) * ⟪s.Z - p.Z • s.one, s.Z - p.Z • s.one⟫ ≤
      (4 * β * r - 2 * (1 + t ^ 2) * p.Z) * (s.mean s.Z - p.Z) ∧
    2 * ⟪s.Y - p.Y • s.one, s.Y - p.Y • s.one⟫ + 4 * β * r * (s.mean s.Z - p.Z) ≤
      4 * p.Y * (p.Y - s.mean s.Y) := by
  rw [square, square]
  constructor
  · linarith only [h.budgets.1, hp.budgets.1]
  · linarith only [h.budgets.2, hp.budgets.2]

theorem Directions.transverse (h : s.Directions p β r t) (hp : p.ZeroBlocks β r t)
    (hb : 0 < β) (hr : 0 < r) (hy : p.Y ^ 2 ≤ p.Y * s.mean s.Y) :
    s.Z = p.Z • s.one ∧ s.Y = p.Y • s.one := by
  obtain ⟨hz, hw⟩ := h.errors hp
  have hs := hp.slope hb hr
  have ht : 0 < 1 + t ^ 2 := by positivity
  have hz' := nonneg_of_mul_nonneg_right ((mul_nonneg ht.le real_inner_self_nonneg).trans hz) hs
  have he : s.mean s.Z - p.Z ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (show 0 < 4 * β * r by positivity)
    linarith only [hy, hw, real_inner_self_nonneg (x := s.Y - p.Y • s.one)]
  constructor
  · apply sub_eq_zero.mp
    exact real_inner_self_nonpos.mp (nonpos_of_mul_nonpos_right
      (hz.trans (mul_nonpos_of_nonneg_of_nonpos hs.le he)) ht)
  · apply sub_eq_zero.mp
    apply real_inner_self_nonpos.mp
    linarith only [hy, hw, mul_nonneg (show 0 ≤ 4 * β * r by positivity) hz']

private theorem centered {a x : ℝ} (ha : β * a = x ^ 2) (w u : E) :
    (β ^ 2) • w - (β * x) • (x • u + x • u) + (x ^ 2) • β • u =
      (β ^ 2) • (w - a • u) := by
  calc
    _ = (β ^ 2) • w - (β * x ^ 2) • u := by module
    _ = _ := by rw [← ha]; module

private theorem opposite {x : E} {d : ℝ} (hd : 0 < d)
    (h : 0 ≤ ⟪-(d • x), d • x⟫) : x = 0 := by
  rw [inner_neg_left, neg_nonneg] at h
  exact smul_right_injective E hd.ne' ((real_inner_self_nonpos.mp h).trans (smul_zero d).symm)

/-- The upper mixed direction kills the full P error once Z is fixed. -/
theorem Directions.upper_diagonal (h : s.Directions p β r t) (hp : p.ZeroBlocks β r t)
    (hb : 0 < β) (hr : 0 < r) (hz : s.Z = p.Z • s.one) :
    s.P = p.P • s.one := by
  let d := β ^ 2 * 4 * r
  have hd : 0 < d := by unfold d; positivity
  have top14 : compress (s.L14 β r) 0 β p.Z = -(d • (s.P - p.P • s.one)) := by
    change (β ^ 2) • ((4 * r) • (s.Z - s.P) - s.one) - (β * p.Z) • (s.Z + s.Z) +
      (p.Z ^ 2) • β • s.one = _
    rw [hz, centered hp.top14]
    unfold d
    module
  have top23 : compress (s.L23 β r t) 0 β (t * p.Z) = d • (s.P - p.P • s.one) := by
    change (β ^ 2) • ((4 * r) • s.P - s.one) - (β * (t * p.Z)) • (t • s.Z + t • s.Z) +
      ((t * p.Z) ^ 2) • β • s.one = _
    rw [hz, smul_smul t, centered hp.top23]
    unfold d
    module
  have hu := h.top
  rw [top14, top23] at hu
  exact sub_eq_zero.mp (opposite hd hu)

/-- The two mixed directions kill the full errors in P and B, including the
mean errors. There is no need to infer their means first. -/
theorem Directions.diagonal (h : s.Directions p β r t) (hp : p.ZeroBlocks β r t)
    (hb : 0 < β) (hr : 0 < r) (hz : s.Z = p.Z • s.one) (hy : s.Y = p.Y • s.one) :
    s.P = p.P • s.one ∧ s.B = p.B • s.one := by
  let d := β ^ 2 * 4 * r
  have hd : 0 < d := by unfold d; positivity
  have bot14 : compress (s.L14 β r) 1 β (-p.Y) = -(d • (s.B - p.B • s.one)) := by
    change (β ^ 2) • ((7 / 5 : ℝ) • s.one - (4 * r) • s.B) - (β * -p.Y) • (-s.Y + -s.Y) +
      ((-p.Y) ^ 2) • β • s.one = _
    rw [hy, ← neg_smul, centered hp.bot14]
    unfold d
    module
  have bot23 : compress (s.L23 β r t) 1 β (-p.Y) = d • (s.B - p.B • s.one) := by
    change (β ^ 2) • ((7 / 5 : ℝ) • s.one - (4 * r) • (s.Z - s.B)) -
      (β * -p.Y) • (-s.Y + -s.Y) + ((-p.Y) ^ 2) • β • s.one = _
    rw [hz, hy, ← neg_smul, centered hp.bot23]
    unfold d
    module
  have hv := h.bot
  rw [bot14, bot23] at hv
  exact ⟨h.upper_diagonal hp hb hr hz, sub_eq_zero.mp (opposite hd hv)⟩

/-- After the diagonals and last column have become deterministic, two
antisymmetric tests give a bound on E[e²] and a supporting bound on c E[e]. -/
private theorem off {a b c x y : ℝ} {e : E} (s : Moments E) (hb : 0 < β)
    (ha : β * a = x ^ 2) (hd : β * b = y ^ 2) (hc : β * c = x * y)
    (hm : Minors (block (a • s.one) e (b • s.one) (x • s.one) (y • s.one) (β • s.one)) c) :
    e = c • s.one := by
  have hab : a * b = c ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hb.ne')
    calc
      β ^ 2 * (a * b) = (β * a) * (β * b) := by ring
      _ = (β * c) ^ 2 := by rw [ha, hd, hc, mul_pow]
      _ = _ := by ring
  have hn := hm.plane
  have ht := hm.tilted
  change ⟪e, e⟫ ≤ ⟪a • s.one, b • s.one⟫ at hn
  change ⟪x • s.one + c • y • s.one, x • s.one + c • y • s.one⟫ ≤
    ⟪a • s.one + (2 * c) • e + (c ^ 2) • b • s.one, β • s.one⟫ at ht
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, s.unit, mul_one] at hn ht
  have he : c ^ 2 ≤ c * s.mean e := by
    apply le_of_mul_le_mul_left _ hb
    unfold mean
    linarith only [ht, ha, congrArg (fun z => c ^ 2 * z) hd, congrArg (fun z => c * z) hc]
  apply sub_eq_zero.mp
  apply real_inner_self_nonpos.mp
  rw [square]
  linarith only [he, hn, hab]

theorem Directions.offDiagonal (h : s.Directions p β r t) (hp : p.ZeroBlocks β r t)
    (hb : 0 < β) (hr : 0 < r) (hz : s.Z = p.Z • s.one) (hy : s.Y = p.Y • s.one)
    (hP : s.P = p.P • s.one) (hB : s.B = p.B • s.one) :
    s.H = p.H • s.one ∧ s.K = p.K • s.one := by
  have hd : 2 * r ≠ 0 := by positivity
  constructor
  · apply smul_right_injective E hd
    dsimp only
    rw [smul_smul]
    apply off s hb hp.top14 hp.bot14 hp.off14
    have hl := h.left
    unfold L14 at hl
    rw [hz, hy, hP, hB, ← neg_smul] at hl
    convert hl using 2 <;> module
  · apply smul_right_injective E hd
    dsimp only
    rw [smul_smul]
    apply off s hb hp.top23 hp.bot23 hp.off23
    have hl := h.right
    unfold L23 at hl
    rw [hz, hy, hP, hB, ← neg_smul, smul_smul t] at hl
    convert hl using 2 <;> module

/-- Exact evaluation of every moment, with the rank stated separately. -/
structure Evaluates (s : Moments E) (p : Point ℝ) : Prop where
  matrix : s.S = vecMulVec p.vec p.vec
  rank : s.S.rank = 1

private theorem evaluates_of_coords (hx : s.X = p.X • s.one) (hy : s.Y = p.Y • s.one)
    (hz : s.Z = p.Z • s.one) (hP : s.P = p.P • s.one) (hB : s.B = p.B • s.one)
    (hH : s.H = p.H • s.one) (hK : s.K = p.K • s.one) : s.Evaluates p := by
  have hv : ![s.one, s.X, s.Y, s.Z, s.P, s.B, s.H, s.K] = fun i => p.vec i • s.one := by
    rw [hx, hy, hz, hP, hB, hH, hK]
    funext i
    fin_cases i <;> first | rfl | exact (one_smul ℝ s.one).symm
  have he : s.S = vecMulVec p.vec p.vec := by
    unfold S
    rw [hv]
    ext i j
    simp only [gram_apply, vecMulVec_apply, real_inner_smul_left, real_inner_smul_right, s.unit]
    ring
  refine ⟨he, le_antisymm (he ▸ rank_vecMulVec_le p.vec p.vec) ?_⟩
  have h := s.S.rank_submatrix_le (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 0)
  have hu : s.S.submatrix (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 0) = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simpa using s.normalized
  simpa [hu, rank_one] using h

/-- On the exposed face, the compatibility differences have a single linear
term in the X mean, plus a square. -/
private theorem differences (t : ℝ) (hy : s.Y = p.Y • s.one) (hz : s.Z = p.Z • s.one)
    (hP : s.P = p.P • s.one) (hB : s.B = p.B • s.one)
    (hH : s.H = p.H • s.one) (hK : s.K = p.K • s.one) :
    s.g₁ t - p.g₁ t = ⟪s.X - p.X • s.one, s.X - p.X • s.one⟫ +
      (2 * p.X + p.K + t * (p.Y + p.H)) * (s.mean s.X - p.X) ∧
    s.g₂ t - p.g₂ t = t * p.Y * (s.mean s.X - p.X) := by
  rw [square]
  simp only [g₁, g₂, Point.g₁, Point.g₂, mean, hy, hz, hP, hB, hH, hK, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, s.unit, real_inner_comm s.X s.one]
  constructor <;> ring

/-- Ten scalar tensor directions suffice. The Y condition is one-sided
and there is no assumption on E[Z]. The compatibility tests need only
bound the squared error after cancelling the linear term in E[X]. -/
theorem Directions.rigidity (h : s.Directions p β r t) (hp : p.ZeroBlocks β r t)
    (hb : 0 < β) (hr : 0 < r) (hy : p.Y ^ 2 ≤ p.Y * s.mean s.Y)
    (hc : s.g₁ t - p.g₁ t ≤ (2 * p.X + p.K + t * (p.Y + p.H)) * (s.mean s.X - p.X)) :
    s.Evaluates p := by
  obtain ⟨hz, hY⟩ := h.transverse hp hb hr hy
  obtain ⟨hP, hB⟩ := h.diagonal hp hb hr hz hY
  obtain ⟨hH, hK⟩ := h.offDiagonal hp hb hr hz hY hP hB
  rw [(differences t hY hz hP hB hH hK).1] at hc
  exact evaluates_of_coords (sub_eq_zero.mp (real_inner_self_nonpos.mp
    (le_of_add_le_add_right (hc.trans_eq (zero_add _).symm)))) hY hz hP hB hH hK

/-- One linear combination of the two compatibility moments suffices when
tY* ≠ 0. Its value on this face is the squared X error. -/
theorem Directions.rigidity_of_combination (h : s.Directions p β r t) (hp : p.ZeroBlocks β r t)
    (hb : 0 < β) (hr : 0 < r) (hy : p.Y ^ 2 ≤ p.Y * s.mean s.Y)
    (ht : t * p.Y ≠ 0)
    (hc : s.g₁ t - p.g₁ t ≤
      (2 * p.X + p.K + t * (p.Y + p.H)) / (t * p.Y) * (s.g₂ t - p.g₂ t)) :
    s.Evaluates p := by
  obtain ⟨hz, hY⟩ := h.transverse hp hb hr hy
  obtain ⟨hP, hB⟩ := h.diagonal hp hb hr hz hY
  obtain ⟨hH, hK⟩ := h.offDiagonal hp hb hr hz hY hP hB
  rw [(differences t hY hz hP hB hH hK).2, ← mul_assoc, div_mul_cancel₀ _ ht] at hc
  exact h.rigidity hp hb hr hy hc

/-- At any ratio, fixing just the X and Y means is enough. Only g₁
is used, and its expectation may be bounded on one side. -/
theorem Tests.rigidity_of_XY (h : s.Tests β r t) (hp : p.ZeroBlocks β r t)
    (hb : 0 < β) (hr : 0 < r) (hx : s.mean s.X = p.X) (hy : s.mean s.Y = p.Y)
    (hg : s.g₁ t ≤ p.g₁ t) : s.Evaluates p := by
  apply (h.directions p).rigidity hp hb hr
  · rw [hy, sq]
  · simpa [hx] using sub_nonpos.mpr hg

/-- For positive Y* and nonzero t, the single lower bound E[Y] ≥ Y*
suffices. Both signs of t are allowed. -/
theorem Tests.rigidity_of_Y (h : s.Tests β r t) (hp : p.ZeroBlocks β r t)
    (hb : 0 < β) (hr : 0 < r) (ht : t ≠ 0) (hY : 0 < p.Y) (hy : p.Y ≤ s.mean s.Y)
    (hg : s.g₁ t ≤ p.g₁ t) (hg' : s.g₂ t = p.g₂ t) : s.Evaluates p := by
  apply (h.directions p).rigidity_of_combination hp hb hr _ (mul_ne_zero ht hY.ne')
  · simpa [hg'] using sub_nonpos.mpr hg
  · simpa only [sq] using mul_le_mul_of_nonneg_left hy hY.le

end Moments

open RankOneKypRotation RankOneKypCollisionBase RankOneKypLowerCertificates

/-- The six-coordinate slice used for rotation recovery elsewhere in the library. -/
def Point.slice (p : Point ℝ) (t : ℝ) : Slice := ⟨p.Z, t * p.Z, p.P, p.B, p.H, p.K⟩

theorem Point.compatible_iff (hz : p.Z ≠ 0) (hx : 0 < p.X) (hy : 0 < p.Y) :
    (p.slice t).Compatible p.X p.Y ↔ p.g₁ t = 0 ∧ p.g₂ t = 0 := by
  have h₁ : p.X * ((p.slice t).Z * p.X + (p.slice t).linear p.Y) -
      (p.slice t).det * (p.slice t).P = p.Z * p.g₁ t := by
    simp only [slice, Slice.linear, Slice.det, g₁]
    ring
  have h₂ : (p.slice t).constant p.Y + (p.slice t).slope p.Y * p.X = p.Z * p.g₂ t := by
    simp only [slice, Slice.constant, Slice.slope, Slice.det, g₂]
    ring
  constructor
  · intro h
    exact ⟨(mul_eq_zero.mp (h₁.symm.trans (sub_eq_zero.mpr h.first))).resolve_left hz,
      (mul_eq_zero.mp (h₂.symm.trans h.second)).resolve_left hz⟩
  · rintro ⟨ha, hb⟩
    exact ⟨hx, hy, sub_eq_zero.mp (by rw [h₁, ha, mul_zero]), by rw [h₂, hb, mul_zero]⟩

/-- The algebraic collision in the report's scaled coordinates. The stored
root parameter is θ. The scale q of the pencils is W². -/
def collision (c : Root) : Point ℝ :=
  ⟨c.W * c.x, -(c.W * c.y), c.W * c.z, c.A * c.x, -(c.B * c.y),
    c.B * c.z - c.A * c.w + c.W * c.y, c.A * c.z - c.B * c.w - c.W * c.x⟩

theorem collision_zero (c : Root) :
    (collision c).ZeroBlocks (4 * c.W ^ 2 / 15) 1 (c.w / c.z) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₁₄, h₂₃⟩ := c.zero_entries
  simp only [Root.point, ReducedPoint.p1, ReducedPoint.p2, ReducedPoint.p3, ReducedPoint.p4,
    ReducedPoint.p14, ReducedPoint.p23] at h₁ h₂ h₃ h₄ h₁₄ h₂₃
  have hv : c.w / c.z * (c.W * c.z) = c.W * c.w := by
    have := c.z_pos
    field_simp
  constructor <;> simp only [collision, neg_neg, hv]
  · linear_combination 4 * c.W ^ 2 / 15 * h₁
  · linear_combination 4 * c.W ^ 2 / 15 * h₄
  · linear_combination 4 * c.W ^ 2 / 15 * h₁₄
  · linear_combination 4 * c.W ^ 2 / 15 * h₂
  · linear_combination 4 * c.W ^ 2 / 15 * h₃
  · linear_combination 4 * c.W ^ 2 / 15 * h₂₃

theorem collision_products (c : Root) :
    (collision c).g₁ (c.w / c.z) = 0 ∧ (collision c).g₂ (c.w / c.z) = 0 := by
  have := c.z_pos
  constructor <;> simp only [Point.g₁, Point.g₂, collision] <;> field_simp <;> ring

/-- At the exact sextic control, the sole extra condition on the first
moments is the lower bound on the Y mean. No distinct-frequency premise. -/
theorem rigidity_at_collision (c : Root)
    (h : s.Tests (4 * c.W ^ 2 / 15) 1 (c.w / c.z))
    (hy : -(c.W * c.y) ≤ s.mean s.Y) (hg : s.g₁ (c.w / c.z) ≤ 0)
    (hg' : s.g₂ (c.w / c.z) = 0) : s.Evaluates (collision c) := by
  have := c.W_pos
  exact h.rigidity_of_Y (collision_zero c) (by positivity) zero_lt_one
    (div_pos c.w_pos c.z_pos).ne' (neg_pos.mpr (mul_neg_of_pos_of_neg c.W_pos c.y_neg))
    hy (hg.trans_eq (collision_products c).1.symm) (hg'.trans (collision_products c).2.symm)

/-- The test E[Y L] in R, from the affine slack Y. -/
def withY (s : Moments E) (L : Pencil E) : Pencil ℝ := Matrix.of fun i j => ⟪s.Y, L i j⟫

/-! ## An alternative exposing condition using the affine slack Y -/

namespace Moments

/-- At a deterministic zero upper Schur pivot, test the self tensor on
(βe₁ − xe₃) ∧ e₂. The off-diagonal entry is then a multiple of the
second entry of the last column, even if that entry is still random. -/
private theorem upper_null {a x : ℝ} {u e b v : E}
    (ha : β * a = x ^ 2)
    (h : let L := block (a • u) e b (x • u) v (β • u)
         (tensor L L).PosSemidef) : β • e = x • v := by
  have ht := (h.submatrix ![(0, 1), (2, 1), (1, 0), (1, 2)]).dotProduct_mulVec_nonneg
    ![β, -x, -β, x]
  simp [dotProduct, mulVec, tensor, block, Fin.sum_univ_four, cons_val_two, cons_val_three,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm u b, real_inner_comm e v] at ht
  simp only [← real_inner_self_eq_norm_sq] at ht
  apply sub_eq_zero.mp
  apply real_inner_self_nonpos.mp
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm e v]
  linarith only [ht, congrArg (fun z => β * ⟪u, b⟫ * z) ha]

/-- Fixing the upper mean forces Z and P. H and K are then determined as
linear functions of the Y vector. -/
private theorem Tests.upper (h : s.Tests β r t) (hp : p.ZeroBlocks β r t)
    (hb : 0 < β) (hr : 0 < r) (hz : s.mean s.Z ≤ p.Z) :
    s.Z = p.Z • s.one ∧ s.P = p.P • s.one ∧
      β • (2 * r) • s.H = p.Z • (-s.Y) ∧ β • (2 * r) • s.K = (t * p.Z) • (-s.Y) := by
  have hd := h.directions p
  have hZ : s.Z = p.Z • s.one := by
    have hu := (hd.errors hp).1.trans (mul_nonpos_of_nonneg_of_nonpos
      (hp.slope hb hr).le (sub_nonpos.mpr hz))
    exact sub_eq_zero.mp (real_inner_self_nonpos.mp
      (nonpos_of_mul_nonpos_right hu (by positivity)))
  have hP := hd.upper_diagonal hp hb hr hZ
  have h₁ : s.L14 β r = block ((4 * r * (p.Z - p.P) - 1) • s.one)
      ((2 * r) • s.H) ((7 / 5 : ℝ) • s.one - (4 * r) • s.B)
      (p.Z • s.one) (-s.Y) (β • s.one) := by
    unfold L14
    rw [hZ, hP]
    congr 1
    module
  have h₂ : s.L23 β r t = block ((4 * r * p.P - 1) • s.one)
      ((2 * r) • s.K) ((7 / 5 : ℝ) • s.one - (4 * r) • (s.Z - s.B))
      ((t * p.Z) • s.one) (-s.Y) (β • s.one) := by
    unfold L23
    rw [hP, hZ, smul_smul t]
    congr 1
    module
  have hl := h.left
  have hu := h.right
  rw [h₁] at hl
  rw [h₂] at hu
  exact ⟨hZ, hP, upper_null hp.top14 hl, upper_null hp.top23 hu⟩

/-- When Z and P are fixed and the upper Schur pivots vanish, the remaining
compatibility tests reduce to inequalities on XX, XY and YY. -/
private theorem Tests.reduced (h : s.Tests β r t) (hp : p.ZeroBlocks β r t)
    (hb : 0 < β) (hr : 0 < r) (hz : s.mean s.Z ≤ p.Z)
    (hg : s.g₁ t ≤ p.g₁ t) (hg' : p.g₂ t ≤ s.g₂ t) :
    let a := 2 * β * r
    let d := (1 - t ^ 2) * p.Z
    a * (⟪s.X, s.X⟫ - p.X ^ 2) + t * (a - 2 * p.Z) * (⟪s.X, s.Y⟫ - p.X * p.Y) ≤ 0 ∧
    (a - (1 + t ^ 2) * p.Z) * (p.Y ^ 2 - ⟪s.Y, s.Y⟫) +
      a * d * (s.mean s.B - p.B) ≤ a * t * (⟪s.X, s.Y⟫ - p.X * p.Y) ∧
    ⟪s.Y, s.Y⟫ ≤ p.Y ^ 2 ∧ ⟪s.Y, s.Y⟫ - p.Y ^ 2 ≤ 2 * a * (s.mean s.B - p.B) := by
  obtain ⟨hZ, hP, hH, hK⟩ := h.upper hp hb hr hz
  have hd := h.directions p
  have hu := hd.budgets.2
  have hv := hd.right.bot
  change ⟪-s.Y, -s.Y⟫ ≤ ⟪(7 / 5 : ℝ) • s.one - (4 * r) • (s.Z - s.B), β • s.one⟫ at hv
  have h₁ (w : E) := congrArg (fun v => ⟪w, v⟫) hH
  have h₂ (w : E) := congrArg (fun v => ⟪w, v⟫) hK
  have ha : 0 < 2 * β * r := by positivity
  simp only [g₁, g₂, Point.g₁, Point.g₂, hZ, hP, mean, inner_add_right, inner_sub_left,
    inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right, s.unit,
    real_inner_comm s.X s.Y, real_inner_comm s.B s.one] at h₁ h₂ hg hg' hu hv ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hg ha.le, h₂ s.X,
      congrArg (fun x => t * x) (h₁ s.X), congrArg (fun x => p.X * x) hp.off23,
      congrArg (fun x => t * p.X * x) hp.off14]
  · linarith only [mul_le_mul_of_nonneg_left hg' ha.le, h₁ s.Y,
      congrArg (fun x => t * x) (h₂ s.Y), congrArg (fun x => p.Y * x) hp.off14,
      congrArg (fun x => t * p.Y * x) hp.off23]
  · linarith only [hu, hp.budgets.2]
  · linarith only [hv, hp.bot23]

/-- At the positive control the signs are favorable. The second product
and the lower diagonal force XY up, then the first product forces XX down.
Equality in Cauchy gives the two vectors the same direction. -/
private theorem Tests.aligned (h : s.Tests β r t) (hp : p.ZeroBlocks β r t)
    (hb : 0 < β) (hr : 0 < r) (hz : s.mean s.Z ≤ p.Z)
    (hx : 0 < p.X) (hy : 0 < p.Y) (hZ : 0 ≤ p.Z) (hc : p.Z ≤ β * r)
    (ht : 0 < t) (ht' : t ≤ 1) (hg : s.g₁ t ≤ p.g₁ t) (hg' : p.g₂ t ≤ s.g₂ t) :
    p.Y • s.X = p.X • s.Y ∧ ⟪s.Y, s.Y⟫ = p.Y ^ 2 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.reduced hp hb hr hz hg hg'
  have ha : 0 < 2 * β * r := by positivity
  have hd := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ ht.le ht' (n := 2))) hZ
  have hxy : p.X * p.Y ≤ ⟪s.X, s.Y⟫ := by
    apply le_of_mul_le_mul_left _ (mul_pos ha ht)
    have hs : 0 ≤ 2 * β * r - (1 + t ^ 2) * p.Z - (1 - t ^ 2) * p.Z / 2 := by
      linarith only [hd, hc]
    linarith only [h₂, mul_le_mul_of_nonneg_left h₄ hd, mul_nonneg hs (sub_nonneg.mpr h₃)]
  have hxx : ⟪s.X, s.X⟫ ≤ p.X ^ 2 := by
    apply le_of_mul_le_mul_left _ ha
    have hs : 0 ≤ t * (2 * β * r - 2 * p.Z) := mul_nonneg ht.le (by linarith only [hc])
    linarith only [h₁, mul_nonneg hs (sub_nonneg.mpr hxy)]
  have he : p.Y • s.X = p.X • s.Y := by
    apply sub_eq_zero.mp
    apply real_inner_self_nonpos.mp
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm s.X s.Y]
    linarith only [mul_le_mul_of_nonneg_left hxx (sq_nonneg p.Y),
      mul_le_mul_of_nonneg_left h₃ (sq_nonneg p.X),
      mul_le_mul_of_nonneg_left hxy (mul_pos hx hy).le]
  refine ⟨he, le_antisymm h₃ (le_of_mul_le_mul_left ?_ hx)⟩
  have hu := congrArg (fun x => ⟪x, s.Y⟫) he
  simp only [real_inner_smul_left] at hu
  linarith only [hu, mul_le_mul_of_nonneg_left hxy hy.le]

/-- Only the lower two coordinates in the sum of the two Y tests matter. -/
private theorem mean_Y (hp : p.ZeroBlocks β r t) (hb : 0 < β)
    (hy : 0 < p.Y) (hz : s.Z = p.Z • s.one) (hyy : ⟪s.Y, s.Y⟫ = p.Y ^ 2)
    (hw : (withY s (s.L14 β r) + withY s (s.L23 β r t)).PosSemidef) :
    p.Y ≤ s.mean s.Y := by
  have hd := (hw.submatrix ![1, 2]).dotProduct_mulVec_nonneg ![β, p.Y]
  simp [dotProduct, mulVec, Fin.sum_univ_two, withY, L14, L23, block, cons_val_two, hz,
    inner_sub_right, inner_neg_right, real_inner_smul_right] at hd
  simp only [← real_inner_self_eq_norm_sq, hyy] at hd
  unfold mean
  apply le_of_mul_le_mul_left _ (mul_pos hb (pow_pos hy 2))
  linarith only [hd, congrArg (fun x => β * ⟪s.Y, s.one⟫ * x) hp.budgets.2]

/-- With the additional affine tests from R, an upper bound on E[Z] alone
exposes a positive-ratio control. Only one side of each product is needed. -/
theorem Tests.rigidity_of_Z (h : s.Tests β r t) (hp : p.ZeroBlocks β r t)
    (hb : 0 < β) (hr : 0 < r) (hz : s.mean s.Z ≤ p.Z)
    (hx : 0 < p.X) (hy : 0 < p.Y) (hZ : 0 ≤ p.Z) (hc : p.Z ≤ β * r)
    (ht : 0 < t) (ht' : t ≤ 1) (hg : s.g₁ t ≤ p.g₁ t) (hg' : p.g₂ t ≤ s.g₂ t)
    (hw : (withY s (s.L14 β r) + withY s (s.L23 β r t)).PosSemidef) :
    s.Evaluates p := by
  obtain ⟨he, hyy⟩ := h.aligned hp hb hr hz hx hy hZ hc ht ht' hg hg'
  have h₀ := (h.upper hp hb hr hz).1
  have h₁ := mean_Y hp hb hy h₀ hyy hw
  have h₂ := ((h.directions p).transverse hp hb hr
    (by rw [sq]; exact mul_le_mul_of_nonneg_left h₁ hy.le)).2
  have h₃ : s.X = p.X • s.one := by
    rw [h₂, smul_comm p.X p.Y] at he
    exact smul_right_injective E hy.ne' he
  apply h.rigidity_of_XY hp hb hr _ _ hg <;>
    simp only [mean, h₂, h₃, real_inner_smul_left, s.unit, mul_one]

end Moments

/-- At the sextic control, the Y tests in R restore rigidity with the Z
mean capped. The reflection passes the three pencil tests alone. -/
theorem rigidity_at_collision_of_Z (c : Root)
    (h : s.Tests (4 * c.W ^ 2 / 15) 1 (c.w / c.z))
    (hz : s.mean s.Z ≤ c.W * c.z) (hg : s.g₁ (c.w / c.z) ≤ 0)
    (hg' : 0 ≤ s.g₂ (c.w / c.z))
    (hw₁ : (withY s (s.L14 (4 * c.W ^ 2 / 15) 1)).PosSemidef)
    (hw₂ : (withY s (s.L23 (4 * c.W ^ 2 / 15) 1 (c.w / c.z))).PosSemidef) :
    s.Evaluates (collision c) := by
  have hw := c.W_pos
  have hc : c.W * c.z ≤ 4 * c.W ^ 2 / 15 * 1 := by
    have h₀ : c.z ≤ 4 / 15 * c.W := by linarith only [c.W_bounds.1, c.z_bounds.2]
    linarith only [mul_le_mul_of_nonneg_left h₀ hw.le]
  have ht := (div_le_one c.z_pos).mpr (show c.w ≤ c.z by linarith only [c.w_bounds.2, c.z_bounds.1])
  exact h.rigidity_of_Z (collision_zero c) (by positivity) zero_lt_one hz
    (mul_pos hw c.x_pos) (neg_pos.mpr (mul_neg_of_pos_of_neg hw c.y_neg)) (mul_pos hw c.z_pos).le
    hc (div_pos c.w_pos c.z_pos) ht (hg.trans_eq (collision_products c).1.symm)
    ((collision_products c).2.trans_le hg') (hw₁.add hw₂)

/-- Any surviving alternative at the fixed collision parameters must move
both means strictly in the indicated directions. -/
theorem strict_means_of_ne (c : Root)
    (h : s.Tests (4 * c.W ^ 2 / 15) 1 (c.w / c.z))
    (hg : s.g₁ (c.w / c.z) ≤ 0) (hg' : s.g₂ (c.w / c.z) = 0)
    (hw₁ : (withY s (s.L14 (4 * c.W ^ 2 / 15) 1)).PosSemidef)
    (hw₂ : (withY s (s.L23 (4 * c.W ^ 2 / 15) 1 (c.w / c.z))).PosSemidef)
    (hne : s.S ≠ vecMulVec (collision c).vec (collision c).vec) :
    c.W * c.z < s.mean s.Z ∧ s.mean s.Y < -(c.W * c.y) :=
  ⟨lt_of_not_ge fun hz => hne (rigidity_at_collision_of_Z c h hz hg hg'.ge hw₁ hw₂).matrix,
    lt_of_not_ge fun hy => hne (rigidity_at_collision c h hy hg hg').matrix⟩

end
end Mhd.RankOneKypMomentRigidity
