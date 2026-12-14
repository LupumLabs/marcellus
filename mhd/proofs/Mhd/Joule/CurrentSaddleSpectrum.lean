import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spectral bounds for the scaled current/potential saddle matrix

All matrices act on real finite-dimensional coordinate spaces. The Gram bounds are
on squared singular values. The potential space may already be a gauge quotient,
and may be empty. -/

namespace Mhd.CurrentSaddleSpectrum

open Matrix
open scoped MatrixOrder

variable {J Q : Type*}

def saddle (H : Matrix J J ℝ) (F : Matrix Q J ℝ) :
    Matrix (J ⊕ Q) (J ⊕ Q) ℝ :=
  fromBlocks H (-Fᵀ) (-F) 0

variable [Fintype J] [Fintype Q]

/-- The two equations for an eigenvector, written in its current and potential coordinates. -/
structure Eigenpair (H : Matrix J J ℝ) (F : Matrix Q J ℝ) (μ : ℝ)
    (x : J → ℝ) (y : Q → ℝ) : Prop where
  nonzero : x ≠ 0 ∨ y ≠ 0
  current : H *ᵥ x - Fᵀ *ᵥ y = μ • x
  potential : -(F *ᵥ x) = μ • y

theorem saddle_action (H : Matrix J J ℝ) (F : Matrix Q J ℝ) (x : J → ℝ) (y : Q → ℝ) :
    saddle H F *ᵥ Sum.elim x y = Sum.elim (H *ᵥ x - Fᵀ *ᵥ y) (-(F *ᵥ x)) := by
  ext i
  cases i <;> simp [saddle, fromBlocks_mulVec, Function.comp_def, sub_eq_add_neg, neg_mulVec]

variable [DecidableEq J] [DecidableEq Q]
variable {H : Matrix J J ℝ} {F : Matrix Q J ℝ} {μ a b c d : ℝ} {x : J → ℝ} {y : Q → ℝ}

private theorem mem_eigenspace_blocks (z : J ⊕ Q → ℝ) :
    z ∈ Module.End.eigenspace (saddle H F).toLin' μ ↔
      H *ᵥ (z ∘ Sum.inl) - Fᵀ *ᵥ (z ∘ Sum.inr) = μ • (z ∘ Sum.inl) ∧
        -(F *ᵥ (z ∘ Sum.inl)) = μ • (z ∘ Sum.inr) := by
  have action := saddle_action H F (z ∘ Sum.inl) (z ∘ Sum.inr)
  rw [Sum.elim_comp_inl_inr] at action
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, action]
  constructor
  · intro he
    exact ⟨funext fun i => congrFun he (Sum.inl i), funext fun i => congrFun he (Sum.inr i)⟩
  · rintro ⟨ht, hb⟩
    rw [ht, hb]
    funext i
    cases i <;> rfl

/-- A real spectral value of the assembled matrix is equivalent to a nonzero coupled eigenpair. -/
theorem mem_spectrum_iff_eigenpair :
    μ ∈ spectrum ℝ (saddle H F) ↔ ∃ x y, Eigenpair H F μ x y := by
  rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨z, hz, hn⟩ := h.exists_hasEigenvector
    obtain ⟨top, bottom⟩ := (mem_eigenspace_blocks z).mp hz
    refine ⟨z ∘ Sum.inl, z ∘ Sum.inr, ?_, top, bottom⟩
    by_contra! hzero
    apply hn
    funext i
    cases i with
    | inl j => exact congrFun hzero.1 j
    | inr j => exact congrFun hzero.2 j
  · rintro ⟨x, y, h⟩
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := Sum.elim x y)
    constructor
    · exact (mem_eigenspace_blocks _).mpr ⟨h.current, h.potential⟩
    · intro hzero
      exact h.nonzero.elim (fun hx => hx (funext fun i => congrFun hzero (Sum.inl i)))
        (fun hy => hy (funext fun i => congrFun hzero (Sum.inr i)))

/-- Physical Loewner inequalities for the scaled current and constraint Gram matrices. -/
structure Bounds (H : Matrix J J ℝ) (F : Matrix Q J ℝ) (a b c d : ℝ) : Prop where
  currentLower : a • (1 : Matrix J J ℝ) ≤ H
  currentUpper : H ≤ b • (1 : Matrix J J ℝ)
  gramLower : c • (1 : Matrix Q Q ℝ) ≤ F * Fᵀ
  gramUpper : F * Fᵀ ≤ d • (1 : Matrix Q Q ℝ)

omit [Fintype Q] in
/-- The assembled saddle is real symmetric whenever the scaled current lower bound
is nonnegative. It therefore has a real spectral decomposition. -/
theorem Bounds.saddle_isSymm (h : Bounds H F a b c d) (ha : 0 ≤ a) : (saddle H F).IsSymm := by
  have hH : 0 ≤ H := (PosSemidef.one.smul ha).nonneg.trans h.currentLower
  exact (isHermitian_iff_isSymm.mp hH.posSemidef.isHermitian).fromBlocks (by simp) isSymm_zero

private theorem work_mono {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (h : A ≤ B) (v : n → ℝ) : v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v) := by
  simpa only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] using
    (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg v

omit [DecidableEq J] [DecidableEq Q] in
private theorem transpose_work (F : Matrix Q J ℝ) (x : J → ℝ) (y : Q → ℝ) :
    x ⬝ᵥ (Fᵀ *ᵥ y) = y ⬝ᵥ (F *ᵥ x) := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

private theorem normSq_nonneg {n : Type*} [Fintype n] (v : n → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simpa only [star_trivial] using dotProduct_star_self_nonneg v

private theorem normSq_pos {n : Type*} [Fintype n] {v : n → ℝ} (h : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  simpa only [star_trivial] using dotProduct_star_self_pos_iff.mpr h

omit [Fintype Q] in
private theorem current_work (h : Bounds H F a b c d) (x : J → ℝ) :
    a * (x ⬝ᵥ x) ≤ x ⬝ᵥ (H *ᵥ x) ∧ x ⬝ᵥ (H *ᵥ x) ≤ b * (x ⬝ᵥ x) := by
  simpa only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] using
    And.intro (work_mono h.currentLower x) (work_mono h.currentUpper x)

private theorem gram_work (h : Bounds H F a b c d) (y : Q → ℝ) :
    c * (y ⬝ᵥ y) ≤ (Fᵀ *ᵥ y) ⬝ᵥ (Fᵀ *ᵥ y) ∧ (Fᵀ *ᵥ y) ⬝ᵥ (Fᵀ *ᵥ y) ≤ d * (y ⬝ᵥ y) := by
  have eq : y ⬝ᵥ ((F * Fᵀ) *ᵥ y) = (Fᵀ *ᵥ y) ⬝ᵥ (Fᵀ *ᵥ y) := by
    rw [← mulVec_mulVec, ← transpose_work F (Fᵀ *ᵥ y) y]
  simpa only [eq, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] using
    And.intro (work_mono h.gramLower y) (work_mono h.gramUpper y)

/-- For a positive semidefinite response matrix, commuting the two scalar bounds
with the response controls its squared norm by its work. -/
private theorem response_norm_bounds {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {l u : ℝ} (hA : 0 ≤ A) (lo : l • 1 ≤ A) (hi : A ≤ u • 1)
    (v : n → ℝ) :
    l * (v ⬝ᵥ (A *ᵥ v)) ≤ (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ∧
      (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ u * (v ⬝ᵥ (A *ᵥ v)) := by
  have L : Commute (A - l • 1) A :=
    (Commute.refl A).sub_left ((Commute.one_left A).smul_left l)
  have U : Commute (u • 1 - A) A :=
    ((Commute.one_left A).smul_left u).sub_left (Commute.refl A)
  have lower := (Commute.mul_nonneg (sub_nonneg.mpr lo) hA L).posSemidef.dotProduct_mulVec_nonneg v
  have upper := (Commute.mul_nonneg (sub_nonneg.mpr hi) hA U).posSemidef.dotProduct_mulVec_nonneg v
  have symm := (isHermitian_iff_isSymm.mp hA.posSemidef.isHermitian).eq
  have sq : v ⬝ᵥ (A *ᵥ (A *ᵥ v)) = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
    simpa only [symm] using dotProduct_transpose_mulVec A v (A *ᵥ v)
  simpa only [star_trivial, ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sq, sub_nonneg] using And.intro lower upper

omit [DecidableEq J] [DecidableEq Q] in
private theorem Eigenpair.coupling_work (e : Eigenpair H F μ x y) :
    x ⬝ᵥ (Fᵀ *ᵥ y) = -μ * (y ⬝ᵥ y) := by
  rw [transpose_work, neg_eq_iff_eq_neg.mp e.potential, dotProduct_neg, dotProduct_smul,
    smul_eq_mul, neg_mul]

omit [DecidableEq J] [DecidableEq Q] in
private theorem Eigenpair.energy (e : Eigenpair H F μ x y) :
    x ⬝ᵥ (H *ᵥ x) = μ * ((x ⬝ᵥ x) - (y ⬝ᵥ y)) := by
  have law := congrArg (fun v => x ⬝ᵥ v) e.current
  simp only [dotProduct_sub, e.coupling_work, dotProduct_smul, smul_eq_mul] at law
  linarith

private theorem Eigenpair.current_ne_zero (e : Eigenpair H F μ x y)
    (h : Bounds H F a b c d) (hc : 0 < c) : x ≠ 0 := by
  rintro rfl
  have hy := e.nonzero.resolve_left (not_ne_iff.mpr rfl)
  have fy : Fᵀ *ᵥ y = 0 := by simpa using e.current
  have lower := (gram_work h y).1
  rw [fy, zero_dotProduct] at lower
  exact (mul_pos hc (normSq_pos hy)).not_ge lower

/-- Coercivity of the current and full row rank on the quotient exclude a zero eigenvalue. -/
theorem zero_not_mem_spectrum (h : Bounds H F a b c d) (ha : 0 < a) (hc : 0 < c) :
    0 ∉ spectrum ℝ (saddle H F) := by
  intro hz
  obtain ⟨x, y, e⟩ := mem_spectrum_iff_eigenpair.mp hz
  have henergy := e.energy
  rw [zero_mul] at henergy
  exact (mul_pos ha (normSq_pos (e.current_ne_zero h hc))).not_ge
    ((current_work h x).1.trans_eq henergy)

/-- A negative eigenpair obeys both scalar quadratics. The shifted current matrix sends
`x` to `Fᵀy`, and its work at `x` is `-μ‖y‖²`. -/
theorem negative_quadratics (h : Bounds H F a b c d) (ha : 0 < a) (hc : 0 < c)
    (e : Eigenpair H F μ x y) (hn : μ < 0) :
    μ ^ 2 - a * μ ≤ d ∧ c ≤ μ ^ 2 - b * μ := by
  have xx := normSq_pos (e.current_ne_zero h hc)
  have hy : y ≠ 0 := by
    intro hz
    have energy := e.energy
    rw [hz, dotProduct_zero, sub_zero] at energy
    exact ((mul_pos ha xx).trans_le ((current_work h x).1.trans_eq energy)).not_ge
      (mul_neg_of_neg_of_pos hn xx).le
  have yy := normSq_pos hy
  let A := H - μ • (1 : Matrix J J ℝ)
  have lo : (a - μ) • 1 ≤ A := by
    rw [sub_smul]
    exact sub_le_sub_right h.currentLower _
  have hi : A ≤ (b - μ) • 1 := by
    rw [sub_smul]
    exact sub_le_sub_right h.currentUpper _
  have pos : 0 ≤ A :=
    ((PosSemidef.one (R := ℝ) (n := J)).smul (sub_nonneg.mpr (hn.le.trans ha.le))).nonneg.trans lo
  have response : A *ᵥ x = Fᵀ *ᵥ y := by
    rw [show A = H - μ • 1 from rfl, sub_mulVec, smul_mulVec, one_mulVec]
    exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp e.current).trans (add_comm _ _))
  obtain ⟨rlo, rhi⟩ := response_norm_bounds pos lo hi x
  rw [response, e.coupling_work] at rlo rhi
  obtain ⟨glo, ghi⟩ := gram_work h y
  constructor
  · apply le_of_mul_le_mul_right (a := y ⬝ᵥ y) _ yy
    nlinarith only [rlo.trans ghi]
  · apply le_of_mul_le_mul_right (a := y ⬝ᵥ y) _ yy
    nlinarith only [glo.trans rhi]

/-- The upper Gram bound controls the current-to-potential action at a positive
eigenpair, including the case where the potential component vanishes. -/
theorem positive_quadratics (h : Bounds H F a b c d) (hc : 0 < c) (hd : 0 ≤ d)
    (e : Eigenpair H F μ x y) (hp : 0 < μ) : a ≤ μ ∧ μ ^ 2 - b * μ ≤ d := by
  have xx := normSq_pos (e.current_ne_zero h hc)
  obtain ⟨hlo, hhi⟩ := current_work h x
  rw [e.energy] at hlo hhi
  have coupling : μ ^ 2 * (y ⬝ᵥ y) ≤ d * (x ⬝ᵥ x) := by
    by_cases hy : y = 0
    · simpa only [hy, dotProduct_zero, mul_zero] using mul_nonneg hd xx.le
    · have cs : (x ⬝ᵥ (Fᵀ *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ x) * ((Fᵀ *ᵥ y) ⬝ᵥ (Fᵀ *ᵥ y)) := by
        simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (Fᵀ *ᵥ y)
      rw [e.coupling_work] at cs
      have bound := cs.trans (mul_le_mul_of_nonneg_left (gram_work h y).2 xx.le)
      apply le_of_mul_le_mul_right (a := y ⬝ᵥ y) _ (normSq_pos hy)
      nlinarith only [bound]
  constructor
  · apply le_of_mul_le_mul_right (a := x ⬝ᵥ x) _ xx
    exact hlo.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (normSq_nonneg y)) hp.le)
  · apply le_of_mul_le_mul_right (a := x ⬝ᵥ x) _ xx
    nlinarith only [coupling, mul_le_mul_of_nonneg_left hhi hp.le]

/-- Sharp root intervals for every real spectral value of the block matrix. The explicit
`0 ≤ d` also covers an empty potential space, where the two Gram inequalities are vacuous. -/
theorem spectrum_enclosure (h : Bounds H F a b c d) (ha : 0 < a) (hc : 0 < c) (hd : 0 ≤ d)
    (hμ : μ ∈ spectrum ℝ (saddle H F)) :
    μ ∈ Set.Icc ((a - Real.sqrt (a ^ 2 + 4 * d)) / 2) ((b - Real.sqrt (b ^ 2 + 4 * c)) / 2) ∪
      Set.Icc a ((b + Real.sqrt (b ^ 2 + 4 * d)) / 2) := by
  obtain ⟨x, y, e⟩ := mem_spectrum_iff_eigenpair.mp hμ
  have hne : μ ≠ 0 := fun hz => zero_not_mem_spectrum h ha hc (hz ▸ hμ)
  rcases lt_or_gt_of_ne hne with hn | hp
  · obtain ⟨upper, lower⟩ := negative_quadratics h ha hc e hn
    have xx := normSq_pos (e.current_ne_zero h hc)
    obtain ⟨clo, chi⟩ := current_work h x
    have hab := le_of_mul_le_mul_right (clo.trans chi) xx
    have left := Real.le_sqrt_of_sq_le (show (a - 2 * μ) ^ 2 ≤ a ^ 2 + 4 * d by
      nlinarith only [upper])
    have right : Real.sqrt (b ^ 2 + 4 * c) ≤ b - 2 * μ := by
      exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith only [lower]⟩
    exact Or.inl ⟨by linarith, by linarith⟩
  · obtain ⟨lower, upper⟩ := positive_quadratics h hc hd e hp
    have right := Real.le_sqrt_of_sq_le (show (2 * μ - b) ^ 2 ≤ b ^ 2 + 4 * d by
      nlinarith only [upper])
    exact Or.inr ⟨lower, by linarith⟩

omit [Fintype Q] in
/-- On a nonempty potential quotient, the lower Gram bound itself implies `0 < d`. -/
theorem Bounds.gram_upper_pos [Nonempty Q] (h : Bounds H F a b c d) (hc : 0 < c) : 0 < d := by
  have diag := (Matrix.le_iff.mp (h.gramLower.trans h.gramUpper)).diag_nonneg
    (i := Classical.arbitrary Q)
  exact hc.trans_le (by simpa using diag)

/-- With nonempty constraints the four Loewner bounds and the two strictly positive
lower constants suffice. -/
theorem spectrum_enclosure_of_nonempty [Nonempty Q] (h : Bounds H F a b c d)
    (ha : 0 < a) (hc : 0 < c) (hμ : μ ∈ spectrum ℝ (saddle H F)) :
    μ ∈ Set.Icc ((a - Real.sqrt (a ^ 2 + 4 * d)) / 2) ((b - Real.sqrt (b ^ 2 + 4 * c)) / 2) ∪
      Set.Icc a ((b + Real.sqrt (b ^ 2 + 4 * d)) / 2) :=
  spectrum_enclosure h ha hc (h.gram_upper_pos hc).le hμ

/-- Common lower magnitude of the two intervals, with the negative endpoint rationalized. -/
noncomputable def gap (a b c : ℝ) : ℝ :=
  min a (2 * c / (Real.sqrt (b ^ 2 + 4 * c) + b))

private theorem denominator_pos (b : ℝ) {c : ℝ} (hc : 0 < c) :
    0 < Real.sqrt (b ^ 2 + 4 * c) + b := by
  have strict : |b| < Real.sqrt (b ^ 2 + 4 * c) :=
    (Real.lt_sqrt (abs_nonneg b)).mpr (by rw [sq_abs]; linarith)
  linarith only [neg_le_abs b, strict]

theorem rationalized_endpoint (b : ℝ) {c : ℝ} (hc : 0 < c) :
    (Real.sqrt (b ^ 2 + 4 * c) - b) / 2 = 2 * c / (Real.sqrt (b ^ 2 + 4 * c) + b) := by
  apply (eq_div_iff (denominator_pos b hc).ne').mpr
  nlinarith only [Real.sq_sqrt (show 0 ≤ b ^ 2 + 4 * c by positivity)]

theorem gap_pos (b : ℝ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) : 0 < gap a b c :=
  lt_min ha (div_pos (by positivity) (denominator_pos b hc))

theorem gap_le_abs (h : Bounds H F a b c d) (ha : 0 < a) (hc : 0 < c) (hd : 0 ≤ d)
    (hμ : μ ∈ spectrum ℝ (saddle H F)) : gap a b c ≤ |μ| := by
  rcases spectrum_enclosure h ha hc hd hμ with neg | pos
  · apply (min_le_right _ _).trans
    rw [← rationalized_endpoint b hc]
    exact (show (Real.sqrt (b ^ 2 + 4 * c) - b) / 2 ≤ -μ by linarith only [neg.2]).trans
      (neg_le_abs μ)
  · exact (min_le_left _ _).trans (pos.1.trans (le_abs_self μ))

section Normalized

private theorem golden_quadratic_iff (μ : ℝ) :
    μ ^ 2 - μ - 1 = 0 ↔ μ = (1 - Real.sqrt 5) / 2 ∨ μ = (1 + Real.sqrt 5) / 2 := by
  have d := Real.sq_sqrt (show 0 ≤ (5 : ℝ) by norm_num)
  constructor
  · intro h
    have prod : (2 * μ - 1 + Real.sqrt 5) * (2 * μ - 1 - Real.sqrt 5) = 0 := by
      nlinarith only [h, d]
    rcases mul_eq_zero.mp prod with h₁ | h₂
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> nlinarith only [d]

omit [DecidableEq Q] in
private theorem normalized_response (F : Matrix Q J ℝ) {μ : ℝ} (hroot : μ ^ 2 - μ - 1 = 0)
    {x : J → ℝ} {y : Q → ℝ} (law : (1 : Matrix J J ℝ) *ᵥ x - Fᵀ *ᵥ y = μ • x) :
    x = (-μ) • (Fᵀ *ᵥ y) := by
  have shifted : (1 - μ) • x = Fᵀ *ᵥ y := by
    rw [sub_smul, one_smul, ← law, one_mulVec, sub_sub_cancel]
  rw [← shifted, smul_smul, show -μ * (1 - μ) = 1 by nlinarith only [hroot], one_smul]

omit [DecidableEq Q] in
private theorem normalized_top (F : Matrix Q J ℝ) {μ : ℝ} (hroot : μ ^ 2 - μ - 1 = 0)
    (y : Q → ℝ) :
    (1 : Matrix J J ℝ) *ᵥ ((-μ) • (Fᵀ *ᵥ y)) - Fᵀ *ᵥ y = μ • ((-μ) • (Fᵀ *ᵥ y)) := by
  rw [one_mulVec, smul_smul, show μ * -μ = -μ - 1 by nlinarith only [hroot], sub_smul, one_smul]

omit [DecidableEq J] in
private theorem normalized_bottom (hF : F * Fᵀ = 1) (μ : ℝ) (y : Q → ℝ) :
    -(F *ᵥ ((-μ) • (Fᵀ *ᵥ y))) = μ • y := by
  rw [mulVec_smul, mulVec_mulVec, hF, one_mulVec, neg_smul, neg_neg]

/-- With exact blocks, the eigenvectors at one are the charge-free currents with zero
potential. Each golden-root eigenvector is determined by its nonzero potential. -/
theorem normalized_eigenpair_iff (hF : F * Fᵀ = 1) :
    Eigenpair (1 : Matrix J J ℝ) F μ x y ↔
      (μ = 1 ∧ x ≠ 0 ∧ F *ᵥ x = 0 ∧ y = 0) ∨
      (μ ^ 2 - μ - 1 = 0 ∧ y ≠ 0 ∧ x = (-μ) • (Fᵀ *ᵥ y)) := by
  constructor
  · intro e
    by_cases hy : y = 0
    · have hx := e.nonzero.resolve_right (not_ne_iff.mpr hy)
      have top : x = μ • x := by simpa only [one_mulVec, hy, mulVec_zero, sub_zero] using e.current
      have fixed : (1 - μ) • x = 0 := by rw [sub_smul, one_smul, ← top, sub_self]
      have hμ := (smul_eq_zero.mp fixed).resolve_right hx
      exact Or.inl ⟨by linarith, hx, by simpa [hy] using e.potential, hy⟩
    · have top : (1 - μ) • x = Fᵀ *ᵥ y := by
        rw [sub_smul, one_smul, ← e.current, one_mulVec, sub_sub_cancel]
      have projected := congrArg (fun v => F *ᵥ v) top
      have bottom : F *ᵥ x = (-μ) • y := by
        rw [neg_smul]
        exact neg_eq_iff_eq_neg.mp e.potential
      simp only [mulVec_smul, bottom, smul_smul, mulVec_mulVec, hF, one_mulVec] at projected
      have ker : ((1 - μ) * -μ - 1) • y = 0 := by rw [sub_smul, projected, one_smul, sub_self]
      have root : μ ^ 2 - μ - 1 = 0 := by
        nlinarith only [(smul_eq_zero.mp ker).resolve_right hy]
      exact Or.inr ⟨root, hy, normalized_response F root e.current⟩
  · rintro (⟨rfl, hx, hker, rfl⟩ | ⟨root, hy, rfl⟩)
    · exact ⟨Or.inl hx, by simp, by simp [hker]⟩
    · exact ⟨Or.inr hy, normalized_top F root y, normalized_bottom hF μ y⟩

/-- Exact characterization for any finite coordinate spaces. The value one occurs
precisely when the charge-free current kernel is nontrivial. Both golden roots occur
precisely when the potential quotient is nonempty. -/
theorem normalized_spectrum (hF : F * Fᵀ = 1) :
    μ ∈ spectrum ℝ (saddle (1 : Matrix J J ℝ) F) ↔
      (μ = 1 ∧ ∃ x : J → ℝ, x ≠ 0 ∧ F *ᵥ x = 0) ∨
      ((μ = (1 - Real.sqrt 5) / 2 ∨ μ = (1 + Real.sqrt 5) / 2) ∧ Nonempty Q) := by
  rw [mem_spectrum_iff_eigenpair]
  constructor
  · rintro ⟨x, y, e⟩
    rcases (normalized_eigenpair_iff hF).mp e with ⟨hμ, hx, hker, _⟩ | ⟨root, hy, _⟩
    · exact Or.inl ⟨hμ, x, hx, hker⟩
    · obtain ⟨i, _⟩ := Function.ne_iff.mp hy
      exact Or.inr ⟨(golden_quadratic_iff μ).mp root, ⟨i⟩⟩
  · rintro (⟨rfl, x, hx, hker⟩ | ⟨root, ⟨i⟩⟩)
    · exact ⟨x, 0, (normalized_eigenpair_iff hF).mpr (Or.inl ⟨rfl, hx, hker, rfl⟩)⟩
    · let y : Q → ℝ := Pi.single i 1
      have hy : y ≠ 0 := by intro hz; simpa [y] using congrFun hz i
      exact ⟨(-μ) • (Fᵀ *ᵥ y), y, (normalized_eigenpair_iff hF).mpr
        (Or.inr ⟨(golden_quadratic_iff μ).mpr root, hy, rfl⟩)⟩

private theorem root_coordinates (hF : F * Fᵀ = 1) (root : μ ^ 2 - μ - 1 = 0)
    (z : J ⊕ Q → ℝ) : z ∈ Module.End.eigenspace (saddle (1 : Matrix J J ℝ) F).toLin' μ ↔
      z ∘ Sum.inl = (-μ) • (Fᵀ *ᵥ (z ∘ Sum.inr)) := by
  rw [mem_eigenspace_blocks]
  constructor
  · intro h
    exact normalized_response F root h.1
  · intro hx
    rw [hx]
    exact ⟨normalized_top F root _, normalized_bottom hF _ _⟩

private theorem one_coordinates (hF : F * Fᵀ = 1) (z : J ⊕ Q → ℝ) :
    z ∈ Module.End.eigenspace (saddle (1 : Matrix J J ℝ) F).toLin' 1 ↔
      F *ᵥ (z ∘ Sum.inl) = 0 ∧ z ∘ Sum.inr = 0 := by
  rw [mem_eigenspace_blocks]
  constructor
  · rintro ⟨ht, hb⟩
    have ft : Fᵀ *ᵥ (z ∘ Sum.inr) = 0 := by simpa only [one_mulVec, one_smul, sub_eq_self] using ht
    have hy : z ∘ Sum.inr = 0 := by
      calc
        z ∘ Sum.inr = F *ᵥ (Fᵀ *ᵥ (z ∘ Sum.inr)) := by rw [mulVec_mulVec, hF, one_mulVec]
        _ = 0 := by rw [ft, mulVec_zero]
    exact ⟨by simpa [hy] using hb, hy⟩
  · rintro ⟨hx, hy⟩
    simp [hx, hy]

/-- The geometric multiplicity of each golden root is the quotient dimension,
including dimension zero. Projection onto the potential coordinate is a bijection. -/
theorem normalized_root_finrank (hF : F * Fᵀ = 1)
    (hμ : μ = (1 - Real.sqrt 5) / 2 ∨ μ = (1 + Real.sqrt 5) / 2) :
    Module.finrank ℝ (Module.End.eigenspace (saddle (1 : Matrix J J ℝ) F).toLin' μ) = Fintype.card Q := by
  let E := Module.End.eigenspace (saddle (1 : Matrix J J ℝ) F).toLin' μ
  let proj : E →ₗ[ℝ] (Q → ℝ) :=
    { toFun := fun z => z.1 ∘ Sum.inr
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have coord := root_coordinates hF ((golden_quadratic_iff μ).mpr hμ)
  have inj : Function.Injective proj := by
    intro z w heq
    have hp : z.1 ∘ Sum.inr = w.1 ∘ Sum.inr := heq
    have hz := (coord z.1).mp z.2
    rw [hp, ← (coord w.1).mp w.2] at hz
    apply Subtype.ext
    funext i
    cases i with
    | inl j => exact congrFun hz j
    | inr j => exact congrFun hp j
  have surj : Function.Surjective proj := fun y =>
    ⟨⟨Sum.elim ((-μ) • (Fᵀ *ᵥ y)) y, (coord _).mpr rfl⟩, rfl⟩
  simpa only [Module.finrank_pi] using (LinearEquiv.ofBijective proj ⟨inj, surj⟩).finrank_eq

/-- The geometric multiplicity at one is the number of current coordinates minus
the quotient dimension. Projection onto the current identifies this eigenspace with
the divergence kernel, and the transpose is a right inverse of the divergence. -/
theorem normalized_one_finrank (hF : F * Fᵀ = 1) :
    Module.finrank ℝ (Module.End.eigenspace (saddle (1 : Matrix J J ℝ) F).toLin' 1) =
      Fintype.card J - Fintype.card Q := by
  let E := Module.End.eigenspace (saddle (1 : Matrix J J ℝ) F).toLin' 1
  let proj : E →ₗ[ℝ] LinearMap.ker F.mulVecLin :=
    { toFun := fun z => ⟨z.1 ∘ Sum.inl, ((one_coordinates hF z.1).mp z.2).1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective proj := by
    intro z w heq
    have hx : z.1 ∘ Sum.inl = w.1 ∘ Sum.inl := congrArg Subtype.val heq
    have hy := ((one_coordinates hF z.1).mp z.2).2.trans ((one_coordinates hF w.1).mp w.2).2.symm
    apply Subtype.ext
    funext i
    cases i with
    | inl j => exact congrFun hx j
    | inr j => exact congrFun hy j
  have surj : Function.Surjective proj := fun k =>
    ⟨⟨Sum.elim k.1 0, (one_coordinates hF _).mpr ⟨k.2, rfl⟩⟩, rfl⟩
  have full : LinearMap.range F.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr
    (fun y => ⟨Fᵀ *ᵥ y, by rw [mulVecLin_apply, mulVec_mulVec, hF, one_mulVec]⟩)
  have rank := F.mulVecLin.finrank_range_add_finrank_ker
  rw [full, finrank_top, Module.finrank_pi, Module.finrank_pi] at rank
  rw [(LinearEquiv.ofBijective proj ⟨inj, surj⟩).finrank_eq]
  omega

/-- The normalized matrix annihilates the cubic residual polynomial
`(t-1)(t²-t-1)`, whose constant coefficient is one. -/
theorem normalized_annihilator (hF : F * Fᵀ = 1) :
    let K := saddle (1 : Matrix J J ℝ) F
    (K - 1) * (K ^ 2 - K - 1) = 0 := by
  have ident : (1 : Matrix (J ⊕ Q) (J ⊕ Q) ℝ) =
      fromBlocks (1 : Matrix J J ℝ) 0 0 (1 : Matrix Q Q ℝ) := fromBlocks_one.symm
  dsimp only
  simp only [saddle, sq, ident, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, fromBlocks_multiply]
  simp [hF, Matrix.mul_add, ← Matrix.mul_assoc]

end Normalized

section Scalar

/-- A single active current and a single gauged potential coordinate. -/
abbrev ScalarBlock := Matrix (Fin 1) (Fin 1) ℝ

private theorem scalar_spectrum {h f μ x y : ℝ} (hn : x ≠ 0 ∨ y ≠ 0)
    (top : h * x - f * y = μ * x) (bottom : -(f * x) = μ * y) :
    μ ∈ spectrum ℝ (saddle (h • (1 : ScalarBlock)) (f • (1 : ScalarBlock))) := by
  apply mem_spectrum_iff_eigenpair.mpr
  refine ⟨fun _ => x, fun _ => y, ?_, ?_, ?_⟩
  · exact hn.imp (fun hx eq => hx (congrFun eq 0)) (fun hy eq => hy (congrFun eq 0))
  · ext i
    simpa [smul_mulVec, smul_eq_mul] using top
  · ext i
    simpa [smul_mulVec, smul_eq_mul] using bottom

/-- The two scalar spectral branches can be prescribed as reciprocal opposites. -/
theorem active_scalar_roots {t : ℝ} (ht : t ≠ 0) :
    -t⁻¹ ∈ spectrum ℝ (saddle ((t - t⁻¹) • (1 : ScalarBlock)) (1 : ScalarBlock)) ∧
      t ∈ spectrum ℝ (saddle ((t - t⁻¹) • (1 : ScalarBlock)) (1 : ScalarBlock)) := by
  have negative := scalar_spectrum (h := t - t⁻¹) (f := 1) (μ := -t⁻¹) (x := 1) (y := t)
    (Or.inl one_ne_zero) (by ring) (by simp [ht])
  have positive := scalar_spectrum (h := t - t⁻¹) (f := 1) (μ := t) (x := 1) (y := -t⁻¹)
    (Or.inl one_ne_zero) (by ring) (by simp [ht])
  simpa only [one_smul] using And.intro negative positive

/-- For the same motional coefficient `√δ`, a unit Stokes response adds precisely `δ I`
to the current block. The unit incidence allows an exact potential to cancel every
motional voltage and hence every reduced Joule loss on this channel. -/
theorem active_scalar_cancellation {δ : ℝ} (hδ : 0 ≤ δ) :
    let M := Real.sqrt δ • (1 : ScalarBlock)
    (1 : ScalarBlock) + M * 1 * Mᵀ = (1 + δ) • 1 ∧
      ∀ v : Fin 1 → ℝ, M *ᵥ v + (1 : ScalarBlock)ᵀ *ᵥ (-(Real.sqrt δ • v)) = 0 := by
  dsimp only
  constructor
  · rw [mul_one, transpose_smul, transpose_one, smul_mul_assoc, one_mul, smul_smul,
      ← sq, Real.sq_sqrt hδ, add_smul, one_smul]
  · intro v
    simp [smul_mulVec]

/-- The conductivity graph is the identity on this active channel. The actual potential
Schur block instead equals the reciprocal of the current coefficient. -/
theorem active_scalar_schur {δ : ℝ} (hδ : 0 ≤ δ) :
    (1 : ScalarBlock) * ((1 + δ) • (1 : ScalarBlock))⁻¹ * (1 : ScalarBlock)ᵀ =
      (1 + δ)⁻¹ • (1 : ScalarBlock) := by
  rw [one_mul, transpose_one, mul_one]
  apply Matrix.inv_eq_left_inv
  rw [smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- Even with unit constitutive resistance and exact unit graph inverse, a single active
channel has unbounded positive eigenvalues and negative magnitudes below every proposed
gap. The coupling strength can simultaneously exceed any prescribed threshold. -/
theorem active_graph_counterexample (g D : ℝ) (hg : 0 < g) :
    ∃ δ μ ν : ℝ, 0 < δ ∧ D < δ ∧
      μ ∈ spectrum ℝ (saddle ((1 + δ) • (1 : ScalarBlock)) (1 : ScalarBlock)) ∧
      ν ∈ spectrum ℝ (saddle ((1 + δ) • (1 : ScalarBlock)) (1 : ScalarBlock)) ∧
      μ < 0 ∧ |μ| < g ∧ D < ν := by
  obtain ⟨t, ht⟩ := exists_gt (max (max (D + 2) g⁻¹) 2)
  have hD : D + 2 < t := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt ht
  have hG : g⁻¹ < t := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt ht
  have hT : 2 < t := (le_max_right _ _).trans_lt ht
  have ht0 : 0 < t := by linarith only [hT]
  have hi1 : t⁻¹ < 1 := (inv_lt_one₀ ht0).mpr (by linarith only [hT])
  have hig : t⁻¹ < g := by
    simpa using inv_lt_inv₀ ht0 (inv_pos.mpr hg) |>.mpr hG
  let δ := t - t⁻¹ - 1
  have ident : 1 + δ = t - t⁻¹ := by dsimp [δ]; ring
  obtain ⟨neg, pos⟩ := active_scalar_roots ht0.ne'
  rw [← ident] at neg pos
  refine ⟨δ, -t⁻¹, t, ?_, ?_, neg, pos, neg_neg_of_pos (inv_pos.mpr ht0), ?_, by linarith⟩
  · dsimp [δ]
    linarith only [hT, hi1]
  · dsimp [δ]
    linarith only [hD, hi1]
  · simpa only [abs_neg, abs_of_pos (inv_pos.mpr ht0)] using hig

/-- An exact unit current inverse and a positive scalar potential inverse still admit
arbitrarily small negative magnitudes. Both applied blocks are SPD on one dimension. -/
theorem positive_blocks_counterexample (g : ℝ) (hg : 0 < g) :
    ∃ p μ : ℝ, 0 < p ∧ (1 : ScalarBlock).PosDef ∧ (p • (1 : ScalarBlock)).PosDef ∧
      μ ∈ spectrum ℝ (saddle (1 : ScalarBlock) (Real.sqrt p • (1 : ScalarBlock))) ∧
      μ < 0 ∧ |μ| < g := by
  let t := g / 2
  have ht : 0 < t := by dsimp [t]; positivity
  let p := t * (1 + t)
  have hp : 0 < p := mul_pos ht (by linarith)
  have sq := Real.sq_sqrt hp.le
  have eigen := scalar_spectrum (h := 1) (f := Real.sqrt p) (μ := -t) (x := t) (y := Real.sqrt p)
    (Or.inl ht.ne') (by dsimp [p] at sq; nlinarith only [sq]) (by ring)
  refine ⟨p, -t, hp, PosDef.one, PosDef.one.smul hp, by simpa only [one_smul] using eigen,
    neg_neg_of_pos ht, ?_⟩
  rw [abs_neg, abs_of_pos ht]
  dsimp [t]
  linarith

/-- On the zero-dimensional quotient even `d = -1` satisfies the Gram upper
inequality. Substituting it in the root intervals excludes the actual eigenvalue one. -/
theorem empty_quotient_counterexample :
    let F : Matrix (Fin 0) (Fin 1) ℝ := 0
    Bounds (1 : ScalarBlock) F 1 1 1 (-1) ∧
      (1 : ℝ) ∈ spectrum ℝ (saddle (1 : ScalarBlock) F) ∧
      (1 : ℝ) ∉ Set.Icc ((1 - Real.sqrt (-3)) / 2) ((1 - Real.sqrt 5) / 2) ∪
        Set.Icc 1 ((1 + Real.sqrt (-3)) / 2) := by
  dsimp only
  refine ⟨⟨by simp, by simp, (Subsingleton.elim _ _).le, (Subsingleton.elim _ _).le⟩, ?_, ?_⟩
  · apply mem_spectrum_iff_eigenpair.mpr
    exact ⟨fun _ => 1, 0, Or.inl (fun h => one_ne_zero (congrFun h 0)), by simp, by simp⟩
  · rintro (hn | hp)
    · linarith only [hn.2, Real.sqrt_nonneg 5]
    · have hh := hp.2
      rw [Real.sqrt_eq_zero_of_nonpos (by norm_num)] at hh
      norm_num at hh

end Scalar

/-- info: 'Mhd.CurrentSaddleSpectrum.spectrum_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spectrum_enclosure

/-- info: 'Mhd.CurrentSaddleSpectrum.gap_le_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gap_le_abs

/-- info: 'Mhd.CurrentSaddleSpectrum.normalized_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalized_spectrum

/-- info: 'Mhd.CurrentSaddleSpectrum.normalized_root_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalized_root_finrank

/-- info: 'Mhd.CurrentSaddleSpectrum.normalized_one_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalized_one_finrank

/-- info: 'Mhd.CurrentSaddleSpectrum.normalized_annihilator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalized_annihilator

/-- info: 'Mhd.CurrentSaddleSpectrum.active_graph_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms active_graph_counterexample

/-- info: 'Mhd.CurrentSaddleSpectrum.positive_blocks_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positive_blocks_counterexample

/-- info: 'Mhd.CurrentSaddleSpectrum.empty_quotient_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms empty_quotient_counterexample

end Mhd.CurrentSaddleSpectrum
