import Mhd.Frontiers.RankOneKypSparseChart

/-! Four affine order-three constraints suffice at fixed rotations and ratio. -/

namespace Mhd.RankOneKypSparseLift

open Matrix RankOneKypLowerCertificates ReducedPoint RankOneKypSparseChart
open RankOneKypRecoveryArcs

noncomputable section

/-- The top block and the two entries of its rank-one penalty. -/
structure Block where
  d₁ : ℝ
  off : ℝ
  d₂ : ℝ
  u : ℝ
  v : ℝ

namespace Block

variable (m : Block)

def matrix (q : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![m.d₁, m.off, 15/4 * m.u;
     m.off, m.d₂, 15/4 * m.v;
     15/4 * m.u, 15/4 * m.v, 15/4 * q]

/-- The quadratic terms in γ cancel in the determinant. -/
def passes (γ : ℝ) : Prop :=
  0 ≤ m.d₁ - γ * m.u ^ 2 ∧ 0 ≤ m.d₂ - γ * m.v ^ 2 ∧
  0 ≤ m.d₁ * m.d₂ - m.off ^ 2 -
    γ * (m.d₁ * m.v ^ 2 + m.d₂ * m.u ^ 2 - 2 * m.off * m.u * m.v)

theorem passes_iff (γ : ℝ) :
    m.passes γ ↔ 0 ≤ m.d₁ - γ * m.u ^ 2 ∧ 0 ≤ m.d₂ - γ * m.v ^ 2 ∧
      0 ≤ (m.d₁ - γ * m.u ^ 2) * (m.d₂ - γ * m.v ^ 2) - (m.off - γ * m.u * m.v) ^ 2 := by
  unfold passes
  ring_nf

private theorem matrix_iff (q : ℝ) :
    (m.matrix q).PosSemidef ↔ ∀ x y z : ℝ,
      0 ≤ m.d₁ * x ^ 2 + 2 * m.off * x * y + m.d₂ * y ^ 2 +
        15 / 4 * (2 * (m.u * x + m.v * y) * z + q * z ^ 2) := by
  constructor
  · intro h x y z
    have hv := h.dotProduct_mulVec_nonneg ![x, y, z]
    simp [matrix, star_trivial, dotProduct, mulVec, Fin.sum_univ_three, cons_val_two] at hv
    linarith only [hv]
  · intro h
    apply PosSemidef.of_dotProduct_mulVec_nonneg
    · apply isHermitian_iff_isSymm.mpr
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro v
      simp [matrix, star_trivial, dotProduct, mulVec, Fin.sum_univ_three, cons_val_two]
      linarith only [h (v 0) (v 1) (v 2)]

/-- Complete the square only in the scale coordinate. Either physical pivot may vanish. -/
theorem matrix_psd_iff {q : ℝ} (hq : 0 < q) :
    (m.matrix q).PosSemidef ↔ m.passes (15 / 4 / q) := by
  rw [matrix_iff, passes_iff, block_iff]
  constructor
  · intro h x y
    have hv := h x y (-(m.u * x + m.v * y) / q)
    field_simp at hv ⊢
    linarith only [hv]
  · intro h x y z
    have hv := h x y
    field_simp at hv
    apply nonneg_of_mul_nonneg_right _ hq
    linarith only [hv, sq_nonneg (m.u * x + m.v * y + q * z)]

theorem mono {q q' : ℝ} (h : (m.matrix q).PosSemidef) (hle : q ≤ q') :
    (m.matrix q').PosSemidef := by
  rw [matrix_iff] at h ⊢
  intro x y z
  linarith only [h x y z, mul_le_mul_of_nonneg_right hle (sq_nonneg z)]

end Block

/-- Frequency-scaled retained entries, in physical order (12,13,24,34). -/
structure ScaledStorage where
  X : ℝ
  Z : ℝ
  V : ℝ
  T : ℝ

namespace ScaledStorage

variable (s : ScaledStorage)

def block14 (a b r : ℝ) : Block :=
  ⟨4 * r * (s.Z - a * s.X) - 1, 2 * r * (b * s.Z - a * s.V + s.T),
    4 * r * b * s.T + 7 / 5, s.Z, s.T⟩

def block23 (a b r : ℝ) : Block :=
  ⟨4 * r * a * s.X - 1, 2 * r * (a * s.Z - b * s.V - s.X),
    -4 * r * (s.Z + b * s.T) + 7 / 5, s.V, s.T⟩

def tests (a b r γ : ℝ) : Prop :=
  (s.block14 a b r).passes γ ∧ (s.block23 a b r).passes γ

def lifted (a b r q : ℝ) : Prop :=
  ((s.block14 a b r).matrix q).PosSemidef ∧ ((s.block23 a b r).matrix q).PosSemidef

def decode (a b W ρ : ℝ) : ReducedPoint :=
  ⟨s.X / W, s.Z / W, s.V / W, s.T / W, W * a, W * b, W, ρ⟩

def encode (p : ReducedPoint) : ScaledStorage :=
  ⟨p.W * p.x, p.W * p.z, p.W * p.w, p.W * p.y⟩

variable {s} {a b r q W ρ : ℝ}

/-- The tests on (1,0,-8/15) and (1,0,0) cancel X and Z before any division. -/
theorem lifted.scale_lower (h : s.lifted a b 1 q) : 15 / 8 ≤ q := by
  have h₁ := (Block.matrix_iff _ _).mp h.1 1 0 (-8 / 15)
  have h₂ := (Block.matrix_iff _ _).mp h.2 1 0 0
  dsimp [block14, block23] at h₁ h₂
  linarith only [h₁, h₂]

theorem lifted.mono {q' : ℝ} (h : s.lifted a b r q) (hle : q ≤ q') :
    s.lifted a b r q' :=
  ⟨Block.mono _ h.1 hle, Block.mono _ h.2 hle⟩

theorem lifted_iff_tests (hq : 0 < q) :
    s.lifted a b r q ↔ s.tests a b r (15 / 4 / q) := by
  simp only [lifted, tests, Block.matrix_psd_iff _ hq]

theorem tests_iff_endpoint (hW : 0 < W) :
    s.tests a b r (15 / 4 / W ^ 2) ↔ Endpoint (s.decode a b W ρ) r := by
  let p := s.decode a b W ρ
  let m := s.block14 a b r
  let n := s.block23 a b r
  let γ := 15 / 4 / W ^ 2
  have entries :
      m.d₁ - γ * m.u ^ 2 = p.p1 r ∧ m.d₂ - γ * m.v ^ 2 = p.p4 r ∧
      m.off - γ * m.u * m.v = p.p14 r ∧ n.d₁ - γ * n.u ^ 2 = p.p2 r ∧
      n.d₂ - γ * n.v ^ 2 = p.p3 r ∧ n.off - γ * n.u * n.v = p.p23 r := by
    dsimp [m, n, γ, p, block14, block23, decode, p1, p2, p3, p4, p14, p23]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp
  obtain ⟨h₁, h₄, h₁₄, h₂, h₃, h₂₃⟩ := entries
  change (m.passes γ ∧ n.passes γ) ↔ Endpoint p r
  rw [Block.passes_iff, Block.passes_iff, h₁, h₄, h₁₄, h₂, h₃, h₂₃]
  constructor
  · rintro ⟨⟨d₁, d₄, d₁₄⟩, d₂, d₃, d₂₃⟩
    exact ⟨⟨d₁, d₂, d₃, d₄⟩, d₁₄, d₂₃⟩
  · rintro ⟨⟨d₁, d₂, d₃, d₄⟩, d₁₄, d₂₃⟩
    exact ⟨⟨d₁, d₄, d₁₄⟩, d₂, d₃, d₂₃⟩

theorem lifted_iff_endpoint (hW : 0 < W) :
    s.lifted a b r (W ^ 2) ↔ Endpoint (s.decode a b W ρ) r :=
  (lifted_iff_tests (by positivity)).trans (tests_iff_endpoint hW)

theorem lifted_encode {p : ReducedPoint} (hW : 0 < p.W) (ha : p.A = p.W * a)
    (hb : p.B = p.W * b) (h : Endpoint p r) : (encode p).lifted a b r (p.W ^ 2) := by
  have he : (encode p).decode a b p.W p.ρ = p := by
    simp [encode, decode, hW.ne', ← ha, ← hb]
  exact (lifted_iff_endpoint (ρ := p.ρ) hW).mpr (he.symm ▸ h)

def mix (s t : ScaledStorage) (θ : ℝ) : ScaledStorage :=
  ⟨(1 - θ) * s.X + θ * t.X, (1 - θ) * s.Z + θ * t.Z,
   (1 - θ) * s.V + θ * t.V, (1 - θ) * s.T + θ * t.T⟩

/-- Both matrices are affine in the four scaled entries and q at fixed a,b,r. -/
theorem lifted.mix {t : ScaledStorage} {q' θ : ℝ}
    (h : s.lifted a b r q) (h' : t.lifted a b r q') (hl : 0 ≤ θ) (hu : θ ≤ 1) :
    (s.mix t θ).lifted a b r ((1 - θ) * q + θ * q') := by
  constructor
  · convert (h.1.smul (sub_nonneg.mpr hu)).add (h'.1.smul hl) using 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Block.matrix, block14, ScaledStorage.mix, cons_val_two] <;> ring
  · convert (h.2.smul (sub_nonneg.mpr hu)).add (h'.2.smul hl) using 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Block.matrix, block23, ScaledStorage.mix, cons_val_two] <;> ring

end ScaledStorage

/-- Neither a storage LMI nor a scale guard is assumed. -/
structure Feasible (s : ScaledStorage) (a b ρ q : ℝ) : Prop where
  lower : 1 ≤ ρ
  upper : ρ < 7 / 5
  first : s.lifted a b 1 q
  second : s.lifted a b ρ q

variable {s : ScaledStorage} {a b W ρ q : ℝ}

theorem Feasible.scale_pos (h : Feasible s a b ρ q) : 0 < q :=
  lt_of_lt_of_le (by norm_num) h.first.scale_lower

theorem Feasible.mono {q' : ℝ} (h : Feasible s a b ρ q) (hle : q ≤ q') :
    Feasible s a b ρ q' :=
  ⟨h.lower, h.upper, h.first.mono hle, h.second.mono hle⟩

theorem Feasible.mix {t : ScaledStorage} {q' θ : ℝ}
    (h : Feasible s a b ρ q) (h' : Feasible t a b ρ q') (hl : 0 ≤ θ) (hu : θ ≤ 1) :
    Feasible (s.mix t θ) a b ρ ((1 - θ) * q + θ * q') :=
  ⟨h.lower, h.upper, h.first.mix h'.first hl hu, h.second.mix h'.second hl hu⟩

theorem Feasible.terminal (h : Feasible s a b ρ (W ^ 2)) (hW : 0 < W) :
    TerminalFeasible (storage (s.decode a b W ρ)) a b W ρ := by
  have h₁ := (ScaledStorage.lifted_iff_endpoint (ρ := ρ) hW).mp h.first
  have hρ := (ScaledStorage.lifted_iff_endpoint (ρ := ρ) hW).mp h.second
  simpa [ScaledStorage.decode, hW.ne'] using
    terminal_of_endpoints (p := s.decode a b W ρ) hW h.lower h.upper h₁ hρ

theorem Feasible.reconstruct (h : Feasible s a b ρ q) :
    TerminalFeasible (storage (s.decode a b (Real.sqrt q) ρ)) a b (Real.sqrt q) ρ :=
  Feasible.terminal (by rwa [Real.sq_sqrt h.scale_pos.le]) (Real.sqrt_pos.mpr h.scale_pos)

/-- The common residual budget for lifted dual certificates. -/
theorem Feasible.norm_bound (h : Feasible s a b ρ q) :
    s.X ^ 2 + s.Z ^ 2 + s.V ^ 2 + s.T ^ 2 ≤ 16 / 75 * q := by
  have hW := Real.sqrt_pos.mpr h.scale_pos
  have h₁ := h.first
  rw [← Real.sq_sqrt h.scale_pos.le] at h₁
  have hf := ((ScaledStorage.lifted_iff_endpoint (ρ := ρ) hW).mp h₁).norm_bound
  dsimp [normSq, ScaledStorage.decode] at hf
  field_simp at hf
  rw [Real.sq_sqrt h.scale_pos.le] at hf
  linarith only [hf]

theorem lift_outer {p : ReducedPoint} (h : RankOneKypTailBounds.OuterFeasible p)
    (ha : p.A = p.W * a) (hb : p.B = p.W * b) :
    Feasible (ScaledStorage.encode p) a b p.ρ (p.W ^ 2) :=
  ⟨h.rho_one_le, h.rho_lt,
    ScaledStorage.lifted_encode h.W_pos ha hb ⟨h.diag_one, h.det14_one, h.det23_one⟩,
    ScaledStorage.lifted_encode h.W_pos ha hb ⟨h.diag_rho, h.det14_rho, h.det23_rho⟩⟩

theorem lift_terminal {U : Matrix (Fin 4) (Fin 4) ℝ} (h : TerminalFeasible U a b W ρ) :
    Feasible (ScaledStorage.encode (ofStorage U a b W ρ)) a b ρ (W ^ 2) :=
  lift_outer (RankOneKypOuterProjection.outer_of_terminal h) rfl rfl

/-- Equality of the two existence problems at the same squared frequency. -/
theorem feasible_iff_terminal :
    (∃ s, Feasible s a b ρ q) ↔ ∃ U W, TerminalFeasible U a b W ρ ∧ W ^ 2 = q := by
  constructor
  · rintro ⟨s, h⟩
    exact ⟨_, _, h.reconstruct, Real.sq_sqrt h.scale_pos.le⟩
  · rintro ⟨U, W, h, rfl⟩
    exact ⟨_, lift_terminal h⟩

end
end Mhd.RankOneKypSparseLift
