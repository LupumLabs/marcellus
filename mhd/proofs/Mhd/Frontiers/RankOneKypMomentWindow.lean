import Mhd.Frontiers.RankOneKypMomentSurvivors
import Mhd.Frontiers.RankOneKypCompetitor
import Mhd.Frontiers.RankOneKypMomentSplit

/-! Send a passing physical window to a single moment functional. -/

namespace Mhd.RankOneKypMomentRigidity

open Matrix Survivors RankOneKypCollisionBase RankOneKypRotation RankOneKypSparseLift
open RankOneKypCompetitor RankOneKypCostSaturation
open scoped RealInnerProductSpace MatrixOrder

noncomputable section

/-- The two lifts use different final coordinates. -/
private theorem normalize (m : Block) {q : ℝ} (h : (m.matrix q).PosSemidef) :
    (block m.d₁ m.off m.d₂ m.u m.v (4 * q / 15)).PosSemidef := by
  let D : Pencil ℝ := diagonal ![1, 1, 4 / 15]
  have he : block m.d₁ m.off m.d₂ m.u m.v (4 * q / 15) = D * m.matrix q * Dᴴ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, block, Block.matrix, diagonal_apply, mul_apply, cons_val_two] <;> ring
  rw [he]
  exact h.mul_mul_conjTranspose_same D

/-- Both speeds use the same seven coordinates. The ellipsoid cutoff
becomes an expectation only after this point-mass embedding. -/
theorem window_nine {f : Fiber} {ρ q t : ℝ} (hf : f.Valid) (hρ : 0 < ρ)
    (hq : 0 < q) (ht : f.V / f.Z = t) (hp : f.passes ρ q) :
    ∃ X H K : ℝ,
      let p : Point ℝ := ⟨X, f.Y, f.Z, f.P, f.B, H, K⟩
      (pointMass p).Nine (4*q/15) ρ t ∧
        (Remote f q ↔ RankOneKypMovingInverse.cutoff ≤ (pointMass p).tau (4*q/15) t) := by
  have hz : 0 < f.Z := hf.chart.z
  have hv := (div_eq_iff hz.ne').mp ht
  obtain ⟨H, K, X, h, h₁, h₂⟩ := (Fiber.passes_iff hf hρ hq).mp hp
  let p : Point ℝ := ⟨X, f.Y, f.Z, f.P, f.B, H, K⟩
  let s := pointMass p
  have hg := h.first
  have hg' := h.second
  dsimp only [Slice.linear, Slice.constant, Slice.slope, Slice.det, Fiber.slice] at hg hg'
  rw [hv] at hg hg'
  have pencils (r : ℝ) (hr : (f.slice H K).lifted f.Y r q) :
      (s.L14 (4*q/15) r).PosSemidef ∧ (s.L23 (4*q/15) r t).PosSemidef := by
    have h₀ := normalize _ hr.2
    dsimp only [Slice.block23, Fiber.slice] at h₀
    rw [hv] at h₀
    simp only [s, pointMass, Moments.L14, Moments.L23, smul_eq_mul, mul_one]
    exact ⟨normalize _ hr.1, h₀⟩
  obtain ⟨l,r⟩ := pencils 1 h₁
  obtain ⟨u,v⟩ := pencils ρ h₂
  have hy : 0 ≤ p.Y := hf.pos.le
  refine ⟨X, H, K, ⟨⟨tensor_psd l l, tensor_psd l r, tensor_psd r r⟩,
    tensor_psd u u, tensor_psd v v, weighted_psd l hy, weighted_psd r hy,
    weighted_psd u hy, weighted_psd v hy, ?_, ?_⟩, ?_⟩
  · apply le_of_eq
    apply mul_left_cancel₀ hz.ne'
    simp only [Moments.g₁, pointMass, Real.inner_apply, smul_eq_mul]
    linarith only [hg]
  · apply ge_of_eq
    apply mul_left_cancel₀ hz.ne'
    simp only [Moments.g₂, pointMass, Real.inner_apply, smul_eq_mul]
    linarith only [hg']
  · simp only [Remote, Moments.tau, pointMass, Real.inner_apply, hv]
    rw [le_sub_comm, div_le_iff₀ (by positivity)]
    constructor <;> intro hc <;> linarith only [hc]

/-- The only passing fiber at both collision ratios and the exact price
has the benchmark storage coordinates, even before a trace cutoff is applied. -/
theorem window_at_collision (c : Root) {f : Fiber} (hf : f.Valid)
    (ht : f.V / f.Z = c.w / c.z) (hp : f.passes 1 (c.W ^ 2)) :
    f.Z = c.W * c.z ∧ f.V = c.W * c.w ∧ f.Y = -(c.W * c.y) := by
  have hv : f.V = c.w / c.z * f.Z := (div_eq_iff hf.chart.z.ne').mp ht
  obtain ⟨_, _, _, h, _⟩ := window_nine hf zero_lt_one (sq_pos_of_pos c.W_pos) ht hp
  have he := collision_rigidity c h.lower h.first h.second h.y14 h.y23
  have hZ : f.Z = c.W * c.z := by
    have hs := congrArg (fun S => S 3 0) he.matrix
    change ⟪f.Z, (1 : ℝ)⟫ = c.W * c.z * 1 at hs
    simpa using hs
  have hY : f.Y = -(c.W * c.y) := by
    have hs := congrArg (fun S => S 2 0) he.matrix
    change ⟪f.Y, (1 : ℝ)⟫ = -(c.W * c.y) * 1 at hs
    simpa using hs
  refine ⟨hZ, ?_, hY⟩
  rw [hv, hZ]
  have := c.z_pos
  field_simp

/-- A remote point must change at least one of the two ratios. -/
theorem remote_displaced (c : Root) {ρ : ℝ} {f : Fiber} (hl : 1 ≤ ρ) (hf : f.Valid)
    (hr : Remote f (c.point.cost / coefficient ρ))
    (hp : f.passes ρ (c.point.cost / coefficient ρ)) :
    1 < ρ ∨ f.V / f.Z ≠ c.w / c.z := by
  rcases hl.eq_or_lt with h | h
  · subst ρ
    have hc : c.point.cost / coefficient 1 = c.W ^ 2 := by
      simp only [RankOneKypLowerCertificates.ReducedPoint.cost, Root.point, coefficient]
      ring
    rw [hc] at hr hp
    right
    intro ht
    obtain ⟨hz, hv, hy⟩ := window_at_collision c hf ht hp
    have hi := hr.interior (sq_pos_of_pos c.W_pos)
    unfold Interior at hi
    rw [hz, hv, hy] at hi
    linarith only [hi, congrArg (fun a => c.W ^ 2 * a) c.trace_sq]
  · exact Or.inl h

end
end Mhd.RankOneKypMomentRigidity
