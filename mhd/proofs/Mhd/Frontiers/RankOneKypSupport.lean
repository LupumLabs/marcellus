import Mhd.Frontiers.RankOneKypTagged
import Mhd.Frontiers.RankOneKypCompetitor

/-! Exact support test on the closed remote cylinder in WQ coordinates. -/

namespace Mhd.RankOneKypTagged

open RankOneKypSparseLift RankOneKypCompetitor RankOneKypMovingInverse
open RankOneKypRotation RankOneKypCostSaturation

noncomputable section

structure Form where
  constant : ℝ
  x : ℝ
  z : ℝ
  v : ℝ
  t : ℝ

def radiusSq (q : ℝ) := 4*q/15 * (4/5 - cutoff)

def sizeSq (s : ScaledStorage) := s.Z^2 + s.V^2 + 2*s.T^2

namespace Form

variable (f : Form)

def eval (s : ScaledStorage) := f.constant + f.x*s.X + f.z*s.Z + f.v*s.V + f.t*s.T

/-- Twice the squared dual norm on the three bounded coordinates. -/
def dual := 2*(f.z^2 + f.v^2) + f.t^2

def Separates (R : ℝ) := f.x = 0 ∧ f.constant < 0 ∧ R*f.dual < 2*f.constant^2

variable {f} {s : ScaledStorage} {R : ℝ}

theorem Separates.negative (h : f.Separates R) (hs : sizeSq s ≤ R) : f.eval s < 0 := by
  obtain ⟨hx, hc, hgap⟩ := h
  have hnorm := mul_le_mul_of_nonneg_right hs (show 0 ≤ f.dual by unfold dual; positivity)
  unfold sizeSq dual at hnorm
  unfold dual at hgap
  have hsq : 2*(f.z*s.Z + f.v*s.V + f.t*s.T)^2 < 2*f.constant^2 := by
    linarith only [hnorm, hgap, sq_nonneg (f.z*s.V - f.v*s.Z),
      sq_nonneg (2*f.z*s.T - f.t*s.Z), sq_nonneg (2*f.v*s.T - f.t*s.V)]
  unfold eval
  rw [hx, zero_mul]
  by_contra! he
  have hge : -f.constant ≤ f.z*s.Z + f.v*s.V + f.t*s.T := by linarith only [he]
  linarith only [hsq, mul_self_le_mul_self (neg_nonneg.mpr hc.le) hge]

/-- Necessity includes zero radius and zero dual norm. A failed strict
comparison with negative intercept gives an explicit point at zero supply. -/
theorem separates_iff (hR : 0 ≤ R) :
    f.Separates R ↔ ∀ s, sizeSq s ≤ R → f.eval s < 0 := by
  refine ⟨fun h _ => h.negative, fun h => ?_⟩
  have free (x : ℝ) : f.constant + f.x*x < 0 := by
    simpa [eval] using h ⟨x, 0, 0, 0⟩ (by simpa [sizeSq] using hR)
  have hc : f.constant < 0 := by simpa using free 0
  refine ⟨?_, hc, ?_⟩
  · by_contra hx
    have := free (-f.constant / f.x)
    rw [mul_div_cancel₀ _ hx] at this
    linarith
  · by_contra! hl
    have hd : 0 < f.dual :=
      pos_of_mul_pos_right ((mul_pos (by norm_num) (sq_pos_of_ne_zero hc.ne) : 0 < 2*f.constant^2).trans_le hl) hR
    let s : ScaledStorage :=
      ⟨0, -2*f.constant*f.z / f.dual, -2*f.constant*f.v / f.dual, -f.constant*f.t / f.dual⟩
    have hs : sizeSq s ≤ R := by
      apply le_of_mul_le_mul_right _ hd
      apply le_trans _ hl
      dsimp only [sizeSq, s]
      field_simp
      unfold dual
      exact le_of_eq (by ring)
    have he : f.eval s = 0 := by
      dsimp only [eval, s]
      field_simp
      unfold dual
      ring
    exact (h s hs).ne he

end Form

/-- The factor four includes symmetry and the change from 2WQ to WQ. -/
def paired (u v : Tag) (a b ρ q : ℝ) : Form :=
  ⟨objective u v (16*q/15) ρ, 4*(u+v).dx a, 4*(u+v).dz a b, 4*(u+v).dw a b, 4*(u+v).dy b⟩

theorem paired_nonneg {s : ScaledStorage} {u v : Tag} {a b ρ q : ℝ}
    (h : Feasible s a b ρ q) (hu : u.PSD) (hv : v.PSD) :
    0 ≤ (paired u v a b ρ q).eval s := by
  have he := objective_add_drift_nonneg h hu hv
  dsimp only [paired, Form.eval, Tag.drift] at he ⊢
  linarith only [he]

/-- Every passing remote fiber yields the *same* scaled storage for both tags. -/
theorem remote_storage_at_ratio {f : Fiber} {ρ q : ℝ} (hl : 1 ≤ ρ) (hu : ρ < 7/5)
    (hq : 0 < q) (hf : f.Valid) (hr : Remote f q) (hp : f.passes ρ q) :
    ∃ s a b, 0 < a ∧ 0 < b ∧ Feasible s a b ρ q ∧
      sizeSq s ≤ radiusSq q ∧ s.V / s.Z = f.V / f.Z := by
  obtain ⟨X, a, b, ha, hb, hs⟩ := recover hl hu hq hf hp
  refine ⟨_, a, b, ha, hb, hs, ?_, rfl⟩
  dsimp only [Remote, sizeSq, radiusSq] at hr ⊢
  linarith only [hr]

theorem remote_storage {f : Fiber} {ρ q : ℝ} (hl : 1 ≤ ρ) (hu : ρ < 7/5)
    (hq : 0 < q) (hf : f.Valid) (hr : Remote f q) (hp : f.passes ρ q) :
    ∃ s a b, 0 < a ∧ 0 < b ∧ Feasible s a b ρ q ∧ sizeSq s ≤ radiusSq q := by
  obtain ⟨s, a, b, ha, hb, hs, hh, _⟩ := remote_storage_at_ratio hl hu hq hf hr hp
  exact ⟨s, a, b, ha, hb, hs, hh⟩

end
end Mhd.RankOneKypTagged
