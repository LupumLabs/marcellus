import Mhd.Bridges.EddyMidpoint

/-! Fixed-duration winding experiments, in exact rational arithmetic. -/

namespace Mhd.Eddy.Pulse

open Aeneas.Std Result

set_option autoImplicit false

def factor (l r dt : ℚ) := (2*l - dt*r) / (2*l + dt*r)

variable {l r dt : ℚ}

theorem factor_bounds (hl : 0 < l) (hr : 0 < r) (hd : 0 < dt) :
    -1 < factor l r dt ∧ factor l r dt < 1 ∧
    (0 ≤ factor l r dt ↔ dt*r ≤ 2*l) := by
  have hp : 0 < 2*l + dt*r := by positivity
  unfold factor
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp, le_div_iff₀ hp]
  have := mul_pos hd hr
  refine ⟨by linarith, by linarith, ?_⟩
  rw [zero_mul, sub_nonneg]

theorem next_current (hl : 0 < l) (hr : 0 < r) (hd : 0 < dt) (x v : ℚ) :
    ∃ m y, oneLoop l r dt x v = ok (m,y) ∧
      y - v/r = factor l r dt * (x - v/r) ∧
      dt*v*m = l*(y^2 - x^2)/2 + dt*r*m^2 := by
  obtain ⟨m, y, run, mid, law⟩ := loop_law l r dt x v hl.le hr hd
  have hp : 0 < 2*l + dt*r := by positivity
  have step : (2*l + dt*r)*y = (2*l - dt*r)*x + 2*dt*v := by
    linarith [congrArg (fun z => dt*r*z) mid]
  refine ⟨m, y, run, ?_, ?_⟩
  · unfold factor
    field_simp
    linarith [congrArg (· * r) step]
  · have hm : m = (x+y)/2 := by linarith
    rw [hm] at law ⊢
    linarith [congrArg (fun z => z*((x+y)/2)) law]

/-- Endpoint current, net electrical work, Joule loss. -/
def run (l r dt x v : ℚ) : ℕ → Result (ℚ × ℚ × ℚ)
  | 0 => ok (x, 0, 0)
  | n + 1 => do
    let (u, w, q) ← run l r dt x v n
    let (m, y) ← oneLoop l r dt u v
    ok (y, w + dt*v*m, q + dt*r*m^2)

theorem phase (hl : 0 < l) (hr : 0 < r) (hd : 0 < dt) (x v : ℚ) (n : ℕ) :
    ∃ y w q, run l r dt x v n = ok (y, w, q) ∧
      y - v/r = factor l r dt ^ n * (x - v/r) ∧
      w = l*(y^2 - x^2)/2 + q ∧ 0 ≤ q ∧ (v = 0 → w = 0) := by
  induction n with
  | zero => exact ⟨x, 0, 0, rfl, by simp, by simp, le_rfl, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨u, w, q, prev, curr, balance, heat, idle⟩ := ih
    obtain ⟨m, y, step, law, work⟩ := next_current hl hr hd u v
    refine ⟨y, w + dt*v*m, q + dt*r*m^2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [run, prev]
      simp only [bind_tc_ok]
      change (do
        let (p, k) ← oneLoop l r dt u v
        ok (k, w + dt*v*p, q + dt*r*p^2)) = _
      rw [step]
      rfl
    · rw [law, curr, pow_succ]
      ring
    · linarith
    · exact add_nonneg heat (mul_nonneg (mul_pos hd hr).le (sq_nonneg _))
    · intro hv
      rw [idle hv, hv]
      ring

/-- A constant drive from rest followed by free decay. The two heats
    telescope with the two magnetic storage changes at the switch. -/
theorem pulse (hl : 0 < l) (hr : 0 < r) (hd : 0 < dt) (v : ℚ) (n k : ℕ) :
    ∃ u w q y j,
      run l r dt 0 v n = ok (u,w,q) ∧ run l r dt u 0 k = ok (y,0,j) ∧
      y = factor l r dt ^ k * (1 - factor l r dt ^ n) * (v/r) ∧
      w = l*y^2/2 + q + j ∧ 0 ≤ q ∧ 0 ≤ j := by
  obtain ⟨u, w, q, up, a, b, hq, _⟩ := phase hl hr hd 0 v n
  obtain ⟨y, z, j, down, c, e, hj, idle⟩ := phase hl hr hd u 0 k
  have hz := idle rfl
  rw [hz] at down e
  simp only [zero_div, sub_zero] at c
  refine ⟨u, w, q, y, j, up, down, ?_, ?_, hq, hj⟩
  · rw [c]
    linarith [congrArg (fun z => factor l r dt ^ k * z) a]
  · linarith

/-- A passive midpoint need not preserve the sign of a decaying current. -/
theorem stiff_reversal (hl : 0 < l) (hr : 0 < r) (hd : 0 < dt) (stiff : 2*l < dt*r)
    (x : ℚ) (hx : 0 < x) :
    ∃ m y, oneLoop l r dt x 0 = ok (m,y) ∧ -x < y ∧ y < 0 := by
  obtain ⟨m, y, run, law, _⟩ := next_current hl hr hd x 0
  obtain ⟨lo, _, nonneg⟩ := factor_bounds hl hr hd
  have neg : factor l r dt < 0 := lt_of_not_ge (mt nonneg.mp (not_le.mpr stiff))
  simp only [zero_div, sub_zero] at law
  refine ⟨m, y, run, ?_⟩
  rw [law]
  exact ⟨by simpa using mul_lt_mul_of_pos_right lo hx, mul_neg_of_neg_of_pos neg hx⟩

end Mhd.Eddy.Pulse
