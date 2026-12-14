import Max.Hypotheses.Electrostatics.TwoShellSites
import Mathlib.Tactic.Module

/-! # Homogeneous decomposition for the Cartesian harmonic tests

Multiplication by the squared radius raises degree by two. Commuting it
past the Laplacian gives a scalar shift. This makes the Laplacian onto
even when the preimage is required to have a squared radius factor.
-/

namespace Max.Hypotheses.Electrostatics.TwoShell.Fischer

set_option autoImplicit false
noncomputable section

def homogeneous (n : ℕ) : Submodule ℝ Poly :=
  Submodule.span ℝ {f | ∃ a b c, a + b + c = n ∧ X a b c = f}

variable {a b c n : ℕ} {f g : Poly}

theorem X_mem (h : a + b + c = n) : X a b c ∈ homogeneous n :=
  Submodule.subset_span ⟨a, b, c, h, rfl⟩

theorem degree (hf : f ∈ homogeneous n) : DegreeLE f n := by
  induction hf using Submodule.span_induction with
  | mem _ h => obtain ⟨a,b,c,e,rfl⟩ := h; exact degree_X e.le
  | zero => simp [DegreeLE]
  | add _ _ _ _ hx hy => exact hx.add hy
  | smul r _ _ hx => exact hx.smul r

theorem eval_origin (hf : f ∈ homogeneous n) (hn : 0 < n) : eval 0 f = 0 := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,b,c,e,rfl⟩ := h
    have : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by omega
    rcases this with ha | hb | hc <;>
      simp [eval_X, monomial, zero_pow, *]
  | zero => exact map_zero _
  | add _ _ _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r _ _ hx => rw [map_smul, hx, smul_zero]

/-- Multiplication by `x² + y² + z²`. -/
def radial : Poly →ₗ[ℝ] Poly :=
  Finsupp.linearCombination ℝ fun e =>
    X (e.1 + 2) e.2.1 e.2.2 + X e.1 (e.2.1 + 2) e.2.2 + X e.1 e.2.1 (e.2.2 + 2)

theorem radial_X (a b c : ℕ) :
    radial (X a b c) = X (a + 2) b c + X a (b + 2) c + X a b (c + 2) := by
  simp [radial, X]

theorem radial_mem (hf : f ∈ homogeneous n) : radial f ∈ homogeneous (n + 2) := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,b,c,e,rfl⟩ := h
    rw [radial_X]
    exact Submodule.add_mem _ (Submodule.add_mem _ (X_mem (by omega)) (X_mem (by omega)))
      (X_mem (by omega))
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

theorem eval_radial (x : Point) (hf : f ∈ homogeneous n) :
    eval x (radial f) = radiusSq x * eval x f := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,b,c,_,rfl⟩ := h
    simp only [radial_X, map_add, eval_X, monomial, radiusSq, Fin.sum_univ_three, pow_add]
    ring
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add, map_add, map_add, hx, hy, mul_add]
  | smul r _ _ hx => rw [map_smul, map_smul, map_smul, hx, mul_smul_comm]

private theorem small_second (ha : a < 2) : second a = 0 := by
  simp [second, show a - 1 = 0 by omega]

theorem laplacian_mem (hf : f ∈ homogeneous n) : laplacian f ∈ homogeneous (n - 2) := by
  have term {i j k l : ℕ} (h : 2 ≤ i → j + k + l = n - 2) :
      second i • X j k l ∈ homogeneous (n - 2) := by
    rcases lt_or_ge i 2 with hi | hi
    · simp [small_second hi]
    exact Submodule.smul_mem _ _ (X_mem (h hi))
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,b,c,e,rfl⟩ := h
    simp only [laplacian_X, laplaceMono]
    exact Submodule.add_mem _ (Submodule.add_mem _ (term (by omega)) (term (by omega)))
      (term (by omega))
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

theorem laplacian_small (hf : f ∈ homogeneous n) (hn : n < 2) : laplacian f = 0 := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,b,c,e,rfl⟩ := h
    simp [laplacian_X, laplaceMono, small_second (show a < 2 by omega),
      small_second (show b < 2 by omega), small_second (show c < 2 by omega)]
  | zero => exact map_zero _
  | add _ _ _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r _ _ hx => rw [map_smul, hx, smul_zero]

private theorem shift_second (i : ℕ) (F : ℕ → Poly) :
    second (i + 2) • F i = second i • F (i - 2 + 2) + (4 * (i : ℝ) + 2) • F i := by
  have e : second (i + 2) = second i + (4 * (i : ℝ) + 2) := by
    cases i with
    | zero => norm_num [second]
    | succ i =>
      simp only [second, Nat.succ_sub_one, Nat.cast_mul,
        Nat.cast_succ, show i.succ + 2 - 1 = i + 2 by omega]
      ring
  rw [e, add_smul]
  rcases lt_or_ge i 2 with hi | hi
  · simp [small_second hi]
  rw [Nat.sub_add_cancel hi]

theorem commute (hf : f ∈ homogeneous n) :
    laplacian (radial f) = radial (laplacian f) + (4 * (n : ℝ) + 6) • f := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,b,c,rfl,rfl⟩ := h
    simp only [radial_X, map_add, laplacian_X, laplaceMono, map_smul, Nat.add_sub_cancel,
      Nat.cast_add]
    rw [shift_second a (fun i => X i b c), shift_second b (fun i => X a i c),
      shift_second c (fun i => X a b i)]
    module
  | zero => simp
  | add _ _ _ _ hx hy => simp only [map_add, hx, hy, smul_add]; module
  | smul r _ _ hx => simp only [map_smul, hx]; module

/-- Invert the shifted operator by first solving for the Laplacian of
the unknown. Each recursive call drops the degree by two. -/
private theorem solve (hf : f ∈ homogeneous n) (t : ℝ) (ht : 0 ≤ t) :
    ∃ g ∈ homogeneous n, t • g + laplacian (radial g) = f := by
  induction n using Nat.strong_induction_on generalizing f t with
  | h n ih =>
    let s := t + (4 * (n : ℝ) + 6)
    have hs : 0 < s := by unfold s; positivity
    obtain ⟨q, hq, eq⟩ : ∃ q, radial q ∈ homogeneous n ∧
        s • q + laplacian (radial q) = laplacian f := by
      rcases lt_or_ge n 2 with hn | hn
      · exact ⟨0, by simp, by simp [laplacian_small hf hn]⟩
      obtain ⟨q, hq, eq⟩ := ih (n - 2) (by omega) (laplacian_mem hf) s hs.le
      exact ⟨q, by simpa only [Nat.sub_add_cancel hn] using radial_mem hq, eq⟩
    let g := s⁻¹ • (f - radial q)
    have hg : g ∈ homogeneous n := Submodule.smul_mem _ _ (Submodule.sub_mem _ hf hq)
    have hd : laplacian g = q := by
      dsimp only [g]
      rw [map_smul, map_sub, ← eq, add_sub_cancel_right, inv_smul_smul₀ hs.ne']
    refine ⟨g, hg, ?_⟩
    rw [commute hg, hd, ← add_assoc, add_right_comm, ← add_smul]
    change s • g + radial q = f
    dsimp only [g]
    rw [smul_inv_smul₀ hs.ne', sub_add_cancel]

/-- A homogeneous polynomial is a harmonic polynomial of the same degree
plus the squared radius times a homogeneous polynomial two degrees lower. -/
theorem decompose (hf : f ∈ homogeneous (n + 2)) :
    ∃ h ∈ homogeneous (n + 2), laplacian h = 0 ∧
      ∃ q ∈ homogeneous n, f = h + radial q := by
  obtain ⟨q, hq, eq⟩ := solve (laplacian_mem hf) 0 le_rfl
  rw [zero_smul, zero_add] at eq
  exact ⟨f - radial q, Submodule.sub_mem _ hf (radial_mem hq), by rw [map_sub, eq, sub_self],
    q, hq, (sub_add_cancel _ _).symm⟩

end
end Max.Hypotheses.Electrostatics.TwoShell.Fischer
