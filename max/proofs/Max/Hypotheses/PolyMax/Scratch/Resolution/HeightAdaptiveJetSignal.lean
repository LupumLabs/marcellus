import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveVisible
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetExpansion

/-! # A direct 192r scalar test for the short-band argument

At an equilibrium suppose a first-n scalar moment at scale t = 192r
exceeds gap·slope·2^(−K). If 8nt ≤ gap, the geometric separation level
is K+13, independently of which order and unit direction gave this
response. The factor (t/gap)^k cancels the angular cost k·8^(k+1).
This lower response test is an additional hypothesis. An upper bound
on the first n moments, as in Controls, does not supply it.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveJetSignal

open Electrostatics Conditioned SplitScale HeightAdaptiveAxial HeightAdaptivePower
open HeightAdaptiveKernel HeightAdaptiveDecay BranchSpectrum HeightAnnulusCover
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n d K : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x e : Space} {r t g M : ℝ}

def Signal (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (r : ℝ) (K : ℕ) : Prop :=
  ¬ Initial p q x (192*r) (gap p x * slope p q x / 2^K)

omit [NeZero n] in
theorem allowance (pos : 1 ≤ d) (order : d+1 < n) (tp : 0 ≤ t)
    (room : 8*n*t ≤ g) :
    (d:ℝ)*8^(d+2) * (t^(d+1)*(d+2:ℝ)) ≤ 8*g^(d+1) := by
  have size : (d:ℝ) * (d+2:ℝ) ≤ (n:ℝ)^(d+1) := by
    have a : (d:ℝ)+2 ≤ n := by exact_mod_cast order
    have b : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    apply le_trans _ (pow_le_pow_right₀ b (show 2 ≤ d+1 by omega))
    rw [sq]
    exact mul_le_mul (by linarith) a (by positivity) (by positivity)
  calc
    _ = 8 * (8^(d+1) * ((d:ℝ)*(d+2:ℝ)) * t^(d+1)) := by rw [pow_succ _ (d+1)]; ring
    _ ≤ 8 * (8^(d+1) * (n:ℝ)^(d+1) * t^(d+1)) := by gcongr
    _ = 8 * (8*(n:ℝ)*t)^(d+1) := by rw [mul_pow,mul_pow]
    _ ≤ _ := by gcongr

theorem higher (off : ∀ i, x ≠ p i) (unit : ‖e‖ = 1) (tp : 0 < t)
    (room : 8*n*t ≤ gap p x) (pos : 1 ≤ d) (order : d+1 < n)
    (hit : gap p x * slope p q x / 2^K < |coefficient p q x t (d+1) e|) :
    Detected p q x (K+3) := by
  let F := HeightAdaptiveOrder.kernel d e
  let C := (d:ℝ) * 8^(d+2)
  have dp : 0 < (d:ℝ) := by exact_mod_cast pos
  have cp : 0 < C := by unfold C; positivity
  have gp := gap_pos off
  have eq : gap p x ^ d * |coefficient p q x t (d+1) e| =
      t^(d+1) * ((d+2:ℝ) * |response p q x F|) := by
    rw [coefficient,abs_mul,abs_of_pos (by positivity),mul_left_comm,
      HeightAdaptiveVisible.quantity off unit]
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  have eq' : C * (gap p x ^ d * |coefficient p q x t (d+1) e|) ≤
      8 * gap p x ^ (d+1) * |response p q x F| := by
    rw [eq,← mul_assoc (t^(d+1)),← mul_assoc C]
    exact mul_le_mul_of_nonneg_right (allowance pos order tp.le room) (abs_nonneg _)
  refine ⟨C,F,cp,HeightAdaptiveOrder.control pos unit,?_⟩
  apply (mul_le_mul_iff_right₀ (pow_pos gp (d+1))).mp
  have a := mul_le_mul_of_nonneg_left ((div_lt_iff₀ (by positivity)).mp hit).le
    (mul_nonneg cp.le (pow_nonneg gp.le d))
  have b := mul_le_mul_of_nonneg_right eq' (show 0 ≤ (2:ℝ)^K by positivity)
  rw [pow_add _ K,pow_succ]
  rw [pow_succ] at b
  linarith only [a,b]

theorem first (off : ∀ i, x ≠ p i) (unit : ‖e‖ = 1) (tp : 0 < t)
    (room : 8*n*t ≤ gap p x)
    (hit : gap p x * slope p q x / 2^K < |coefficient p q x t 1 e|) :
    ¬ Flat p q x (K+13) := by
  let D := fderiv ℝ (field p q) x
  have line : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const e).const_add x
  have move : HasDerivAt (fun s : ℝ => field p q (x+s • e)) (D e) 0 := by
    have diff := (analyticAt_field off q).differentiableAt.hasFDerivAt
    have f : HasFDerivAt (field p q) D (x+(0:ℝ) • e) := by simpa using diff
    exact f.comp_hasDerivAt 0 line
  have along : HasDerivAt (curve p q x e) ⟪D e,e⟫ 0 := by
    have d := move.inner ℝ (hasDerivAt_const (0:ℝ) e)
    simp only [inner_zero_right,zero_add] at d
    exact d
  have le : |⟪D e,e⟫| ≤ ‖D‖ :=
    (abs_real_inner_le_norm ..).trans (by rw [unit,mul_one]; simpa [unit] using D.le_opNorm e)
  have bound : |coefficient p q x t 1 e| ≤ gap p x * ‖D‖ := by
    have hn : (1:ℝ) ≤ n := by exact_mod_cast (NeZero.one_le : 1 ≤ n)
    have cmp : t ≤ gap p x := by nlinarith only [room,tp,hn]
    simp only [coefficient,pow_one,Nat.factorial_one,Nat.cast_one,div_one,
      iteratedDeriv_one,along.deriv,abs_mul,abs_of_pos tp]
    exact mul_le_mul cmp le (abs_nonneg _) (gap_pos off).le
  have high : slope p q x < ‖D‖ * 2^K := by
    apply (mul_lt_mul_iff_right₀ (gap_pos off)).mp
    rw [← mul_assoc]
    exact (div_lt_iff₀ (by positivity)).mp (hit.trans_le bound)
  intro flat
  change (2:ℝ)^(K+13) * ‖D‖ ≤ 2 * slope p q x at flat
  rw [pow_add] at flat
  linarith only [high,flat,show 0 ≤ ‖D‖*(2:ℝ)^K by positivity]

theorem test (live : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (h : BranchJetExpansion.Controls p q x r M) (signal : Signal p q x r K) :
    Test p q (K+13) x := by
  unfold Signal Initial at signal
  push Not at signal
  obtain ⟨k,early,e,unit,hit⟩ := signal
  have tp : 0 < 192*r := by have := h.pos; positivity
  apply HeightAdaptiveKernelTest.test (K := K+3) live root _ (by omega)
  match k with
  | 0 =>
    simp only [coefficient,iteratedDeriv_zero,curve,zero_smul,add_zero,root.2,
      inner_zero_left,mul_zero,abs_zero] at hit
    exact (not_lt_of_ge (div_nonneg (mul_nonneg (gap_pos root.1).le
      (slope_pos live root.1).le) (by positivity)) hit).elim
  | 1 => exact Or.inl (first root.1 unit tp h.room hit)
  | k+2 => exact Or.inr (higher root.1 unit tp h.room (by omega) early hit)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveJetSignal
