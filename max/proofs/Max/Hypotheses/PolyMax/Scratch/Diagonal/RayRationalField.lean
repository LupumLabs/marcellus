import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalSource

/-! # The rational field model and its intrinsic normalizer

All positions and all charges are fixed while observations vary.
The Coulomb identity holds on a neighborhood, even for a center
at a tie of nearest labels or largest coordinates.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalField

open Electrostatics Conditioned Resolution.SplitScale RayRationalFrame RayRationalSource
open Finset Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {f : Chart n}

def model (p : Fin n → Space) (q : Fin n → ℝ) (f : Chart n) (d : ℕ)
    (k : Fin 3) (x : Space) := ∑ j, lead p q f j k d x

def normalizer (p : Fin n → Space) (q : Fin n → ℝ) (f : Chart n) (x : Space) :=
  ∑ j, amount p q f j x

def share (p : Fin n → Space) (q : Fin n → ℝ) (f : Chart n) (j : Fin n) (x : Space) :=
  amount p q f j x / normalizer p q f x

def error (p : Fin n → Space) (q : Fin n → ℝ) (f : Chart n) (d : ℕ) (k : Fin 3) (x : Space) :=
  ∑ j, share p q f j x * signed p q f j k d x

theorem nn (q : Fin n → ℝ) (pos : 0 < height p f x) (j : Fin n) : 0 ≤ amount p q f j x :=
  div_nonneg (mul_nonneg (abs_nonneg _) pos.le) (pow_nonneg (length_pos pos j).le _)

theorem positive (active : ∃ i, q i ≠ 0) (pos : 0 < height p f x) :
    0 < normalizer p q f x := by
  obtain ⟨i,hi⟩ := active
  exact sum_pos' (fun j _ => nn q pos j) ⟨i,mem_univ _,div_pos
    (mul_pos (abs_pos.mpr hi) pos) (pow_pos (length_pos pos i) _)⟩

theorem share_nonneg (active : ∃ i, q i ≠ 0) (pos : 0 < height p f x) (j : Fin n) :
    0 ≤ share p q f j x := div_nonneg (nn q pos j) (positive active pos).le

theorem share_sum (active : ∃ i, q i ≠ 0) (pos : 0 < height p f x) :
    ∑ j, share p q f j x = 1 := by
  simp only [share,← sum_div]
  exact div_self (positive active pos).ne'

theorem share_le (active : ∃ i, q i ≠ 0) (pos : 0 < height p f x) (j : Fin n) :
    |share p q f j x| ≤ 1 := by
  rw [abs_of_nonneg (share_nonneg active pos j),← share_sum active pos]
  exact single_le_sum (fun i _ => share_nonneg active pos i) (mem_univ j)

theorem upper [NeZero n] (q : Fin n → ℝ) (h : Fits p f x) :
    normalizer p q f x ≤ gap p x * slope p q x := by
  rw [normalizer,Conditioned.slope,mul_sum]
  have eq : gap p x = dist x (p f.1) :=
    le_antisymm (nearest p x f.1) (le_inf' _ _ fun i _ => h.near i)
  rw [eq]
  refine sum_le_sum fun j _ => ?_
  rw [amount,← mul_div_assoc,mul_comm (dist ..)]
  have dp := h.pos.trans_le (h.lower.trans (h.near j))
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h.lower (abs_nonneg _))
    (by positivity) (pow_le_pow_left₀ dp.le (bound h j).1.le 3)

theorem identity (active : ∃ i, q i ≠ 0) (h : Fits p f x) (d : ℕ) (k : Fin 3) :
    ∀ᶠ y in 𝓝 x, field p q y k =
      model p q f d k y + normalizer p q f y * error p q f d k y := by
  have ct : Continuous (height p f) := by unfold height; fun_prop
  have off (j) : x ≠ p j := dist_pos.mp (h.pos.trans_le (h.lower.trans (h.near j)))
  have valid (j) : ∀ᶠ y in 𝓝 x, defect p f j y ≠ 0 := by
    have l : Continuous (lengthAt p f j) := by unfold lengthAt; fun_prop
    have c : ContinuousAt (defect p f j) x :=
      continuousAt_const.sub ((continuousAt_id.dist continuousAt_const).pow 2 |>.div
        (l.continuousAt.pow 2) (pow_ne_zero _ (length_pos h.pos j).ne'))
    exact c.eventually_ne (inside h j).1.ne'
  filter_upwards [ct.continuousAt.eventually (lt_mem_nhds h.pos),eventually_all.mpr valid,
    eventually_all.mpr fun i => continuousAt_id.eventually_ne (off i)] with y pos u away
  rw [field,WithLp.ofLp_sum,Finset.sum_apply,model,error,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [PiLp.smul_apply,smul_eq_mul,share,← mul_assoc,mul_div_cancel₀ _ (positive active pos).ne']
  exact RayRationalSource.exact d k pos (away j) (u j)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalField
