import Max.Hypotheses.PolyMax.Challenge.DipoleGap.Scales
import Max.Hypotheses.PolyMax.Challenge.DipoleGap.Pair

/-! # A strong inner dipole does not control the radii of arbitrary roots

Fix M ≥ 2. Put opposite unit charges at ±e₀ and a checkerboard of
unit signs on the square (±R, ±R, 1), where R = 256 M⁸. The sites
are integral and span space. Reflection negates the strengths.
For every t between 256 M⁶ and 256 M⁷ the field vanishes on the
reflection plane at distance t from both inner sites.

Those two sites tie for largest absolute inverse-cube weight. Seen
from either one, the closed inner set of `Gaps` consists of just the
pair. It has zero net charge and dipole norm two. Its diameter is at
most t/M. Each remaining site is at distance at least Mt from both
the inner sites and the witness. For M ≥ 4 the same labels also
satisfy the full angular and derivative test `Record.Pair (12/M)`.

Consequently the conclusion of `Gaps.cover` for arbitrary finite
families fails with a dipole lower bound in place of its net-charge
condition. Here the witnesses are all nonisolated and singular. This
leaves open the corresponding question for regular or isolated roots.
-/

namespace Max.Hypotheses.PolyMax.Challenge.DipoleGap

open Electrostatics Record Transverse

set_option autoImplicit false
noncomputable section

variable {N M : ℕ} {p : Fin 6 → Space} {q : Fin 6 → ℝ}

private theorem separated {t : Fin (N+1) → ℝ} {x : Fin (N+1) → Space}
    (h : ∀ k, Profile M p q (x k) (t k)) (sep : ∀ i j, i < j → 8 * t i < t j) :
    Function.Injective x ∧
      ∀ m ≤ N, ∀ (j : Fin m → Fin 6) (r : Fin m → ℝ),
        ¬ ∀ k, ∃ l, Radius p q (x k) (j l) (r l) := by
  constructor
  · have inc : StrictMono t := by
      intro i j lt
      exact lt_trans (by linarith [(h i).radius_pos]) (sep i j lt)
    intro i j eq
    apply inc.injective
    have rad (a) := (h a).radii 0 (by decide)
    rw [← rad i,← rad j,eq]
  · intro m le j r cover
    choose f fit using cover
    have hit (k) := (h k).interval (fit k)
    have ne (a b) (lt : a < b) : f a ≠ f b := by
      intro eq
      have left := (hit a).1
      rw [eq] at left
      exact (sep a b lt).not_ge ((hit b).2.trans (mul_le_mul_of_nonneg_left left (by norm_num)))
    have inj : Function.Injective f := by
      intro i j eq
      rcases lt_trichotomy i j with lt|e|lt
      · exact (ne i j lt eq).elim
      · exact e
      · exact (ne j i lt eq.symm).elim
    have card := Fintype.card_le_of_injective f inj
    rw [Fintype.card_fin,Fintype.card_fin] at card
    omega

/-- On this explicit array, even allowing the label to vary with
the interval, N intervals cannot cover these N+1 selected roots. -/
theorem samples (hm : 1 < M) (room : 9^N ≤ M) :
    ∃ x : Fin (N+1) → Space, Function.Injective x ∧
      (∀ k, Profile M (sites M) signs (x k) (start M * 9^k.val)) ∧
      ∀ m ≤ N, ∀ (j : Fin m → Fin 6) (r : Fin m → ℝ),
        ¬ ∀ k, ∃ l, Radius (sites M) signs (x k) (j l) (r l) := by
  let t (k : Fin (N+1)) := start M * 9^k.val
  have pos := start_pos hm
  have inside (k) : t k ∈ Set.Icc (start M) (M*start M) := by
    refine ⟨le_mul_of_one_le_right pos.le (one_le_pow₀ (by norm_num)),?_⟩
    rw [mul_comm (M:ℝ)]
    apply mul_le_mul_of_nonneg_left _ pos.le
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 9) (Nat.le_of_lt_succ k.isLt)).trans room
  choose x hx using fun k => interval hm (inside k)
  have sep (i j : Fin (N+1)) (lt : i < j) : 8*t i < t j := by
    calc
      _ < start M * 9^(i.val+1) := by
        rw [pow_succ]
        unfold t
        nlinarith only [mul_pos pos (pow_pos (by norm_num : (0:ℝ) < 9) i.val)]
      _ ≤ t j := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (show i.val+1 ≤ j.val from lt)) pos.le
  exact ⟨x,(separated hx sep).1,hx,(separated hx sep).2⟩

/-- Both the interval budget N and any prescribed separation factor K
can be exceeded simultaneously. No upper bound on site heights is imposed. -/
theorem no_uniform_cover (N K : ℕ) :
    ∃ M : ℕ, K < M ∧ Configuration (sites M) signs ∧
      ∃ x : Fin (N+1) → Space, Function.Injective x ∧
        (∀ k, Profile M (sites M) signs (x k) (start M * 9^k.val)) ∧
        (∀ k, Pair (12/M) (sites M) signs (x k) 0 1 ∧
          ¬ Record.Transverse (sites M) signs (x k)) ∧
        ∀ m ≤ N, ∀ (j : Fin m → Fin 6) (r : Fin m → ℝ),
          ¬ ∀ k, ∃ l, Radius (sites M) signs (x k) (j l) (r l) := by
  let M := K + 9^N + 12288
  have wide : 12288 ≤ M := Nat.le_add_left _ _
  have hm : 1 < M := by omega
  have gt : K < M := (Nat.le_add_right K (9^N)).trans_lt (Nat.lt_add_of_pos_right (by decide))
  have room : 9^N ≤ M := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have big : 12288 ≤ (M:ℝ) := by exact_mod_cast wide
  obtain ⟨x,inj,h,fail⟩ := samples hm room
  exact ⟨M,gt,configuration hm,x,inj,h,fun k =>
    ⟨(h k).dominant (by linarith), (h k).not_transverse big⟩,fail⟩

end
end Max.Hypotheses.PolyMax.Challenge.DipoleGap
