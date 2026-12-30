import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftPlain
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftWeakRows

/-! # Failure against the best first-order signed transport price

Two triples collapse at separated centers. Every unshifted and
shifted entry, including each anchor, is smaller than any prescribed
fraction of every signed transport price for sufficiently small
positive spacing. The origin is an actual nondegenerate equilibrium.
This is a single start, with neither a reachability nor a sample-size
assertion.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftRefusal

open Electrostatics RayTripleData RayRationalFrame RayMomentField RaySignedPlan
open RayShiftWeakRows Resolution.SplitScale
open Conditioned (slope)
set_option autoImplicit false
noncomputable section

variable {δ ε : ℝ} {i j : Fin 8}

theorem classify (i : Fin 8) : p 0 i = a ∨ p 0 i = -a ∨ p 0 i = v 0 ∨ p 0 i = -v 0 := by
  fin_cases i <;> simp [p]

theorem projection (δ : ℝ) (i : Fin 8) : p δ i 0 = p 0 i 0 ∧ p δ i 2 = p 0 i 2 := by
  fin_cases i <;> norm_num [p,v,Matrix.cons_val_two]

theorem separated (δ : ℝ) (ne : p 0 i ≠ p 0 j) : 1 ≤ dist (p δ i) (p δ j) := by
  have dis : 1 ≤ |p 0 i 0 - p 0 j 0| ∨ 1 ≤ |p 0 i 2 - p 0 j 2| := by
    rcases classify i with ai|ai|ai|ai <;> rcases classify j with aj|aj|aj|aj
    all_goals first
      | exact (ne (ai.trans aj.symm)).elim
      | rw [ai,aj]; norm_num [a,v,Matrix.cons_val_two]
  rw [← (projection δ i).1,← (projection δ i).2,← (projection δ j).1,
    ← (projection δ j).2,← Real.dist_eq,← Real.dist_eq] at dis
  exact dis.elim (fun h => h.trans (PiLp.dist_apply_le _ _ 0))
    (fun h => h.trans (PiLp.dist_apply_le _ _ 2))

theorem uniform :
    ∃ C > (0:ℝ), ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      Tiny (p δ) (q δ) 0 (C*δ^2) := by
  obtain ⟨B,hb,top⟩ := RayShiftOrder.uniform
  refine ⟨B+2,by positivity,?_⟩
  intro δ dp hi
  have pos := pow_pos dp 2
  constructor
  · intro f fit r
    have le := pow_le_pow_of_le_one dp.le hi (by decide : 2 ≤ 4)
    exact (RayShiftPlain.unshifted fit r).trans_lt (by nlinarith [mul_pos hb pos])
  intro f fit β sm r
  exact (top δ dp hi f fit β sm r).trans_lt (by linarith)

theorem counterexample (he : 0 < ε) :
    ∃ η > (0:ℝ), ∀ δ : ℝ, 0 < δ → δ < η →
      Function.Injective (p δ) ∧ (∀ i, q δ i ≠ 0) ∧ (∑ i, q δ i) ≠ 0 ∧
      gap (p δ) 0 = 1 ∧ Nondegenerate (p δ) (q δ) 0 ∧
      (∀ i j, p 0 i ≠ p 0 j → 1 ≤ dist (p δ i) (p δ j)) ∧
      (∀ i, dist 0 (p δ i) ≤ 3) ∧
      ∀ (m : ℕ) (u : Fin 8 → ℝ) (T : Plan 8 m), add u T = q δ →
        Tiny (p δ) (q δ) 0 (ε * (gap (p δ) 0 * (slope (p δ) u 0 + edges (p δ) T 0 3))) := by
  obtain ⟨C,cp,top⟩ := uniform
  refine ⟨min (1/8) (ε / (81*C)),by positivity,?_⟩
  intro δ dp hi
  have small := (lt_min_iff.mp hi).1.le
  have price := (lt_div_iff₀ (by positivity : 0 < 81*C)).mp (lt_min_iff.mp hi).2
  obtain ⟨inj,act,net,unit,reg,low⟩ := RayTriple.physical dp small
  refine ⟨inj,act,net,unit,reg,fun _ _ => separated δ,RayTripleAnchor.upper small dp,?_⟩
  intro m u T eq
  rw [unit,one_mul]
  have pay : C*δ^2 < ε * (slope (p δ) u 0 + edges (p δ) T 0 3) := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (low m u T eq) he.le)
    linarith only [mul_lt_mul_of_pos_right price dp]
  have h := top δ dp (by linarith)
  exact ⟨fun f fit r => (h.plain f fit r).trans pay,
    fun f fit β sm r => (h.shifted f fit β sm r).trans pay⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftRefusal
