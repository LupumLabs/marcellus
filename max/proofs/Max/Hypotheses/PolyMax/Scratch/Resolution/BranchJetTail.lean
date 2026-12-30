import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetExpansion

/-! # The physical omitted terms cost at most 16wM

For w = 2n·192r/gap and the initial axial bound M at 192r, measuring
on this larger ball cancels the 32ᵏ coefficient price and the 3ᵏ
substitution price. There is no exponential factor in n. The same
estimate controls every signed moment after multiplying its weights
by the residual field in any of the three physical coordinates.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetTail

open MvPolynomial Electrostatics Finset BranchJetTensor BranchJetFrame BranchJetExpansion
open BranchFlatMoment BranchFlatCost
open BranchFormMass (size)

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {c : Space} {r M η : ℝ}
variable {ι : Type} [Fintype ι] {w : ι → Space}

theorem decay (h : Controls p q c r M) (j : Fin 3) (l : ℕ) :
    size (jet p q c r (l+n) j) * 3^(l+n) ≤
      (1/2:ℝ)^l * (8 * ratio p c r * M) := by
  have lo := h.small.1
  have mp := h.nonneg
  have le : (↑(l+n:ℕ):ℝ)+1 ≤ 2^(l+n) := by
    exact_mod_cast (show l+n+1 ≤ 2^(l+n) from Nat.lt_two_pow_self)
  have d := (h.size (l+n) j)
  rw [show l+n+1-n = l+1 by omega,pow_succ] at d
  have pay := mul_le_mul_of_nonneg_right d (show (0:ℝ) ≤ 3^(l+n) by positivity)
  calc
    _ ≤ _ := pay
    _ ≤ 32^(l+n) * ((1/192:ℝ)^(l+n) *
        (8 * 2^(l+n) * ((1/2:ℝ)^l * ratio p c r) * M)) * 3^(l+n) := by
      gcongr
      exact h.small.2
    _ = (32 * (1/192:ℝ) * 2 * 3)^(l+n) * ((1/2:ℝ)^l * (8 * ratio p c r * M)) := by
      simp only [mul_pow]
      ring
    _ = _ := by norm_num

def residual (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (r : ℝ)
    (F : Frame) (η : ℝ) (w : Space) (j : Fin 3) :=
  field p q (c + (3*r) • sample F η w) j -
    ∑ k ∈ range n, eval (tilt F η w) (jet p q c r k j)

theorem cost (h : Controls p q c r M) (F : Frame) (lo : 0 ≤ η) (hi : η ≤ 1)
    (box : UnitBox w) (j : Fin 3) :
    Cost w (fun i => residual p q c r F η (w i) j) (16 * ratio p c r * M) := by
  let f (l : ℕ) (i : ι) := eval (tilt F η (w i)) (jet p q c r (l+n) j)
  have each (l) : Cost w (f l) ((1/2:ℝ)^l * (8 * ratio p c r * M)) :=
    (BranchJetPolynomial.evaluate (v := fun i => tilt F η (w i))
      (jet_form _ _ _ _ _ _) (movement F lo hi w)).mono (decay h j l)
  have sum (i : ι) : HasSum (fun l => f l i) (residual p q c r F η (w i) j) := by
    apply (hasSum_nat_add_iff (f := fun k => eval (tilt F η (w i)) (jet p q c r k j)) n).mpr
    rw [residual,sub_add_cancel]
    exact chart h F lo hi box i j
  apply BranchFlatSeries.series each sum
  have geom := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_right (8 * ratio p c r * M)
  rw [show 16 * ratio p c r * M = (1-(1/2:ℝ))⁻¹ * (8 * ratio p c r * M) by ring]
  exact geom

theorem point (h : Controls p q c r M) (F : Frame) (lo : 0 ≤ η) (hi : η ≤ 1)
    {u : Space} (box : ∀ j, |u j| ≤ 1) (j : Fin 3) :
    |residual p q c r F η u j| ≤ 16 * ratio p c r * M := by
  have hit : UnitBox (fun _ : Unit => u) := fun _ => box
  exact (cost h F lo hi hit j).point hit ()

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetTail
