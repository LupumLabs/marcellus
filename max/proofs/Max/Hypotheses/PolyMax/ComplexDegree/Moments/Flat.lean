import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Coefficients

/-! # No uniform path amplification at bounded ratios -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Moments

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

namespace PathTest

open Finset Lift

variable {n : ℕ} {p : Fin n → Space} {a : Fin n → ℂ}
  {e : Equiv.Perm (Fin n)} {s : Finset (Fin n)} {b : Finset (Fin n) → ℝ}

/-- Evaluate the test at prescribed edge values, which need not occur on the fiber. -/
def polynomial (s : Finset (Fin n)) (b : Finset (Fin n) → ℝ) (y : Fin n → ℂ) :=
  ∑ v ∈ s.powerset, (b v : ℂ) * ∏ j ∈ v, y j

theorem evaluate (e : Equiv.Perm (Fin n)) (s : Finset (Fin n)) (b : Finset (Fin n) → ℝ)
    (z : Point n) : polynomial s b (edge e (radii z)) = test e s b z := rfl

private theorem error {B δ : ℝ} (pos : 1 ≤ B) (pd : 0 < δ)
    (norm : b ∅ = 1) (small : ∀ v ⊆ s, v.Nonempty → |b v| < δ)
    {y : Fin n → ℂ} (box : ∀ j ∈ s, ‖y j‖ ≤ B) :
    ‖polynomial s b y - 1‖ ≤ 2^n * (δ * B^n) := by
  let T := s.powerset.erase ∅
  have card : T.card ≤ 2^n :=
    (card_le_univ T).trans_eq (by simp)
  have size : 0 < B := zero_lt_one.trans_le pos
  rw [polynomial,← add_sum_erase _ _ (mem_powerset.mpr (empty_subset s)),norm]
  simp only [Complex.ofReal_one,prod_empty,one_mul,add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ T, δ * B^n := by
      refine sum_le_sum fun v hv => ?_
      obtain ⟨ne,mem⟩ := mem_erase.mp hv
      have sub := mem_powerset.mp mem
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_prod]
      refine mul_le_mul (small v sub (nonempty_iff_ne_empty.mpr ne)).le ?_
        (prod_nonneg fun _ _ => norm_nonneg _) pd.le
      have len : v.card ≤ n := by simpa using card_le_univ v
      refine (prod_le_prod (fun _ _ => norm_nonneg _) (fun j hj => box j (sub hj))).trans ?_
      rw [prod_const]
      exact pow_le_pow_right₀ pos len
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)

/-- Uniform convergence to the constant on every bounded box, with the test and
ordering allowed to depend on the fiber. The box is independent of k. -/
theorem flat (d : Fin n → ℕ) (hp : Function.Injective p) (o : Fin n) (hn : 2 ≤ n)
    {B ε : ℝ} (pos : 1 ≤ B) (pe : 0 < ε) :
    ∀ᶠ k in atTop, ∀ (e : Equiv.Perm (Fin n)) (s : Finset (Fin n)), s ≠ univ →
      ∀ b, b ∅ = 1 → Positive p (input d o k) e s b →
        ∀ y, (∀ j ∈ s, ‖y j‖ ≤ B) → ‖polynomial s b y - 1‖ ≤ ε := by
  have size : 0 < B := zero_lt_one.trans_le pos
  let δ := ε / (2^n * B^n)
  have pd : 0 < δ := by unfold δ; positivity
  filter_upwards [small d hp o hn pd] with k h
  intro e s cut b norm ok y box
  refine (error pos pd norm (h e s cut b norm ok) box).trans_eq ?_
  unfold δ
  field_simp

/-- The two edges incident at i are the only ones whose reference weights vary. -/
def remote (e : Equiv.Perm (Fin n)) (s : Finset (Fin n)) (i : Fin n) :=
  (s.erase (e.symm i)).erase ((finRotate n).symm (e.symm i))

private theorem remote_eq (p : Fin n → Space) (i o : Fin n)
    (e : Equiv.Perm (Fin n)) (s : Finset (Fin n)) (u : Sheet.Signs n) (k : ℕ)
    (b : Finset (Fin n) → ℝ) :
    (value e (remote e s i) (scaled p i o e k b) u : ℂ) =
      polynomial (remote e s i) b (fun j => ↑(weight p i o e 1 j * parity e u j : ℝ)) := by
  rw [value,Complex.ofReal_sum,polynomial]
  refine sum_congr rfl fun w hw => ?_
  have wt : (∏ j ∈ w, weight p i o e k j) = ∏ j ∈ w, weight p i o e 1 j := by
    refine prod_congr rfl fun j hj => ?_
    obtain ⟨right,h⟩ := mem_erase.mp (mem_powerset.mp hw hj)
    exact away p i o e (mem_erase.mp h).1 right k
  rw [scaled,wt,character,mul_assoc,← prod_mul_distrib,
    Complex.ofReal_mul,Complex.ofReal_prod]

theorem remote_bound (d : Fin n → ℕ) (hp : Function.Injective p) (i o : Fin n) (hn : 2 ≤ n)
    (e : Equiv.Perm (Fin n)) (cut : s ≠ univ) {δ : ℝ} (pd : 0 < δ) :
    ∀ᶠ k in atTop, ∀ b, b ∅ = 1 → Positive p (input d o k) e s b → ∀ u,
      value e (remote e s i) (scaled p i o e k b) u ≤ 1 + δ := by
  let B := 1 + ∑ j, |weight p i o e 1 j|
  have big : 1 ≤ B := le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)
  have pos : 0 < B := zero_lt_one.trans_le big
  let ε := δ / (2^n * B^n)
  have pe : 0 < ε := by unfold ε; positivity
  filter_upwards [small d hp o hn pe] with k small
  intro b norm ok u
  have sub : remote e s i ⊆ s := (erase_subset ..).trans (erase_subset ..)
  let y (j) : ℂ := ↑(weight p i o e 1 j * parity e u j : ℝ)
  have box (j) (_ : j ∈ remote e s i) : ‖y j‖ ≤ B := by
    have parity_one : |parity e u j| = 1 := by simpa [character] using abs_char e {j} u
    dsimp only [y]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,parity_one,mul_one]
    exact (single_le_sum (f := fun j => |weight p i o e 1 j|) (fun _ _ => abs_nonneg _)
      (mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
  have err := error big pe norm (fun v hv => small e s cut b norm ok v (hv.trans sub)) box
  rw [show 2^n * (ε * B^n) = δ from by unfold ε; field_simp] at err
  unfold y at err
  rw [← remote_eq p i o e s u k b,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at err
  linarith only [(abs_le.mp err).2]

end PathTest

end
end Max.Hypotheses.PolyMax.ComplexDegree.Moments
