import Navier.Semantics.RadauHistoryContraction.Endpoint
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Reservation and deposit bounds using the same two Radau clocks as the stage solves. -/

namespace Navier.Semantics.RadauReserveTail

set_option autoImplicit false

open scoped BigOperators InnerProductSpace
open RadauHistoryContraction (coarseNode fineNode coarseNode_interval fineNode_interval)
open MultirateWork (Clock radauFullAtNodes radauHalvesAtNodes)

noncomputable section

private def stageMean {I : Type*} [Fintype I] (c : Clock I ℚ) (a : I → ℝ) : ℝ :=
  ∑ i, (c.weight i : ℝ) * a i

private theorem stageMean_mono {I : Type*} [Fintype I] (c : Clock I ℚ)
    {a b : I → ℝ} (hab : ∀ i, a i ≤ b i) : stageMean c a ≤ stageMean c b :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hab i)
    (by exact_mod_cast (c.weight_pos i).le)

private theorem stageMean_const {I : Type*} [Fintype I] (c : Clock I ℚ)
    (hnorm : stageMean c (fun _ => 1) = 1) (r : ℝ) : stageMean c (fun _ => r) = r := by
  unfold stageMean at *
  simp only [mul_one] at hnorm
  rw [← Finset.sum_mul, hnorm, one_mul]

private theorem stageMean_add {I : Type*} [Fintype I] (c : Clock I ℚ)
    (a b : I → ℝ) : stageMean c (fun i => a i + b i) = stageMean c a + stageMean c b := by
  simp only [stageMean, mul_add, Finset.sum_add_distrib]

private theorem stageMean_abs_sub_le {I : Type*} [Fintype I] (c : Clock I ℚ)
    (hnorm : stageMean c (fun _ => 1) = 1) {a b : I → ℝ} {δ : ℝ}
    (err : ∀ i, |a i - b i| ≤ δ) : |stageMean c a - stageMean c b| ≤ δ := by
  have hsub : stageMean c a - stageMean c b = stageMean c (fun i => a i - b i) := by
    simp only [stageMean, mul_sub, Finset.sum_sub_distrib]
  rw [hsub]
  calc
    |stageMean c (fun i => a i - b i)| ≤ stageMean c (fun i => |a i - b i|) := by
      unfold stageMean
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      apply Finset.sum_congr rfl
      intro i _
      have hpos : 0 ≤ (c.weight i : ℝ) := by exact_mod_cast (c.weight_pos i).le
      rw [abs_mul, abs_of_nonneg hpos]
    _ ≤ stageMean c (fun _ => δ) := stageMean_mono c err
    _ = δ := stageMean_const c hnorm δ

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.head_cons Matrix.tail_cons

private theorem coarseMean_one : stageMean radauFullAtNodes (fun _ => 1) = 1 := by
  norm_num [stageMean, Fin.sum_univ_two, radauFullAtNodes, Matrix.cons_val]

private theorem fineMean_one : stageMean radauHalvesAtNodes (fun _ => 1) = 1 := by
  norm_num [stageMean, Fin.sum_univ_four, radauHalvesAtNodes]

private def coarseQuadrature (f : ℝ → ℝ) : ℝ :=
  stageMean radauFullAtNodes fun i => f (coarseNode i)

private def fineQuadrature (f : ℝ → ℝ) : ℝ :=
  stageMean radauHalvesAtNodes fun i => f (fineNode i)

/-- A scalar quadratic on the dimensionless macro-window time. -/
structure Quadratic where
  constant : ℝ
  linear : ℝ
  square : ℝ

def Quadratic.eval (p : Quadratic) (θ : ℝ) : ℝ := p.constant + p.linear * θ + p.square * θ ^ 2

private theorem quadratic_grid_exact (p : Quadratic) :
    coarseQuadrature p.eval = fineQuadrature p.eval := by
  norm_num [coarseQuadrature, fineQuadrature, stageMean, Quadratic.eval,
    Fin.sum_univ_two, Fin.sum_univ_four, coarseNode, fineNode, radauFullAtNodes,
    radauHalvesAtNodes]
  ring

private theorem reference_grid_error (f : ℝ → ℝ) (p : Quadratic) (δ : ℝ)
    (err : ∀ θ ∈ Set.Icc (0 : ℝ) 1, |f θ - p.eval θ| ≤ δ) :
    |fineQuadrature f - coarseQuadrature f| ≤ 2 * δ := by
  have hc : |coarseQuadrature f - coarseQuadrature p.eval| ≤ δ :=
    stageMean_abs_sub_le _ coarseMean_one fun i => err _ (coarseNode_interval i)
  have hf : |fineQuadrature f - fineQuadrature p.eval| ≤ δ :=
    stageMean_abs_sub_le _ fineMean_one fun i => err _ (fineNode_interval i)
  calc
    |fineQuadrature f - coarseQuadrature f| ≤
        |fineQuadrature f - fineQuadrature p.eval| + |fineQuadrature p.eval - coarseQuadrature f| :=
      abs_sub_le _ _ _
    _ = |fineQuadrature f - fineQuadrature p.eval| + |coarseQuadrature f - coarseQuadrature p.eval| := by
      rw [← quadratic_grid_exact, abs_sub_comm (coarseQuadrature p.eval) (coarseQuadrature f)]
    _ ≤ 2 * δ := by linarith only [hc, hf]

/-- The actual incoming proposal and accepted outgoing waves on one macro window.
L takes one full step and R takes two half steps. -/
structure WindowWaves (E : Type*) where
  incomingL : Fin 2 → E
  incomingR : Fin 4 → E
  outgoingL : Fin 2 → E
  outgoingR : Fin 4 → E

variable {E : Type*} [NormedAddCommGroup E]

/-- Energy across the two sides, with each stage weighted by its Radau work weight. -/
def stageEnergy (h : ℝ) (left : Fin 2 → E) (right : Fin 4 → E) : ℝ :=
  h * (stageMean radauFullAtNodes (fun i => ‖left i‖ ^ 2) +
    stageMean radauHalvesAtNodes (fun i => ‖right i‖ ^ 2))

theorem stageEnergy_nonneg {h : ℝ} (hh : 0 ≤ h) (left : Fin 2 → E) (right : Fin 4 → E) :
    0 ≤ stageEnergy h left right := by
  unfold stageEnergy stageMean
  refine mul_nonneg hh (add_nonneg (Finset.sum_nonneg fun i _ => ?_)
    (Finset.sum_nonneg fun i _ => ?_))
  · exact mul_nonneg (by exact_mod_cast (radauFullAtNodes.weight_pos i).le) (sq_nonneg _)
  · exact mul_nonneg (by exact_mod_cast (radauHalvesAtNodes.weight_pos i).le) (sq_nonneg _)

def WindowWaves.reserve (w : WindowWaves E) (h : ℝ) : ℝ :=
  stageEnergy h w.incomingL w.incomingR

def WindowWaves.deposit (w : WindowWaves E) (h : ℝ) : ℝ :=
  stageEnergy h w.outgoingL w.outgoingR

theorem WindowWaves.reserve_nonneg (w : WindowWaves E) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ w.reserve h := stageEnergy_nonneg hh _ _

theorem WindowWaves.deposit_nonneg (w : WindowWaves E) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ w.deposit h := stageEnergy_nonneg hh _ _

private theorem abs_sqNorm_sub_le {x y : E} {U δ : ℝ}
    (href : ‖y‖ ≤ U) (err : ‖x - y‖ ≤ δ) :
    |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ 2 * U * δ + δ ^ 2 := by
  have hx : ‖x‖ ≤ U + δ := calc
    ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
    _ ≤ _ := by linarith only [err, href]
  have hδ : 0 ≤ δ := (norm_nonneg _).trans err
  rw [show ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ - ‖y‖) * (‖x‖ + ‖y‖) by ring,
    abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc
    _ ≤ δ * (2 * U + δ) :=
      mul_le_mul ((abs_norm_sub_norm_le x y).trans err) (by linarith only [hx, href])
        (add_nonneg (norm_nonneg _) (norm_nonneg _)) hδ
    _ = _ := by ring

private theorem stage_sq_error {h U k : ℝ} {x y : E} (hh : 0 ≤ h) (hsmall : h ≤ 1 / 1024)
    (hk : 0 ≤ k) (hks : k ≤ 2720) (href : ‖y‖ ≤ U) (err : ‖x - y‖ ≤ k * U * h ^ 3) :
    |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ (2 * k + 1) * (U ^ 2 * h ^ 3) := by
  have hcoef : k ^ 2 * h ^ 3 ≤ 1 := calc
    _ ≤ 2720 ^ 2 * (1 / 1024) ^ 3 :=
      mul_le_mul (pow_le_pow_left₀ hk hks 2) (pow_le_pow_left₀ hh hsmall 3) (by positivity) (by positivity)
    _ ≤ _ := by norm_num
  have hscaled := mul_le_mul_of_nonneg_left hcoef (show 0 ≤ U ^ 2 * h ^ 3 by positivity)
  refine (abs_sqNorm_sub_le href err).trans ?_
  nlinarith only [hscaled]

/-- Compare the incoming and outgoing energies to opposite-grid samples of the same
reference signals. The common coarse quadrature gives the leading reservation term. -/
theorem WindowWaves.budget_bounds (w : WindowWaves E) {U h : ℝ}
    (hU : 0 ≤ U) (hh : 0 ≤ h) (hsmall : h ≤ 1 / 1024)
    (refL refR : ℝ → E)
    (energy : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖refL θ‖ ^ 2 + ‖refR θ‖ ^ 2 ≤ U ^ 2)
    (pL pR : Quadratic)
    (quadL : ∀ θ ∈ Set.Icc (0 : ℝ) 1, |‖refL θ‖ ^ 2 - pL.eval θ| ≤ 40 * U ^ 2 * h ^ 3)
    (quadR : ∀ θ ∈ Set.Icc (0 : ℝ) 1, |‖refR θ‖ ^ 2 - pR.eval θ| ≤ 40 * U ^ 2 * h ^ 3)
    (inL : ∀ i, ‖w.incomingL i - refR (coarseNode i)‖ ≤ 2720 * U * h ^ 3)
    (inR : ∀ i, ‖w.incomingR i - refL (fineNode i)‖ ≤ 2720 * U * h ^ 3)
    (outL : ∀ i, ‖w.outgoingL i - refL (coarseNode i)‖ ≤ 2200 * U * h ^ 3)
    (outR : ∀ i, ‖w.outgoingR i - refR (fineNode i)‖ ≤ 2200 * U * h ^ 3) :
    w.reserve h ≤ U ^ 2 * h * (1 + (171 / 8 + 4 * 2831) * h ^ 3 + 2 * 2831 ^ 2 * h ^ 6) ∧
      |w.deposit h - w.reserve h| ≤ 21032 * U ^ 2 * h ^ 4 := by
  let A := U ^ 2 * h ^ 3
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let l := fun θ => ‖refL θ‖ ^ 2
  let r := fun θ => ‖refR θ‖ ^ 2
  let lCoarse := coarseQuadrature l
  let rCoarse := coarseQuadrature r
  let lFine := fineQuadrature l
  let rFine := fineQuadrature r
  let inCoarse := stageMean radauFullAtNodes (fun i => ‖w.incomingL i‖ ^ 2)
  let inFine := stageMean radauHalvesAtNodes (fun i => ‖w.incomingR i‖ ^ 2)
  let outCoarse := stageMean radauFullAtNodes (fun i => ‖w.outgoingL i‖ ^ 2)
  let outFine := stageMean radauHalvesAtNodes (fun i => ‖w.outgoingR i‖ ^ 2)
  have ampL (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : ‖refL θ‖ ≤ U :=
    le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans (energy θ hθ)) hU
  have ampR (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : ‖refR θ‖ ≤ U :=
    le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans (energy θ hθ)) hU
  have hic : |inCoarse - rCoarse| ≤ 5441 * A :=
    stageMean_abs_sub_le _ coarseMean_one fun i => by
      simpa [A, r, show (2 : ℝ) * 2720 + 1 = 5441 by norm_num] using
        stage_sq_error hh hsmall (by norm_num : (0 : ℝ) ≤ 2720) le_rfl (ampR _ (coarseNode_interval i)) (inL i)
  have hif : |inFine - lFine| ≤ 5441 * A :=
    stageMean_abs_sub_le _ fineMean_one fun i => by
      simpa [A, l, show (2 : ℝ) * 2720 + 1 = 5441 by norm_num] using
        stage_sq_error hh hsmall (by norm_num : (0 : ℝ) ≤ 2720) le_rfl (ampL _ (fineNode_interval i)) (inR i)
  have hoc : |outCoarse - lCoarse| ≤ 4401 * A :=
    stageMean_abs_sub_le _ coarseMean_one fun i => by
      simpa [A, l, show (2 : ℝ) * 2200 + 1 = 4401 by norm_num] using
        stage_sq_error hh hsmall (by norm_num : (0 : ℝ) ≤ 2200) (by norm_num) (ampL _ (coarseNode_interval i)) (outL i)
  have hof : |outFine - rFine| ≤ 4401 * A :=
    stageMean_abs_sub_le _ fineMean_one fun i => by
      simpa [A, r, show (2 : ℝ) * 2200 + 1 = 4401 by norm_num] using
        stage_sq_error hh hsmall (by norm_num : (0 : ℝ) ≤ 2200) (by norm_num) (ampR _ (fineNode_interval i)) (outR i)
  have hgridL : |lFine - lCoarse| ≤ 2 * (40 * A) :=
    reference_grid_error l pL _ (by simpa [l, A, mul_assoc] using quadL)
  have hgridR : |rFine - rCoarse| ≤ 2 * (40 * A) :=
    reference_grid_error r pR _ (by simpa [r, A, mul_assoc] using quadR)
  have hcommon : lCoarse + rCoarse ≤ U ^ 2 := by
    change stageMean radauFullAtNodes _ + stageMean radauFullAtNodes _ ≤ _
    rw [← stageMean_add]
    exact (stageMean_mono _ (fun i => energy _ (coarseNode_interval i))).trans
      (stageMean_const _ coarseMean_one _).le
  have hincoming :
      |(inCoarse + inFine) - (rCoarse + lFine)| ≤ 2 * (5441 * A) := by
    rw [show (inCoarse + inFine) - (rCoarse + lFine) =
      (inCoarse - rCoarse) + (inFine - lFine) by ring]
    exact (abs_add_le _ _).trans (by linarith only [hic, hif])
  have houtgoing :
      |(outCoarse + outFine) - (lCoarse + rFine)| ≤ 2 * (4401 * A) := by
    rw [show (outCoarse + outFine) - (lCoarse + rFine) =
      (outCoarse - lCoarse) + (outFine - rFine) by ring]
    exact (abs_add_le _ _).trans (by linarith only [hoc, hof])
  have hreferenceWork :
      |(lCoarse + rFine) - (rCoarse + lFine)| ≤ 160 * A := by
    rw [show (lCoarse + rFine) - (rCoarse + lFine) =
      (rFine - rCoarse) - (lFine - lCoarse) by ring]
    calc
      _ ≤ |rFine - rCoarse| + |-(lFine - lCoarse)| := by
        rw [sub_eq_add_neg (rFine - rCoarse)]
        exact abs_add_le _ _
      _ ≤ _ := by rw [abs_neg]; linarith only [hgridL, hgridR]
  have hreserve : inCoarse + inFine ≤ U ^ 2 + 10962 * A := by
    linarith only [(le_abs_self _).trans hincoming, (le_abs_self _).trans hgridL, hcommon]
  have hwork : |(outCoarse + outFine) - (inCoarse + inFine)| ≤ 21032 * A := by
    calc
      _ ≤ |(outCoarse + outFine) - (lCoarse + rFine)| +
          |(lCoarse + rFine) - (inCoarse + inFine)| := abs_sub_le _ _ _
      _ ≤ _ := by
        have htail := abs_sub_le (lCoarse + rFine) (rCoarse + lFine) (inCoarse + inFine)
        rw [abs_sub_comm (rCoarse + lFine) (inCoarse + inFine)] at htail
        linarith only [htail, houtgoing, hreferenceWork, hincoming, hA]
  constructor
  · change h * (inCoarse + inFine) ≤ _
    calc
      _ ≤ h * (U ^ 2 + 10962 * A) := mul_le_mul_of_nonneg_left hreserve hh
      _ = U ^ 2 * h * (1 + 10962 * h ^ 3) := by dsimp [A]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [pow_nonneg hh 3, pow_nonneg hh 6]
  · change |h * (outCoarse + outFine) - h * (inCoarse + inFine)| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg hh]
    exact (mul_le_mul_of_nonneg_left hwork hh).trans_eq (by dsimp [A]; ring)

variable [InnerProductSpace ℝ E]

/-- The terms of degree at most two in the squared vector Taylor polynomial, with
physical offset equal to the macro length times the dimensionless time. -/
def sqNormQuadratic (h : ℝ) (a b c : E) : Quadratic :=
  ⟨‖a‖ ^ 2, 2 * ⟪a, b⟫_ℝ * h, (‖b‖ ^ 2 + 2 * ⟪a, c⟫_ℝ) * h ^ 2⟩

theorem sqNormQuadratic_error {h U θ : ℝ} {a b c u : E}
    (hU : 0 ≤ U) (hh : 0 ≤ h) (hsmall : h ≤ 1 / 1024) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (ha : ‖a‖ ≤ U) (hb : ‖b‖ ≤ 3 * U) (hc : ‖c‖ ≤ 9 / 2 * U)
    (remainder : ‖u - (a + (h * θ) • b + (h * θ) ^ 2 • c)‖ ≤ 5 * U * h ^ 3) :
    |‖u‖ ^ 2 - (sqNormQuadratic h a b c).eval θ| ≤ 40 * U ^ 2 * h ^ 3 := by
  let s := h * θ
  let P := a + s • b + s ^ 2 • c
  have hs : 0 ≤ s := mul_nonneg hh hθ.1
  have hsh : s ≤ h := mul_le_of_le_one_right hh hθ.2
  have hsSmall : s ≤ 1 / 1024 := hsh.trans hsmall
  have hpNorm : ‖P‖ ≤ 11 / 10 * U := calc
    ‖P‖ ≤ ‖a‖ + s * ‖b‖ + s ^ 2 * ‖c‖ := calc
      ‖P‖ ≤ ‖a‖ + ‖s • b‖ + ‖s ^ 2 • c‖ :=
        (norm_add_le (a + s • b) (s ^ 2 • c)).trans (add_le_add (norm_add_le a (s • b)) le_rfl)
      _ = _ := by rw [norm_smul_of_nonneg hs, norm_smul_of_nonneg (sq_nonneg s)]
    _ ≤ U + s * (3 * U) + s ^ 2 * (9 / 2 * U) :=
      add_le_add (add_le_add ha (mul_le_mul_of_nonneg_left hb hs))
        (mul_le_mul_of_nonneg_left hc (sq_nonneg s))
    _ ≤ U + (1 / 1024) * (3 * U) + (1 / 1024) ^ 2 * (9 / 2 * U) :=
      add_le_add
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hsSmall (show 0 ≤ 3 * U by positivity)))
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hsSmall 2) (by positivity))
    _ ≤ _ := by linarith only [hU]
  have hperturb : |‖u‖ ^ 2 - ‖P‖ ^ 2| ≤ 12 * U ^ 2 * h ^ 3 := by
    have hcoef : 25 * h ^ 3 ≤ 1 := calc
      _ ≤ 25 * (1 / 1024) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hsmall 3) (by norm_num)
      _ ≤ _ := by norm_num
    have hscaled := mul_le_mul_of_nonneg_left hcoef (show 0 ≤ U ^ 2 * h ^ 3 by positivity)
    refine (abs_sqNorm_sub_le hpNorm remainder).trans ?_
    nlinarith only [hscaled]
  have hpolynomial : ‖P‖ ^ 2 - (sqNormQuadratic h a b c).eval θ =
      2 * s ^ 3 * ⟪b, c⟫_ℝ + s ^ 4 * ‖c‖ ^ 2 := by
    dsimp only [P, sqNormQuadratic, Quadratic.eval]
    rw [norm_add_sq_real, norm_add_sq_real]
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hs, abs_sq]
    dsimp only [s]
    ring
  have hcross : |2 * s ^ 3 * ⟪b, c⟫_ℝ| ≤ 27 * U ^ 2 * h ^ 3 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * s ^ 3 by positivity)]
    calc
      _ ≤ (2 * h ^ 3) * ((3 * U) * (9 / 2 * U)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hsh 3) (by norm_num))
          ((abs_real_inner_le_norm _ _).trans (mul_le_mul hb hc (norm_nonneg _) (by positivity)))
          (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hquartic : |s ^ 4 * ‖c‖ ^ 2| ≤ U ^ 2 * h ^ 3 := by
    rw [abs_of_nonneg (show 0 ≤ s ^ 4 * ‖c‖ ^ 2 by positivity)]
    calc
      s ^ 4 * ‖c‖ ^ 2 = (s ^ 3 * s) * ‖c‖ ^ 2 := by ring
      _ ≤ (h ^ 3 * (1 / 1024)) * ((9 / 2) * U) ^ 2 :=
        mul_le_mul (mul_le_mul (pow_le_pow_left₀ hs hsh 3) hsSmall hs (by positivity))
          (pow_le_pow_left₀ (norm_nonneg _) hc 2) (sq_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith only [show 0 ≤ U ^ 2 * h ^ 3 by positivity]
  calc
    _ ≤ |‖u‖ ^ 2 - ‖P‖ ^ 2| + |‖P‖ ^ 2 - (sqNormQuadratic h a b c).eval θ| := abs_sub_le _ _ _
    _ ≤ _ := by
      rw [hpolynomial]
      linarith only [hperturb, hcross, hquartic,
        abs_add_le (2 * s ^ 3 * ⟪b, c⟫_ℝ) (s ^ 4 * ‖c‖ ^ 2)]

/-- info: 'Navier.Semantics.RadauReserveTail.WindowWaves.budget_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WindowWaves.budget_bounds

/-- info: 'Navier.Semantics.RadauReserveTail.sqNormQuadratic_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sqNormQuadratic_error

end

end Navier.Semantics.RadauReserveTail
