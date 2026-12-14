import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DirectionalMoments
import Navier.Semantics.BernsteinEnclosure

/-! Finite monomial action ledgers for directional closed-band mass. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DirectionalPolynomials

noncomputable section

open DirectionalSpectralMass (bandMass bandMass_transfer)
open DirectionalMoments (bandMass_coordinates)

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The candidate stores one vector for each power of the same physical probe. -/
def moment (q : Polynomial ℝ) (c : X) (v : ℕ → X) : ℝ :=
  ∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j * inner ℝ c (v j)

def radius (q : Polynomial ℝ) (c : X) (δ : ℕ → ℝ) : ℝ :=
  ‖c‖ * ∑ j ∈ Finset.range (q.natDegree + 1), |q.coeff j| * ∑ l ∈ Finset.range j, δ l

private theorem pow_succ_at (T : X →L[ℝ] X) (j : ℕ) (x : X) :
    (T ^ (j+1)) x = T ((T ^ j) x) := by
  rw [pow_succ']
  rfl

/-- Each deliberate action defect can accumulate on the same direction. -/
theorem action_prefix_error (T : X →L[ℝ] X) (hT : ∀ x, ‖T x‖ ≤ ‖x‖)
    (c : X) (v : ℕ → X) (δ : ℕ → ℝ) (n : ℕ) (h₀ : v 0 = c)
    (hstep : ∀ j < n, ‖T (v j) - v (j+1)‖ ≤ δ j) (j : ℕ) (hj : j ≤ n) :
    ‖(T ^ j) c - v j‖ ≤ ∑ l ∈ Finset.range j, δ l := by
  induction j with
  | zero => simp [h₀]
  | succ j ih =>
    rw [pow_succ_at, Finset.sum_range_succ]
    have htriangle := dist_triangle (T ((T^j) c)) (T (v j)) (v (j+1))
    simp only [dist_eq_norm, ← map_sub] at htriangle
    exact htriangle.trans (add_le_add ((hT _).trans (ih (Nat.le_of_succ_le hj)))
      (hstep j (Nat.lt_of_succ_le hj)))

/-- Coefficients and all preceding defects contribute to the radius of a stored moment. -/
theorem moment_error (T : X →L[ℝ] X) (hT : ∀ x, ‖T x‖ ≤ ‖x‖)
    (q : Polynomial ℝ) (c : X) (v : ℕ → X) (δ : ℕ → ℝ) (h₀ : v 0 = c)
    (hstep : ∀ j < q.natDegree, ‖T (v j) - v (j+1)‖ ≤ δ j) :
    |moment q c (fun j => (T ^ j) c) - moment q c v| ≤ radius q c δ := by
  simp only [moment, radius, ← Finset.sum_sub_distrib, ← mul_sub, ← inner_sub_right, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [abs_mul]
  have hd := action_prefix_error T hT c v δ q.natDegree h₀ hstep j (by simpa using hj)
  calc
    _ ≤ |q.coeff j| * (‖c‖ * ‖(T ^ j) c - v j‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
    _ ≤ |q.coeff j| * (‖c‖ * ∑ l ∈ Finset.range j, δ l) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (norm_nonneg _)) (abs_nonneg _)
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring

/-- A polynomial checked across the full support bounds the exact closed spectral band. -/
theorem band_mass_le_polynomial [FiniteDimensional ℝ X] (T : X →L[ℝ] X)
    (hT : T.toLinearMap.IsSymmetric)
    (hpositive : ∀ x : X, 0 ≤ inner ℝ (T x) x ∧ inner ℝ (T x) x ≤ ‖x‖ ^ 2)
    (a b : ℝ) (q : Polynomial ℝ) (c : X)
    (hq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (Set.Icc a b).indicator (fun _ => (1 : ℝ)) t ≤ q.eval t) :
    bandMass T a b c ≤ moment q c (fun j => (T ^ j) c) := by
  let n := Module.finrank ℝ X
  let e := hT.eigenvectorBasis (n := n) rfl
  let val := hT.eigenvalues (n := n) rfl
  let weight (i : Fin n) := (inner ℝ (e i) c)^2
  have he (i : Fin n) : T (e i) = val i • e i := hT.apply_eigenvectorBasis rfl i
  have hval (i : Fin n) : val i ∈ Set.Icc (0 : ℝ) 1 := by
    have h' := hpositive (e i)
    rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq,
      e.orthonormal.norm_eq_one, one_pow, mul_one] at h'
    exact h'
  have hcoord (j : ℕ) (i : Fin n) : inner ℝ (e i) ((T ^ j) c) = val i ^ j * inner ℝ (e i) c := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ_at, ← hT.apply_clm, he, real_inner_smul_left, ih, pow_succ']
      ring
  have hpower (j : ℕ) : inner ℝ c ((T ^ j) c) = ∑ i, val i ^ j * weight i := by
    rw [← e.sum_inner_mul_inner c ((T ^ j) c)]
    apply Finset.sum_congr rfl
    intro i _
    rw [hcoord, real_inner_comm (e i) c]
    unfold weight
    ring
  have heval : moment q c (fun j => (T ^ j) c) = ∑ i, q.eval (val i) * weight i := by
    simp only [moment, hpower, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [← bandMass_coordinates T hT a b c e val he, heval]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hq _ (hval i)) (sq_nonneg _)

/-- The physical compression supplies the contraction and full spectral support. -/
theorem physical_band_mass_le_candidate (U W : Submodule ℝ X)
    [U.HasOrthogonalProjection] [W.HasOrthogonalProjection] [FiniteDimensional ℝ U]
    (a b : ℝ) (q : Polynomial ℝ) (c : U) (v : ℕ → U) (δ : ℕ → ℝ) (h₀ : v 0 = c)
    (hstep : ∀ j < q.natDegree, ‖SelectedBand.physical U W (v j) - v (j+1)‖ ≤ δ j)
    (hq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (Set.Icc a b).indicator (fun _ => (1 : ℝ)) t ≤ q.eval t) :
    bandMass (SelectedBand.physical U W) a b c ≤ moment q c v + radius q c δ := by
  let T := SelectedBand.physical U W
  have hcontract (x : U) : ‖T x‖ ≤ ‖x‖ := by
    change ‖U.starProjection (W.starProjection (x : X))‖ ≤ ‖(x : X)‖
    exact (U.norm_starProjection_apply_le _).trans (W.norm_starProjection_apply_le _)
  have hpositive (x : U) : 0 ≤ inner ℝ (T x) x ∧ inner ℝ (T x) x ≤ ‖x‖ ^ 2 := by
    rw [SelectedBand.physical_energy]
    exact ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (W.norm_starProjection_apply_le (x : X)) 2⟩
  have hupper := band_mass_le_polynomial T (SelectedBand.physical_symmetric U W) hpositive a b q c hq
  have herr := (abs_le.mp (moment_error T hcontract q c v δ h₀ hstep)).2
  linarith only [hupper, herr]

/-- A registered probe enclosure and accepted action ledger give a physical mass bound. -/
theorem physical_band_mass_le_enclosed_probe (U W : Submodule ℝ X)
    [U.HasOrthogonalProjection] [W.HasOrthogonalProjection] [FiniteDimensional ℝ U]
    (a b : ℝ) (q : Polynomial ℝ) (x c : U) (v : ℕ → U) (δ : ℕ → ℝ) (h₀ : v 0 = c)
    (hstep : ∀ j < q.natDegree, ‖SelectedBand.physical U W (v j) - v (j+1)‖ ≤ δ j)
    (hq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (Set.Icc a b).indicator (fun _ => (1 : ℝ)) t ≤ q.eval t)
    {ε M : ℝ} (hprobe : ‖x-c‖ ≤ ε) (hmoment : moment q c v + radius q c δ ≤ M) :
    bandMass (SelectedBand.physical U W) a b x ≤ (Real.sqrt M + ε)^2 := by
  have h := (physical_band_mass_le_candidate U W a b q c v δ h₀ hstep hq).trans hmoment
  exact (bandMass_transfer _ a b ((sq_nonneg _).trans h) hprobe ⟨sq_nonneg _, h⟩).2

/-- An affine polynomial identity and ordered Bernstein controls certify a scalar floor. -/
theorem eval_ge_of_bernstein (q : Polynomial ℝ) {l r floor : ℝ} {n : ℕ}
    (hlr : l < r) (b : Fin (n+1) → ℝ) (hb : ∀ i, floor ≤ b i)
    (hpoly : q.comp (Polynomial.C l + Polynomial.C (r-l) * Polynomial.X) =
      ∑ i : Fin (n+1), Polynomial.C (b i) * bernsteinPolynomial ℝ n i.val)
    {t : ℝ} (ht : t ∈ Set.Icc l r) : floor ≤ q.eval t := by
  let x := (t-l)/(r-l)
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hlr.le), ?_⟩
    exact (div_le_one (sub_pos.mpr hlr)).mpr (sub_le_sub_right ht.2 l)
  have hpos : r-l ≠ 0 := sub_ne_zero.mpr hlr.ne'
  have hpoint : l + (r-l)*x = t := by dsimp [x]; field_simp; ring
  have h := congrArg (Polynomial.eval x) hpoly
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, hpoint, Polynomial.eval_finsetSum] at h
  let w (i : Fin (n+1)) := Navier.Semantics.BernsteinEnclosure.weight n i.val x
  change q.eval t = ∑ i, b i * w i at h
  have hs : (∑ i, w i) = 1 := by
    simpa [w, Finset.sum_range] using Navier.Semantics.BernsteinEnclosure.weight_sum n x
  rw [h]
  calc
    floor = ∑ i, floor * w i := by rw [← Finset.mul_sum, hs, mul_one]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hb i)
      (Navier.Semantics.BernsteinEnclosure.weight_nonneg n i.val hx)

/-- Exterior support and the closed interior window carry different floors. -/
theorem closed_band_majorant (q : Polynomial ℝ) {a b : ℝ}
    (ha : ∀ t ∈ Set.Icc (0 : ℝ) a, 0 ≤ q.eval t)
    (hab : ∀ t ∈ Set.Icc a b, 1 ≤ q.eval t)
    (hb : ∀ t ∈ Set.Icc b (1 : ℝ), 0 ≤ q.eval t) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (Set.Icc a b).indicator (fun _ => (1 : ℝ)) t ≤ q.eval t := by
  by_cases h : t ∈ Set.Icc a b
  · rw [Set.indicator_of_mem h]
    exact hab t h
  · rw [Set.indicator_of_notMem h]
    by_cases hl : a ≤ t
    · have hr : b ≤ t := le_of_not_ge (fun hr => h ⟨hl, hr⟩)
      exact hb t ⟨hr, ht.2⟩
    · exact ha t ⟨ht.1, le_of_not_ge hl⟩

/-- On the identity action, equal signed defects attain the prefix error at every degree. -/
theorem linear_drift_control (δ : ℝ) (hδ : 0 ≤ δ) (j : ℕ) :
    |(1 : ℝ) - (1 + j * δ)| = j * δ ∧
      |(1 + j * δ) - (1 + (j + 1 : ℕ) * δ)| = δ := by
  constructor
  · rw [show (1 : ℝ) - (1 + j * δ) = -(j * δ) by ring, abs_neg, abs_of_nonneg (by positivity)]
  · rw [show (1 + (j : ℝ) * δ) - (1 + (j + 1 : ℕ) * δ) = -δ by push_cast; ring,
      abs_neg, abs_of_nonneg hδ]

private theorem eval_gt_near (q : Polynomial ℝ) {x r : ℝ} (hx : r < q.eval x) :
    ∃ ε > 0, ∀ t : ℝ, dist t x < ε → r < q.eval t := by
  obtain ⟨ε, hε, hnear⟩ := Metric.continuousAt_iff.mp q.continuousAt _ (sub_pos.mpr hx)
  refine ⟨ε, hε, fun t ht => ?_⟩
  have hdist := hnear ht
  rw [Real.dist_eq] at hdist
  linarith only [neg_abs_le (q.eval t - q.eval x), hdist]

private theorem support_neighbours {x ε : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) (hε : 0 < ε) :
    ∃ l r : ℝ, l ∈ Set.Icc 0 1 ∧ r ∈ Set.Icc 0 1 ∧ l < x ∧ x < r ∧
      dist l x < ε ∧ dist r x < ε := by
  let d := min (ε/2) (min (x/2) ((1-x)/2))
  have hd : 0 < d := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hdx : d ≤ x/2 := (min_le_right ..).trans (min_le_left ..)
  have hd1 : d ≤ (1-x)/2 := (min_le_right ..).trans (min_le_right ..)
  have hdε : d ≤ ε/2 := min_le_left ..
  refine ⟨x-d, x+d, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    by linarith, by linarith, ?_, ?_⟩
  · rw [Real.dist_eq, show x-d-x = -d by ring, abs_neg, abs_of_pos hd]
    linarith
  · rw [Real.dist_eq, show x+d-x = d by ring, abs_of_pos hd]
    linarith

/-- Scalar polynomial lower certificates alone give no positive credit to exact endpoint atoms. -/
theorem minorant_endpoint (q : Polynomial ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      q.eval t ≤ (Set.Icc a b).indicator (fun _ => (1 : ℝ)) t) :
    q.eval a ≤ 0 ∧ q.eval b ≤ 0 := by
  constructor
  · by_contra! h
    obtain ⟨ε, hε, hnear⟩ := eval_gt_near q h
    obtain ⟨l, _, hl, _, hla, _, hd, _⟩ := support_neighbours ha (hab.trans_lt hb) hε
    have hzero := hq l hl
    rw [Set.indicator_of_notMem (fun h => (not_le_of_gt hla) h.1)] at hzero
    exact (not_le_of_gt (hnear l hd)) hzero
  · by_contra! h
    obtain ⟨ε, hε, hnear⟩ := eval_gt_near q h
    obtain ⟨_, r, _, hr, _, hbr, _, hd⟩ := support_neighbours (ha.trans_le hab) hb hε
    have hzero := hq r hr
    rw [Set.indicator_of_notMem (fun h => (not_le_of_gt hbr) h.2)] at hzero
    exact (not_le_of_gt (hnear r hd)) hzero

/-- Every polynomial upper certificate charges nearby exterior atoms at the closed lower cut. -/
theorem majorant_charges_exterior (q : Polynomial ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (Set.Icc a b).indicator (fun _ => (1 : ℝ)) t ≤ q.eval t) :
    ∀ η > 0, ∃ t ∈ Set.Icc (0 : ℝ) 1, t < a ∧ dist t a < η ∧ 1/2 < q.eval t := by
  have ha₁ := hab.trans_lt hb
  have hpos := hq a ⟨ha.le, ha₁.le⟩
  rw [Set.indicator_of_mem (show a ∈ Set.Icc a b from ⟨le_rfl, hab⟩)] at hpos
  obtain ⟨ε, hε, hnear⟩ := eval_gt_near q (show (1/2 : ℝ) < q.eval a by linarith)
  intro η hη
  obtain ⟨l, _, hl, _, hla, _, hd, _⟩ := support_neighbours ha ha₁ (lt_min hη hε)
  exact ⟨l, hl, hla, hd.trans_le (min_le_left ..), hnear l (hd.trans_le (min_le_right ..))⟩

/-- The total and `t(1-t)` moments can agree at any scale while the band masses
range from zero to the full probe mass. -/
theorem same_tail_different_band {m : ℝ} (hm : 0 ≤ m) :
    let c := Real.sqrt m
    let A := (1/10 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let B := (9/10 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    (inner ℝ (A c) c - ‖A c‖^2 = (9/100) * m) ∧
      (inner ℝ (B c) c - ‖B c‖^2 = (9/100) * m) ∧
      bandMass A (1/20) (2299/10000) c = m ∧ bandMass B (1/20) (2299/10000) c = 0 := by
  intro c A B
  have hc : ‖c‖^2 = m := by
    rw [Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt hm
  have hmoment {μ : ℝ} (hμ : 0 ≤ μ) :
      inner ℝ (μ • c) c - ‖μ • c‖^2 = μ * (1-μ) * m := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg hμ,
      mul_pow, hc]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · change inner ℝ ((1/10 : ℝ) • c) c - ‖(1/10 : ℝ) • c‖^2 = _
    rw [hmoment (by norm_num : (0 : ℝ) ≤ 1/10)]
    ring
  · change inner ℝ ((9/10 : ℝ) • c) c - ‖(9/10 : ℝ) • c‖^2 = _
    rw [hmoment (by norm_num : (0 : ℝ) ≤ 9/10)]
    ring
  · have hhit : c ∈ SelectedBand.space A (1/20) (2299/10000) :=
      SelectedBand.eigenspace_le A (show (1/10 : ℝ) ∈ Set.Icc (1/20) (2299/10000) by norm_num)
        (Module.End.mem_eigenspace_iff.mpr rfl)
    rw [bandMass, Submodule.starProjection_eq_self_iff.mpr hhit, hc]
  · have hmiss : SelectedBand.space B (1/20) (2299/10000) = ⊥ := by
      refine le_antisymm (iSup_le fun μ => ?_) bot_le
      intro z hz
      have he := Module.End.mem_eigenspace_iff.mp hz
      change (9/10 : ℝ) * z = (μ : ℝ) * z at he
      have hneq : (9/10 : ℝ) - μ ≠ 0 := by
        have h := μ.property.2
        norm_num at h ⊢
        linarith
      change z = 0
      exact (mul_eq_zero.mp (show ((9/10 : ℝ) - μ) * z = 0 by rw [sub_mul, he, sub_self])).resolve_left hneq
    rw [bandMass, hmiss, Submodule.starProjection_bot, zero_apply, norm_zero]
    norm_num

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DirectionalPolynomials
