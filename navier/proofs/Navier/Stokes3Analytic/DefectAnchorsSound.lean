import Navier.Stokes3Analytic.DefectAnchors
import Navier.Stokes3Analytic.DefectBoundsSound
import Navier.Stokes3Analytic.CoerciveTransfer

/-! `checkAnchors` bounds the distance of the recorded curve to the anchor centres.

`anchors_spec : buildFrame R = some F -> checkAnchors F as = true ->` the anchors cover every
cell `c < C`, and for every anchor `A`, `A.boundary <= C` and on every closed cell `c` it covers
`H₀(curve t - control A.boundary 0) <= A.delta`, `H₀ = H 0 fixtureLengths`. On cell `c` the
difference is the Bernstein combination of the control differences (`poly_sub_control`, from
`bp_sum`), so a weighted sum over `s0` is at most the largest control's signed-row sum
(`wsum_bern_le`, nonnegative weights summing to one); the row gap is at most `(2^e/d) gapAt/2^32`
(`norm_rv_gap`, from `sqrt_le_sqUp`) and `|kappa|` at most the row weight over `wD` (`qFine_spec`).

`coercive_of_anchors`: with `checkAll F = true` (for `0 < h` and `solOk`), coercivity of every
anchor centre `control j 0` at a level `lev A` gives, on every cell, coercivity of the curve at
`lev A - A.delta/2` for a covering anchor (`coercive_translate`), and `coercive_curve_of_anchors`
at any `a` below every floor. -/

namespace Navier.Stokes3Analytic.BernsteinDefect

open Finset Lattice Energy TubeEnergy BRecord

/-! ### Folds and tiles -/

theorem foldl_add (f : ℕ → ℕ) (n : ℕ) :
    (List.range n).foldl (fun s r => s + f r) 0 = ∑ r ∈ range n, f r := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih]; simp [sum_range_succ]

theorem le_foldl_max (f : ℕ → ℕ) : ∀ (l : List ℕ) (m : ℕ),
    m ≤ l.foldl (fun m k => max m (f k)) m ∧ ∀ k ∈ l, f k ≤ l.foldl (fun m k => max m (f k)) m := by
  intro l
  induction l with
  | nil => intro m; simp
  | cons x l ih =>
    intro m
    obtain ⟨h1, h2⟩ := ih (max m (f x))
    simp only [List.foldl_cons]
    refine ⟨le_trans (le_max_left _ _) h1, fun k hk => ?_⟩
    rcases List.mem_cons.1 hk with rfl | hk
    · exact le_trans (le_max_right _ _) h1
    · exact h2 k hk

/-- Tiling anchors cover every cell. -/
theorem tiles_cover {C : ℕ} : ∀ {as : List Anchor} {n : ℕ}, tiles C n as = true →
    ∀ c, n ≤ c → c < C → ∃ A ∈ as, A.first ≤ c ∧ c < A.stop := by
  intro as
  induction as with
  | nil =>
    intro n h c hn hc
    simp only [tiles, beq_iff_eq] at h
    omega
  | cons A as ih =>
    intro n h c hn hc
    simp only [tiles, Bool.and_eq_true, beq_iff_eq] at h
    by_cases hs : c < A.stop
    · exact ⟨A, List.mem_cons_self, by omega, hs⟩
    · obtain ⟨A', hA', h1, h2⟩ := ih h.2 c (by omega) hc
      exact ⟨A', List.mem_cons_of_mem _ hA', h1, h2⟩

namespace BRecord

variable (B : BRecord)

/-! ### The difference to a centre -/

theorem sfield_sub (A A' : ℕ → ℕ → ℝ) :
    B.sfield A - B.sfield A' = B.sfield (fun r a => A r a - A' r a) := by
  funext μ
  ext a
  simp only [Pi.sub_apply, PiLp.sub_apply, sfield_apply, B.sre_sub]
  push_cast
  ring

/-- On a cell, the curve minus a control is the Bernstein combination of the differences. -/
theorem poly_sub_control (c b : ℕ) (s : ℝ) : B.poly c s - B.control b 0 =
    B.sfield (fun r a => ∑ k ∈ range 7, bp 6 k s * (B.amp c k r a - B.amp b 0 r a)) := by
  rw [poly, control, sfield_sub]
  congr 1
  funext r a
  simp only [pamp, mul_sub, sum_sub_distrib, ← sum_mul, bp_sum 6 s, one_mul]

theorem norm_rv_bern_le (A : ℕ → ℕ → ℕ → ℝ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (r : ℕ) :
    ‖rv (fun r a => ∑ k ∈ range 7, bp 6 k s * A k r a) r‖ ≤
      ∑ k ∈ range 7, bp 6 k s * ‖rv (A k) r‖ := by
  have e : rv (fun r a => ∑ k ∈ range 7, bp 6 k s * A k r a) r =
      ∑ k ∈ range 7, bp 6 k s • rv (A k) r := by
    ext a
    simp [rv, WithLp.ofLp_sum, Finset.sum_apply]
  rw [e]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (bp_nonneg hs)]

/-- A weighted sum over `s0` of a Bernstein combination is at most the largest control's
signed-row sum. -/
theorem wsum_bern_le (g : Mode → ℝ) (hg : ∀ μ, 0 ≤ g μ) (G : ℕ → ℝ)
    (hG : ∀ i < 2 * B.R, g (toMode (B.sig i)) ≤ G (B.base i)) (A : ℕ → ℕ → ℕ → ℝ) {M : ℝ}
    (hM : ∀ k < 7, ∑ i ∈ range (2 * B.R), G (B.base i) * ‖rv (A k) (B.base i)‖ ≤ M)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∑ μ ∈ B.s0, g μ * ‖B.sfield (fun r a => ∑ k ∈ range 7, bp 6 k s * A k r a) μ‖ ≤ M := by
  set P : ℕ → ℕ → ℝ := fun r a => ∑ k ∈ range 7, bp 6 k s * A k r a
  have hmem : ∀ i ∈ range (2 * B.R), toMode (B.sig i) ∈ B.s0 := fun i hi =>
    mem_image.2 ⟨i, hi, rfl⟩
  calc ∑ μ ∈ B.s0, g μ * ‖B.sfield P μ‖
      ≤ ∑ μ ∈ B.s0, g μ * ∑ i ∈ range (2 * B.R),
          if toMode (B.sig i) = μ then ‖rv P (B.base i)‖ else 0 :=
        sum_le_sum fun μ _ => mul_le_mul_of_nonneg_left (B.norm_sfield_le _ μ) (hg μ)
    _ = ∑ i ∈ range (2 * B.R), g (toMode (B.sig i)) * ‖rv P (B.base i)‖ := by
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i hi => ?_
        simp_rw [mul_ite, mul_zero]
        rw [sum_ite_eq (B.s0) (toMode (B.sig i)), if_pos (hmem i hi)]
    _ ≤ ∑ i ∈ range (2 * B.R), G (B.base i) * ∑ k ∈ range 7, bp 6 k s * ‖rv (A k) (B.base i)‖ :=
        sum_le_sum fun i hi => mul_le_mul (hG i (mem_range.1 hi)) (norm_rv_bern_le A hs _)
          (norm_nonneg _) ((hg _).trans (hG i (mem_range.1 hi)))
    _ = ∑ k ∈ range 7, bp 6 k s * ∑ i ∈ range (2 * B.R), G (B.base i) * ‖rv (A k) (B.base i)‖ := by
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
    _ ≤ ∑ k ∈ range 7, bp 6 k s * M :=
        sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hM k (mem_range.1 hk)) (bp_nonneg hs)
    _ = M := by rw [← sum_mul, bp_sum 6 s, one_mul]

/-- The row gap: `|amp c k r - amp b 0 r| <= (2^e/d) gapAt/2^32`. -/
theorem norm_rv_gap (b c k r : ℕ) :
    ‖rv (fun r a => B.amp c k r a - B.amp b 0 r a) r‖ ≤
      B.sigma * (gapAt B b c k r : ℝ) / 4294967296 := by
  have hs := B.sigma_nonneg
  rw [EuclideanSpace.norm_eq]
  simp only [rv, PiLp.toLp_apply, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, amp, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  set n : ℕ := (B.mant c k r 0 - B.mant b 0 r 0).natAbs * (B.mant c k r 0 - B.mant b 0 r 0).natAbs +
    (B.mant c k r 1 - B.mant b 0 r 1).natAbs * (B.mant c k r 1 - B.mant b 0 r 1).natAbs +
    (B.mant c k r 2 - B.mant b 0 r 2).natAbs * (B.mant c k r 2 - B.mant b 0 r 2).natAbs with hn
  have hsum : (B.sigma * B.mant c k r 0 - B.sigma * B.mant b 0 r 0) ^ 2 +
      (B.sigma * B.mant c k r 1 - B.sigma * B.mant b 0 r 1) ^ 2 +
      (B.sigma * B.mant c k r 2 - B.sigma * B.mant b 0 r 2) ^ 2 = B.sigma ^ 2 * (n : ℝ) := by
    rw [hn]
    push_cast [Nat.cast_natAbs, Int.cast_abs]
    simp only [abs_mul_abs_self]
    ring
  rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs]
  have key : Real.sqrt n ≤ (gapAt B b c k r : ℝ) / 4294967296 := by
    have h := sqrt_le_sqUp (n * 2 ^ 64)
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      show ((2 ^ 64 : ℕ) : ℝ) = (4294967296 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)] at h
    rw [le_div_iff₀ (by norm_num)]
    unfold gapAt
    simp only [mantW_eq]
    exact h
  calc B.sigma * Real.sqrt n ≤ B.sigma * ((gapAt B b c k r : ℝ) / 4294967296) :=
        mul_le_mul_of_nonneg_left key hs
    _ = _ := by ring

/-- `|kappa_l| <= qFine l`. -/
theorem qFine_spec (l : Z3) : ‖kappa fixtureLengths (toMode l)‖ ≤ qFine l := by
  have hn := nn_nonneg l
  have e : (((nn l).toNat : ℕ) : ℝ) = (nn l : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn
  have hk : ‖kappa fixtureLengths (toMode l)‖ = Real.pi / 15 * Real.sqrt (nn l) := by
    rw [← Real.sqrt_sq (norm_nonneg _), kappa_sq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity)]
    simp [problem]
  have h1 := sqrt_le_sqUp ((nn l).toNat * 2 ^ 128)
  rw [Nat.cast_mul, e, Real.sqrt_mul (by exact_mod_cast hn),
    show (((2 ^ 128 : ℕ) : ℝ)) = 18446744073709551616 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)] at h1
  have h2 := SchurReplay.lt_piHi
  have h3 : 0 ≤ Real.sqrt (nn l) := Real.sqrt_nonneg _
  rw [hk, qFine]
  push_cast
  calc Real.pi / 15 * Real.sqrt (nn l) ≤ (SchurReplay.piHi : ℝ) / 15 * Real.sqrt (nn l) := by
        gcongr
    _ ≤ (SchurReplay.piHi : ℝ) / 15 * (sqUp ((nn l).toNat * 2 ^ 128) : ℝ) /
          18446744073709551616 := by
        rw [mul_div_assoc]
        gcongr
        · linarith [Real.pi_pos]
        · rw [le_div_iff₀ (by norm_num)]; exact h1

theorem anchorWeights_spec {r : ℕ} (hr : r < B.R) :
    ‖kappa fixtureLengths (toMode (B.row r))‖ ≤ ((anchorWeights B).getD r 0 : ℝ) / wD := by
  have hD : 0 < wD := by unfold wD; positivity
  simp only [anchorWeights]
  rw [getD_ofFn _ _ hr]
  exact (qFine_spec _).trans (upNat_spec _ hD)

theorem gapScale_cast : ((gapScale B : ℚ) : ℝ) = 2 * B.sigma / ((wD : ℝ) * 4294967296) := by
  simp only [gapScale]
  push_cast
  rw [sigmaQ_cast]
  rfl

/-- The signed-row sum of one control's differences. -/
theorem ctrl_sum_le (w : Array ℕ) (b c k : ℕ) :
    ∑ i ∈ range (2 * B.R), (w.getD (B.base i) 0 : ℝ) / wD *
        ‖rv (fun r a => B.amp c k r a - B.amp b 0 r a) (B.base i)‖ ≤
      (gapScale B : ℝ) * (ctrlGap B w b c k : ℝ) := by
  have hD : (0 : ℝ) < wD := by unfold wD; positivity
  have step : ∀ i ∈ range (2 * B.R), (w.getD (B.base i) 0 : ℝ) / wD *
      ‖rv (fun r a => B.amp c k r a - B.amp b 0 r a) (B.base i)‖ ≤
        (w.getD (B.base i) 0 : ℝ) / wD * (B.sigma * (gapAt B b c k (B.base i) : ℝ) / 4294967296) :=
    fun i _ => mul_le_mul_of_nonneg_left (B.norm_rv_gap _ _ _ _) (div_nonneg (Nat.cast_nonneg _) hD.le)
  refine (sum_le_sum step).trans (le_of_eq ?_)
  rw [B.sum_base (fun r => (w.getD r 0 : ℝ) / wD *
    (B.sigma * (gapAt B b c k r : ℝ) / 4294967296)), gapScale_cast, ctrlGap, foldl_add,
    Nat.cast_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [Nat.cast_mul]
  ring

theorem ctrlGap_le (w : Array ℕ) (b c : ℕ) {k : ℕ} (hk : k < 7) :
    (ctrlGap B w b c k : ℝ) ≤ (cellGap B w b c : ℝ) := by
  exact_mod_cast (le_foldl_max _ (List.range 7) 0).2 k (List.mem_range.2 hk)

theorem gapScale_nonneg : (0 : ℝ) ≤ (gapScale B : ℝ) := by
  rw [gapScale_cast]
  have := B.sigma_nonneg
  unfold wD
  positivity

/-- One cell within its anchor's bound. -/
theorem cellNear_spec (hh : 0 < (B.h : ℝ)) {A : Anchor} {c : ℕ} (hc : c < B.cells)
    (hn : cellNear B (anchorWeights B) A c = true) {t : ℝ}
    (ht : t ∈ Set.Icc (B.τ c) (B.τ (c + 1))) :
    H 0 fixtureLengths (B.curve t - B.control A.boundary 0) ≤ A.delta := by
  have hs := B.coord_mem hh ht
  rw [B.curve_eq hh hc ht, B.poly_sub_control, H_zero_eq_sum (B.sfield_finite _)]
  have hM : ∀ k < 7, ∑ i ∈ range (2 * B.R), ((anchorWeights B).getD (B.base i) 0 : ℝ) / wD *
      ‖rv (fun r a => B.amp c k r a - B.amp A.boundary 0 r a) (B.base i)‖ ≤
        (gapScale B : ℝ) * (cellGap B (anchorWeights B) A.boundary c : ℝ) := fun k hk =>
    (B.ctrl_sum_le _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (B.ctrlGap_le _ _ _ hk) B.gapScale_nonneg)
  have hG : ∀ i < 2 * B.R, ‖kappa fixtureLengths (toMode (B.sig i))‖ ≤
      ((anchorWeights B).getD (B.base i) 0 : ℝ) / wD := fun i hi => by
    rw [B.norm_kappa_sig]
    exact B.anchorWeights_spec (B.base_lt hi)
  have hd : (gapScale B : ℝ) * (cellGap B (anchorWeights B) A.boundary c : ℝ) ≤ A.delta := by
    simp only [cellNear, decide_eq_true_eq] at hn
    exact_mod_cast hn
  exact (B.wsum_bern_le (fun μ => ‖kappa fixtureLengths μ‖) (fun _ => norm_nonneg _)
    (fun r => ((anchorWeights B).getD r 0 : ℝ) / wD) hG
    (fun k r a => B.amp c k r a - B.amp A.boundary 0 r a) hM hs).trans hd

end BRecord

theorem checkAnchors_iff (F : Frame) (as : List Anchor) :
    checkAnchors F as = true ↔ tiles F.record.cells 0 as = true ∧
      ∀ A ∈ as, anchorShape F.record.cells A = true ∧ ∀ c, A.first ≤ c → c < A.stop →
        cellNear F.record (anchorWeights F.record) A c = true := by
  unfold checkAnchors anchorOk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range']
  refine and_congr Iff.rfl (forall₂_congr fun A _ => and_congr Iff.rfl ⟨fun h c h1 h2 => ?_,
    fun h c ⟨i, hi, e⟩ => h c (by omega) (by omega)⟩)
  · exact h c ⟨c - A.first, by omega, by omega⟩

/-- The anchors cover the cells, and on every cell an anchor covers the curve is within its
`delta` of its centre in `H₀`. -/
theorem anchors_spec {R : BRecord} {F : Frame} (hF : buildFrame R = some F) {as : List Anchor}
    (h : checkAnchors F as = true) :
    (∀ c < R.cells, ∃ A ∈ as, A.first ≤ c ∧ c < A.stop) ∧
      ∀ A ∈ as, A.boundary ≤ R.cells ∧ ∀ c, A.first ≤ c → c < A.stop →
        ∀ t ∈ Set.Icc (R.τ c) (R.τ (c + 1)),
          H 0 fixtureLengths (R.curve t - R.control A.boundary 0) ≤ A.delta := by
  obtain ⟨lk, Hf⟩ := frame_facts hF
  obtain ⟨-, -, hh, -⟩ := R.pre_facts Hf.pre
  have hh' : (0 : ℝ) < R.h := by exact_mod_cast hh
  rw [checkAnchors_iff, Hf.record] at h
  obtain ⟨ht, hA⟩ := h
  refine ⟨fun c hc => tiles_cover ht c (Nat.zero_le _) hc, fun A hm => ?_⟩
  obtain ⟨hs, hn⟩ := hA A hm
  simp only [anchorShape, Bool.and_eq_true, decide_eq_true_eq] at hs
  exact ⟨hs.2, fun c h1 h2 t ht' => R.cellNear_spec hh' (by omega) (hn c h1 h2) ht'⟩

namespace BRecord

variable (B : BRecord)

/-- An anchor centre `control j 0`, `j <= C`, is solenoidal. -/
theorem control_solenoidal (hsol : ∀ c < B.cells, B.solOk c = true) {b : ℕ} (hb : b ≤ B.cells)
    (h0 : 0 < B.cells) : Solenoidal fixtureLengths (B.control b 0) := by
  rcases Nat.lt_or_ge b B.cells with hlt | hge
  · exact B.sfield_solenoidal _ fun r hr => B.amp_solenoidal (hsol b hlt) (by norm_num) hr
  · obtain ⟨c, hc⟩ : ∃ c, B.cells = c + 1 := ⟨B.cells - 1, by omega⟩
    have hbc : b = c + 1 := by omega
    rw [hbc, control, amp_join]
    exact B.sfield_solenoidal _ fun r hr => B.amp_solenoidal (hsol c (by omega)) (by norm_num) hr

end BRecord

/-- Coercivity along the curve from coercive anchor centres: on every cell `c` a covering anchor
`A` gives `Coercive (curve t) (lev A - A.delta/2)`. -/
theorem coercive_of_anchors {ν : ℝ} {Λ : AddSubgroup Mode} {R : BRecord} {F : Frame}
    (hF : buildFrame R = some F) (h_defect : checkAll F = true) {as : List Anchor}
    (h : checkAnchors F as = true) {lev : Anchor → ℝ}
    (hcoer : ∀ A ∈ as, Coercive ν fixtureLengths Λ (R.control A.boundary 0) (lev A)) :
    ∀ c < R.cells, ∃ A ∈ as, A.first ≤ c ∧ c < A.stop ∧
      ∀ t ∈ Set.Icc (R.τ c) (R.τ (c + 1)),
        Coercive ν fixtureLengths Λ (R.curve t) (lev A - A.delta / 2) := by
  obtain ⟨hh, -, hsol, -⟩ := frame_record hF h_defect
  obtain ⟨cover, near⟩ := anchors_spec hF h
  have ref := R.curve_reference hh hsol
  intro c hc
  obtain ⟨A, hA, h1, h2⟩ := cover c hc
  obtain ⟨hb, hd⟩ := near A hA
  refine ⟨A, hA, h1, h2, fun t ht => ?_⟩
  exact coercive_translate (R.sfield_finite (R.amp A.boundary 0)) (ref.finite t)
    (R.control_solenoidal hsol hb (by omega)) (ref.solenoidal t ((R.curve_cell hh hc).sub ht))
    (hcoer A hA) (hd c h1 h2 t ht)

/-- `coercive_of_anchors` at a level `a` below every floor `lev A - A.delta/2`. -/
theorem coercive_curve_of_anchors {ν a : ℝ} {Λ : AddSubgroup Mode} {R : BRecord} {F : Frame}
    (hF : buildFrame R = some F) (h_defect : checkAll F = true) {as : List Anchor}
    (h : checkAnchors F as = true) {lev : Anchor → ℝ}
    (hcoer : ∀ A ∈ as, Coercive ν fixtureLengths Λ (R.control A.boundary 0) (lev A))
    (floor : ∀ A ∈ as, a ≤ lev A - A.delta / 2) :
    ∀ c < R.cells, ∀ t ∈ Set.Icc (R.τ c) (R.τ (c + 1)), Coercive ν fixtureLengths Λ (R.curve t) a := by
  intro c hc t ht
  obtain ⟨A, hA, -, -, hco⟩ := coercive_of_anchors hF h_defect h hcoer c hc
  exact (hco t ht).mono (floor A hA)

end Navier.Stokes3Analytic.BernsteinDefect

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.tiles_cover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.tiles_cover

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.BRecord.wsum_bern_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.BRecord.wsum_bern_le

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.BRecord.norm_rv_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.BRecord.norm_rv_gap

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.BRecord.cellNear_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.BRecord.cellNear_spec

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.checkAnchors_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.checkAnchors_iff

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.anchors_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.anchors_spec

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.coercive_of_anchors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.coercive_of_anchors

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.coercive_curve_of_anchors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.coercive_curve_of_anchors

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.BRecord.qFine_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.BRecord.qFine_spec
