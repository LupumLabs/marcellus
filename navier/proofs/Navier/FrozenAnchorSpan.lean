import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! Finite anchor spans for parameter-uniform frozen observations in the pinned cube. -/

namespace Navier.FrozenAnchorSpan

open scoped BigOperators Matrix

set_option autoImplicit false
set_option warningAsError true

section Rows

variable {ι Θ Q : Type*} [Fintype ι]

/-- The one-norm distance between rows on the interior coordinates of the cut. -/
def rowDistance (p v : ι → ℝ) : ℝ := ∑ i, |p i - v i|

@[simp]
theorem rowDistance_self (p : ι → ℝ) : rowDistance p p = 0 := by
  simp [rowDistance]

theorem rowDistance_triangle (p v w : ι → ℝ) :
    rowDistance p w ≤ rowDistance p v + rowDistance v w := by
  unfold rowDistance
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_sub_le (p i) (v i) (w i)

private theorem rowDistance_nonneg (p v : ι → ℝ) : 0 ≤ rowDistance p v :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem abs_dotProduct_sub_le (p v input : ι → ℝ) {bound : ℝ}
    (bounded : ∀ i, |input i| ≤ bound) :
    |(p - v) ⬝ᵥ input| ≤ rowDistance p v * bound := by
  unfold dotProduct rowDistance
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (bounded i) (abs_nonneg _)

/-- With the exact forcing offset, row distance measures the error on the full pinned cube. -/
theorem rowDistance_le_iff_cube (p v : ι → ℝ) (offset radius : ℝ) :
    rowDistance p v ≤ radius ↔
      ∀ input : ι → ℝ, (∀ i, |input i| ≤ 1) →
        |(p ⬝ᵥ input) + offset - ((v ⬝ᵥ input) + offset)| ≤ radius := by
  simp only [add_sub_add_right_eq_sub, ← sub_dotProduct]
  constructor
  · intro close input cube
    have upper := abs_dotProduct_sub_le p v input cube
    rw [mul_one] at upper
    exact upper.trans close
  · intro covered
    let vertex (i : ι) : ℝ := if 0 ≤ p i - v i then 1 else -1
    have cube (i : ι) : |vertex i| ≤ 1 := by
      dsimp [vertex]
      split <;> norm_num
    have term (i : ι) : (p i - v i) * vertex i = |p i - v i| := by
      dsimp [vertex]
      split_ifs with nonnegative
      · rw [mul_one, abs_of_nonneg nonnegative]
      · rw [mul_neg, mul_one, abs_of_neg (lt_of_not_ge nonnegative)]
    have attained : (p - v) ⬝ᵥ vertex = rowDistance p v :=
      Finset.sum_congr rfl fun i _ => term i
    have bound := covered vertex cube
    rw [attained, abs_of_nonneg (rowDistance_nonneg p v)] at bound
    exact bound

/-- One row space serves every parameter and query at the specified width. -/
def SharedApproximation (rows : Θ → Q → ι → ℝ) (V : Submodule ℝ (ι → ℝ)) (radius : ℝ) : Prop :=
  ∀ θ query, ∃ v : V, rowDistance (rows θ query) v ≤ radius

/-- Row distance to a measurement space, as the infimum over its approximating rows. -/
noncomputable def rowSpaceDistance (p : ι → ℝ) (V : Submodule ℝ (ι → ℝ)) : ℝ :=
  sInf (Set.range fun v : V => rowDistance p v.val)

theorem rowSpaceDistance_le {p : ι → ℝ} {V : Submodule ℝ (ι → ℝ)} (v : V) :
    rowSpaceDistance p V ≤ rowDistance p v.val := by
  refine csInf_le ⟨0, ?_⟩ ⟨v, rfl⟩
  rintro _ ⟨w, rfl⟩
  exact rowDistance_nonneg p w.val

theorem exists_rowDistance_lt_of_rowSpaceDistance_lt {p : ι → ℝ} {V : Submodule ℝ (ι → ℝ)}
    {radius : ℝ} (small : rowSpaceDistance p V < radius) :
    ∃ v : V, rowDistance p v.val < radius := by
  have nonempty : (Set.range fun v : V => rowDistance p v.val).Nonempty := ⟨_, ⟨0, rfl⟩⟩
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := exists_lt_of_csInf_lt nonempty small
  exact ⟨v, hv⟩

/-- The comparison of two interpolated rows charges only the matched endpoint errors. -/
theorem rowDistance_interpolate_le (p₀ p₁ v₀ v₁ : ι → ℝ) {fraction : ℝ}
    (lo : 0 ≤ fraction) (hi : fraction ≤ 1) :
    rowDistance ((1 - fraction) • p₀ + fraction • p₁) ((1 - fraction) • v₀ + fraction • v₁) ≤
      (1 - fraction) * rowDistance p₀ v₀ + fraction * rowDistance p₁ v₁ := by
  simp only [rowDistance, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [show (1 - fraction) * p₀ i + fraction * p₁ i - ((1 - fraction) * v₀ i + fraction * v₁ i) =
    (1 - fraction) * (p₀ i - v₀ i) + fraction * (p₁ i - v₁ i) by ring]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hi),
    abs_of_nonneg lo])

/-- Interpolation of two trace rows preserves their tolerance in a common subspace. -/
theorem interpolate_in_shared_space (V : Submodule ℝ (ι → ℝ))
    (first last : ι → ℝ) (firstApprox lastApprox : V) {fraction radius : ℝ}
    (lo : 0 ≤ fraction) (hi : fraction ≤ 1)
    (hfirst : rowDistance first firstApprox ≤ radius)
    (hlast : rowDistance last lastApprox ≤ radius) :
    ∃ v : V, rowDistance ((1 - fraction) • first + fraction • last) v ≤ radius := by
  refine ⟨(1 - fraction) • firstApprox + fraction • lastApprox,
    (rowDistance_interpolate_le first last firstApprox lastApprox lo hi).trans ?_⟩
  calc
    _ ≤ (1 - fraction) * radius + fraction * radius :=
      add_le_add (mul_le_mul_of_nonneg_left hfirst (sub_nonneg.mpr hi))
        (mul_le_mul_of_nonneg_left hlast lo)
    _ = radius := by ring

/-- Homogeneous measurements whose rows are the specified generators. -/
def encode {κ : Type*} (basis : κ → ι → ℝ) : (ι → ℝ) →ₗ[ℝ] (κ → ℝ) :=
  (Matrix.of basis).mulVecLin

/-- A single encoding can read every row covered by its span. The coefficients are chosen
before seeing the input, and every query supplies its own exact offset. -/
theorem shared_space_readout (basis : Finset (ι → ℝ)) (rows : Θ → Q → ι → ℝ)
    (offset : Θ → Q → ℝ) {radius : ℝ} (covered : SharedApproximation rows
      (Submodule.span ℝ (basis : Set (ι → ℝ))) radius) :
    ∀ θ q, ∃ β : basis → ℝ, ∀ input : ι → ℝ, (∀ i, |input i| ≤ 1) →
      |(rows θ q ⬝ᵥ input) + offset θ q -
        ((β ⬝ᵥ encode (fun b : basis => b.val) input) + offset θ q)| ≤ radius := by
  intro θ q
  obtain ⟨v, accurate⟩ := covered θ q
  obtain ⟨β, hβ⟩ := Submodule.mem_span_finset'.mp v.property
  let A : Matrix basis ι ℝ := Matrix.of fun b : basis => b.val
  have assembled : β ᵥ* A = v.val := by
    funext i
    simpa only [A, Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.of_apply] using congrFun hβ i
  refine ⟨β, fun input cube => ?_⟩
  change |(rows θ q ⬝ᵥ input) + offset θ q - ((β ⬝ᵥ (A *ᵥ input)) + offset θ q)| ≤ radius
  rw [Matrix.dotProduct_mulVec, assembled]
  exact (rowDistance_le_iff_cube (rows θ q) v.val (offset θ q) radius).mp accurate input cube

/-- At a fixed width, the union of the net histories' anchor sets gives one shared span.
The transfer uses the same query on both histories. The three errors add in row one-norm. -/
theorem shared_span_of_finite_parameter_net
    (rows : Θ → Q → ι → ℝ) (centers : Finset Θ) (anchors : centers → Finset (ι → ℝ))
    {anchorCount : ℕ} {parameterError widthError anchorError : ℝ}
    (count : ∀ center, (anchors center).card ≤ anchorCount)
    (transfer : ∀ θ, ∃ center : centers, ∀ query,
      rowDistance (rows θ query) (rows center.val query) ≤ parameterError + widthError)
    (withinHistory : ∀ center query, ∃ v : Submodule.span ℝ (anchors center : Set (ι → ℝ)),
      rowDistance (rows center.val query) v ≤ anchorError) :
    ∃ common : Finset (ι → ℝ), common.card ≤ centers.card * anchorCount ∧
      SharedApproximation rows (Submodule.span ℝ (common : Set (ι → ℝ)))
        (parameterError + widthError + anchorError) := by
  classical
  let common := centers.attach.biUnion anchors
  refine ⟨common, ?_, ?_⟩
  · simpa only [Finset.card_attach] using
      Finset.card_biUnion_le_card_mul centers.attach anchors anchorCount (fun center _ => count center)
  intro θ query
  obtain ⟨center, matched⟩ := transfer θ
  obtain ⟨v, accurate⟩ := withinHistory center query
  have contain : Submodule.span ℝ (anchors center : Set (ι → ℝ)) ≤
      Submodule.span ℝ (common : Set (ι → ℝ)) := by
    apply Submodule.span_mono
    intro p hp
    exact Finset.mem_biUnion.mpr ⟨center, Finset.mem_attach _ _, hp⟩
  exact ⟨⟨v.val, contain v.property⟩, (rowDistance_triangle _ _ _).trans
    (add_le_add (matched query) accurate)⟩

end Rows

section Widths

variable {Sites Query : ℕ → Type*} [∀ n, Fintype (Sites n)] {Θ : Type*}

/-- The shared-space quantifiers allow the space to depend on width and tolerance. -/
def WidthUniformSharedApproximation (admitted : ℕ → Prop)
    (rows : (n : ℕ) → Θ → Query n → Sites n → ℝ) : Prop :=
  ∀ ε > 0, ∃ dimension : ℕ, ∀ n, admitted n →
    ∃ V : Submodule ℝ (Sites n → ℝ), Module.finrank ℝ V ≤ dimension ∧
      SharedApproximation (rows n) V ε

/-- The witness formulation gives the same width-uniform assertion as the infimum over the
space, by using half the tolerance when going from infima to witnesses. -/
theorem widthUniformSharedApproximation_iff_infimum (admitted : ℕ → Prop)
    (rows : (n : ℕ) → Θ → Query n → Sites n → ℝ) :
    WidthUniformSharedApproximation admitted rows ↔
      ∀ ε > 0, ∃ dimension : ℕ, ∀ n, admitted n →
        ∃ V : Submodule ℝ (Sites n → ℝ), Module.finrank ℝ V ≤ dimension ∧
          ∀ θ q, rowSpaceDistance (rows n θ q) V ≤ ε := by
  constructor
  · intro uniform ε positive
    obtain ⟨k, h⟩ := uniform ε positive
    refine ⟨k, fun n hn => ?_⟩
    obtain ⟨V, dimension, covered⟩ := h n hn
    refine ⟨V, dimension, fun θ q => ?_⟩
    obtain ⟨v, close⟩ := covered θ q
    exact (rowSpaceDistance_le v).trans close
  · intro uniform ε positive
    obtain ⟨k, h⟩ := uniform (ε / 2) (by linarith)
    refine ⟨k, fun n hn => ?_⟩
    obtain ⟨V, dimension, covered⟩ := h n hn
    refine ⟨V, dimension, fun θ q => ?_⟩
    obtain ⟨v, close⟩ := exists_rowDistance_lt_of_rowSpaceDistance_lt
      ((covered θ q).trans_lt (by linarith : ε / 2 < ε))
    exact ⟨v, close.le⟩

/-- Transfer at a fixed parameter net and a fixed width cutoff. Earlier widths use the
full row space. The finrank bound records both the net size and that finite-width cost. -/
theorem shared_approximation_at_of_parameter_net (admitted : ℕ → Prop)
    (rows : (n : ℕ) → Θ → Query n → Sites n → ℝ) (centers : Finset Θ)
    {cutoff anchorCount : ℕ} {ε parameterError widthError anchorError : ℝ}
    (cutDimension : ∀ n, admitted n → Fintype.card (Sites n) ≤ n)
    (nonnegative : 0 ≤ ε) (budget : parameterError + widthError + anchorError ≤ ε)
    (transfer : ∀ n, admitted n → cutoff ≤ n → ∀ θ, ∃ center : centers, ∀ q,
      rowDistance (rows n θ q) (rows n center.val q) ≤ parameterError + widthError)
    (withinHistories : ∀ n, admitted n → cutoff ≤ n → ∀ center : centers,
      ∃ anchors : Finset (Sites n → ℝ), anchors.card ≤ anchorCount ∧
        ∀ q, ∃ v : Submodule.span ℝ (anchors : Set (Sites n → ℝ)),
          rowDistance (rows n center.val q) v ≤ anchorError) :
    ∀ n, admitted n → ∃ V : Submodule ℝ (Sites n → ℝ),
      Module.finrank ℝ V ≤ max (cutoff - 1) (centers.card * anchorCount) ∧
        SharedApproximation (rows n) V ε := by
  intro n hn
  by_cases large : cutoff ≤ n
  · choose anchors count accurate using withinHistories n hn large
    obtain ⟨common, size, covered⟩ := shared_span_of_finite_parameter_net (rows n) centers anchors
      count (transfer n hn large) accurate
    refine ⟨Submodule.span ℝ (common : Set (Sites n → ℝ)), ?_, ?_⟩
    · exact (finrank_span_finset_le_card common).trans (size.trans (le_max_right _ _))
    · intro θ q
      obtain ⟨v, err⟩ := covered θ q
      exact ⟨v, err.trans budget⟩
  · refine ⟨⊤, ?_, ?_⟩
    · rw [finrank_top, Module.finrank_pi]
      exact (cutDimension n hn).trans ((show n ≤ cutoff - 1 by omega).trans (le_max_left _ _))
    · intro θ q
      exact ⟨⟨rows n θ q, Submodule.mem_top⟩, by simpa only [rowDistance_self] using nonnegative⟩

/-- An asymptotic modulus with a uniform width allowance is sufficient on a totally bounded
parameter space. Each of parameter transfer, width allowance, and local anchor error is
budgeted at one third of the tolerance. -/
theorem shared_approximation_of_asymptotic_parameter_modulus [PseudoMetricSpace Θ]
    (admitted : ℕ → Prop) (rows : (n : ℕ) → Θ → Query n → Sites n → ℝ)
    (parameters : TotallyBounded (Set.univ : Set Θ))
    (cutDimension : ∀ n, admitted n → Fintype.card (Sites n) ≤ n)
    (modulus : ℝ → ℝ) (allowance : ℕ → ℝ)
    (smallModulus : ∀ t > 0, ∃ δ > 0, ∀ d, 0 ≤ d → d < δ → modulus d ≤ t)
    (smallAllowance : ∀ t > 0, ∃ cutoff : ℕ, ∀ n, admitted n → cutoff ≤ n → allowance n ≤ t)
    (transfer : ∀ n, admitted n → ∀ θ θ' q,
      rowDistance (rows n θ q) (rows n θ' q) ≤ modulus (dist θ θ') + allowance n)
    (localAnchors : ∀ t > 0, ∃ anchorCount : ℕ, ∀ n, admitted n → ∀ θ,
      ∃ anchors : Finset (Sites n → ℝ), anchors.card ≤ anchorCount ∧
        ∀ q, ∃ v : Submodule.span ℝ (anchors : Set (Sites n → ℝ)),
          rowDistance (rows n θ q) v ≤ t) : WidthUniformSharedApproximation admitted rows := by
  intro ε positive
  let t := ε / 3
  have ht : 0 < t := div_pos positive (by norm_num)
  obtain ⟨δ, hδ, near⟩ := smallModulus t ht
  obtain ⟨cutoff, width⟩ := smallAllowance t ht
  obtain ⟨anchorCount, anchor⟩ := localAnchors t ht
  obtain ⟨centers, finite, cover⟩ := Metric.totallyBounded_iff.mp parameters δ hδ
  let net := finite.toFinset
  refine ⟨max (cutoff - 1) (net.card * anchorCount),
    shared_approximation_at_of_parameter_net admitted rows net cutDimension positive.le
      (parameterError := t) (widthError := t) (anchorError := t) (by dsimp [t]; linarith)
      ?_ (fun n hn _ center => anchor n hn center.val)⟩
  intro n hn large θ
  have member := cover (Set.mem_univ θ)
  simp only [Set.mem_iUnion] at member
  obtain ⟨center, inCenters, close⟩ := member
  refine ⟨⟨center, finite.mem_toFinset.mpr inCenters⟩, fun q => ?_⟩
  exact (transfer n hn θ center q).trans
    (add_le_add (near (dist θ center) dist_nonneg (Metric.mem_ball.mp close)) (width n hn large))

end Widths

section Obstruction

variable {ι Θ : Type*} [Fintype ι]

/-- Stable diagonal probes force full dimension when the probe error plus the approximation
error stays strictly below each diagonal magnitude. -/
theorem finrank_ge_of_diagonal_probes [DecidableEq ι] (V : Submodule ℝ (ι → ℝ))
    (probes : ι → ι → ℝ) (diagonal : ι → ℝ) {probeError radius : ℝ}
    (near : ∀ i, rowDistance (Matrix.diagonal diagonal i) (probes i) ≤ probeError)
    (covered : ∀ i, ∃ v : V, rowDistance (probes i) v ≤ radius)
    (margin : ∀ i, probeError + radius < |diagonal i|) :
    Fintype.card ι ≤ Module.finrank ℝ V := by
  classical
  choose v accurate using covered
  let A : Matrix ι ι ℝ := Matrix.of fun i => (v i).val
  have injective : Function.Injective A.mulVec := by
    change Function.Injective A.mulVecLin
    apply LinearMap.ker_eq_bot.mp
    apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
    intro x zeroImage
    by_contra nonzero
    obtain ⟨j, hj⟩ := Function.ne_iff.mp nonzero
    obtain ⟨i, _, maximal⟩ := Finset.exists_max_image Finset.univ (fun k => |x k|)
      ⟨j, Finset.mem_univ j⟩
    have positive : 0 < |x i| := (abs_pos.mpr hj).trans_le (maximal j (Finset.mem_univ j))
    have residual : (Matrix.diagonal diagonal i - (v i).val) ⬝ᵥ x = diagonal i * x i := by
      rw [sub_dotProduct]
      change ((Matrix.diagonal diagonal) *ᵥ x) i - (A *ᵥ x) i = _
      rw [zeroImage, Pi.zero_apply, sub_zero, Matrix.mulVec_diagonal]
    have upper := abs_dotProduct_sub_le (Matrix.diagonal diagonal i) (v i).val x
      (fun k => maximal k (Finset.mem_univ k))
    rw [residual, abs_mul] at upper
    have close := (rowDistance_triangle (Matrix.diagonal diagonal i) (probes i) (v i).val).trans
      (add_le_add (near i) (accurate i))
    exact (not_lt_of_ge upper) (mul_lt_mul_of_pos_right (close.trans_lt (margin i)) positive)
  have full : Module.finrank ℝ (Submodule.span ℝ (Set.range A.row)) = Fintype.card ι := by
    rw [← A.rank_eq_finrank_span_row,
      Matrix.rank_of_isUnit _ (Matrix.mulVec_injective_iff_isUnit.mp injective)]
  have contain : Submodule.span ℝ (Set.range A.row) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (v i).property
  exact full.ge.trans (Submodule.finrank_mono contain)

/-- Abstract control with a single row per parameter. An injection labels the interior
coordinates by parameters from one fixed parameter space. -/
noncomputable def coordinateRows (label : ℕ ↪ Θ) (scale : ℝ) (n : ℕ)
    (θ : Θ) (_ : Unit) (i : Fin (n - 1)) : ℝ := by
  classical
  exact if θ = label i.val then scale else 0

/-- The abstract rows have the same uniform one-norm bound when `scale = 3 / 16`. -/
theorem coordinateRows_oneNorm_le (label : ℕ ↪ Θ) (scale : ℝ) (n : ℕ) (θ : Θ) (q : Unit) :
    rowDistance (coordinateRows label scale n θ q) 0 ≤ |scale| := by
  classical
  by_cases existsSite : ∃ i : Fin (n - 1), θ = label i.val
  · obtain ⟨i, rfl⟩ := existsSite
    have same (j : Fin (n - 1)) : label i.val = label j.val ↔ i = j :=
      label.injective.eq_iff.trans Fin.val_inj
    simp [rowDistance, coordinateRows, same, apply_ite abs]
  · have absent (i : Fin (n - 1)) : θ ≠ label i.val := fun eq => existsSite ⟨i, eq⟩
    simp [rowDistance, coordinateRows, absent]

/-- Each history of the abstract control has an exact space of dimension at most one. -/
theorem coordinateRows_per_history (label : ℕ ↪ Θ) (scale : ℝ) (n : ℕ) (θ : Θ) :
    ∃ V : Submodule ℝ (Fin (n - 1) → ℝ), Module.finrank ℝ V ≤ 1 ∧
      ∀ q, coordinateRows label scale n θ q ∈ V := by
  let p := coordinateRows label scale n θ ()
  refine ⟨Submodule.span ℝ {p}, ?_, ?_⟩
  · have range : Set.range (fun _ : Unit => p) = {p} := by simp
    rw [← range]
    exact (finrank_range_le_card (R := ℝ) (fun _ : Unit => p)).trans (by simp)
  · intro q
    cases q
    exact Submodule.subset_span (Set.mem_singleton p)

/-- For the abstract coordinate control, every shared space at a tolerance below the
coordinate magnitude must have full cut dimension. -/
theorem coordinateRows_shared_finrank (label : ℕ ↪ Θ) (scale : ℝ) (n : ℕ)
    (V : Submodule ℝ (Fin (n - 1) → ℝ)) {radius : ℝ} (small : radius < |scale|)
    (covered : SharedApproximation (coordinateRows label scale n) V radius) :
    n - 1 ≤ Module.finrank ℝ V := by
  classical
  let diagonal : Fin (n - 1) → ℝ := fun _ => scale
  let probes : Fin (n - 1) → Fin (n - 1) → ℝ := fun i =>
    coordinateRows label scale n (label i.val) ()
  have same (i : Fin (n - 1)) : probes i = Matrix.diagonal diagonal i := by
    funext j
    have eq : label i.val = label j.val ↔ i = j := label.injective.eq_iff.trans Fin.val_inj
    simp [probes, coordinateRows, diagonal, Matrix.diagonal_apply, eq]
  simpa only [Fintype.card_fin] using
    finrank_ge_of_diagonal_probes V probes diagonal (probeError := 0)
      (fun i => by rw [same, rowDistance_self]) (fun i => covered (label i.val) ())
      (fun _ => by simpa only [zero_add, diagonal] using small)

/-- Per-history dimension one is compatible with unbounded shared dimension at the same
positive tolerance on the positive multiples of eight. These are abstract rows. -/
theorem coordinateRows_not_width_uniform (label : ℕ ↪ Θ) :
    ¬ WidthUniformSharedApproximation (fun n => 0 < n ∧ 8 ∣ n)
      (coordinateRows label (3 / 16)) := by
  intro uniform
  obtain ⟨k, bound⟩ := uniform (1 / 16) (by norm_num)
  let n := 8 * (k + 1)
  have admitted : 0 < n ∧ 8 ∣ n := ⟨by dsimp [n]; omega, ⟨k + 1, rfl⟩⟩
  obtain ⟨V, dimension, covered⟩ := bound n admitted
  have lower := coordinateRows_shared_finrank label (3 / 16) n V (by norm_num) covered
  have impossible := lower.trans dimension
  dsimp [n] at impossible
  omega

end Obstruction

end Navier.FrozenAnchorSpan
