import Max.BackwardEuler.AttenuatedPolygonCertificate
import Max.BackwardEuler.AttenuatedRationalMargin
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # An inward rational grid for invariant clouds

Truncating each coordinate towards zero stays in the physical disk. A denominator
of `4 * N` represents the reset anchor exactly and gives a displacement at most
`1 / (2 * N)` per vertex in the Euclidean norm.
-/

namespace Max.AttenuatedRationalMargin

noncomputable section
set_option autoImplicit false

open Set
open AttenuatedPolygonCertificate (EncodedRat EncodedVertex Vertex InDisk anchor transform)
open AttenuatedRotationReset (rowAdvance)

def complexOfVertex (v : Vertex) : ℂ := ⟨v.1, v.2⟩

theorem complexOfVertex_transform (ρ : ℚ) (v : Vertex) :
    complexOfVertex (transform ρ v) = rowAdvance (ρ : ℝ) (complexOfVertex v) := by
  apply Complex.ext <;>
    simp [complexOfVertex, transform, rowAdvance, NeutralQuadraticEnvelope.generator_coordinates,
      Complex.mul_re, Complex.mul_im] <;>
    ring

private def truncateInt (d : ℕ) (a : ℝ) : ℤ :=
  if 0 ≤ a then ⌊(d : ℝ) * a⌋ else -⌊(d : ℝ) * (-a)⌋

private def truncateReal (d : ℕ) (a : ℝ) : ℝ := (truncateInt d a : ℝ) / d

private theorem floor_div_bounds {d a : ℝ} (hd : 0 < d) (ha : 0 ≤ a) :
    0 ≤ (⌊d * a⌋ : ℝ) / d ∧ (⌊d * a⌋ : ℝ) / d ≤ a ∧
      a - (⌊d * a⌋ : ℝ) / d ≤ 1 / d := by
  have hn : (0 : ℤ) ≤ ⌊d * a⌋ := Int.le_floor.mpr (by push_cast; positivity)
  have hs : a ≤ ((⌊d * a⌋ : ℝ) + 1) / d := by
    apply (le_div_iff₀ hd).mpr
    simpa only [mul_comm a d] using (Int.lt_floor_add_one (d * a)).le
  rw [add_div] at hs
  refine ⟨div_nonneg (by exact_mod_cast hn) hd.le, (div_le_iff₀ hd).mpr ?_, by linarith⟩
  simpa only [mul_comm a d] using Int.floor_le (d * a)

private theorem truncate_bounds {d : ℕ} (hd : 0 < d) (a : ℝ) :
    |truncateReal d a| ≤ |a| ∧ |truncateReal d a - a| ≤ 1 / (d : ℝ) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  by_cases ha : 0 ≤ a
  · obtain ⟨hn, hle, hstep⟩ := floor_div_bounds hd' ha
    rw [truncateReal, truncateInt, if_pos ha, abs_of_nonneg hn, abs_of_nonneg ha,
      abs_of_nonpos (sub_nonpos.mpr hle)]
    exact ⟨hle, by linarith⟩
  · have ha' := le_of_not_ge ha
    obtain ⟨hn, hle, hstep⟩ := floor_div_bounds hd' (neg_nonneg.mpr ha')
    rw [truncateReal, truncateInt, if_neg ha, Int.cast_neg, neg_div, abs_neg,
      abs_of_nonneg hn, abs_of_nonpos ha', abs_of_nonneg (by linarith only [hle])]
    exact ⟨hle, by linarith⟩

/-- Both stored coordinates use denominator `4 * N` before reduction. -/
def roundedEncoding (N : ℕ) (z : ℂ) : EncodedVertex :=
  (⟨truncateInt (4 * N) z.re, 4 * N⟩, ⟨truncateInt (4 * N) z.im, 4 * N⟩)

def roundedVertex (N : ℕ) (z : ℂ) : Vertex :=
  ((roundedEncoding N z).1.value, (roundedEncoding N z).2.value)

private theorem roundedVertex_re (N : ℕ) (z : ℂ) :
    (complexOfVertex (roundedVertex N z)).re = truncateReal (4 * N) z.re := by
  simp [complexOfVertex, roundedVertex, roundedEncoding, EncodedRat.value, truncateReal]

private theorem roundedVertex_im (N : ℕ) (z : ℂ) :
    (complexOfVertex (roundedVertex N z)).im = truncateReal (4 * N) z.im := by
  simp [complexOfVertex, roundedVertex, roundedEncoding, EncodedRat.value, truncateReal]

theorem roundedVertex_error {N : ℕ} (hN : 0 < N) (z : ℂ) :
    ‖complexOfVertex (roundedVertex N z) - z‖ ≤ 1 / (2 * (N : ℝ)) := by
  have hd : 0 < 4 * N := by positivity
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  calc
    _ ≤ |(complexOfVertex (roundedVertex N z) - z).re| +
        |(complexOfVertex (roundedVertex N z) - z).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 1 / ((4 * N : ℕ) : ℝ) + 1 / ((4 * N : ℕ) : ℝ) := by
      rw [Complex.sub_re, Complex.sub_im, roundedVertex_re, roundedVertex_im]
      exact add_le_add (truncate_bounds hd z.re).2 (truncate_bounds hd z.im).2
    _ = 1 / (2 * (N : ℝ)) := by push_cast; field_simp; norm_num

private theorem truncate_sq_le {d : ℕ} (hd : 0 < d) (a : ℝ) :
    truncateReal d a ^ 2 ≤ a ^ 2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (truncateReal d a))
    (truncate_bounds hd a).1 2

theorem roundedVertex_disk {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    InDisk (roundedVertex N z) := by
  have hd : 0 < 4 * N := by positivity
  have hsq := pow_le_pow_left₀ (norm_nonneg z) hz 2
  rw [Complex.sq_norm, Complex.normSq_apply] at hsq
  unfold InDisk
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  change (complexOfVertex (roundedVertex N z)).re ^ 2 +
    (complexOfVertex (roundedVertex N z)).im ^ 2 ≤ _
  rw [roundedVertex_re, roundedVertex_im]
  nlinarith only [truncate_sq_le hd z.re, truncate_sq_le hd z.im, hsq]

theorem roundedVertex_anchor {N : ℕ} (hN : 0 < N) : roundedVertex N (1 / 4) = anchor := by
  have hNr : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have hscaled : ((4 * N : ℕ) : ℝ) * (1 / 4) = (N : ℝ) := by push_cast; ring
  have hreal : truncateInt (4 * N) (1 / 4 : ℝ) = N := by
    rw [truncateInt, if_pos (by norm_num), hscaled, Int.floor_natCast]
  have himag : truncateInt (4 * N) 0 = 0 := by simp [truncateInt]
  apply Prod.ext
  · change (truncateInt (4 * N) (1 / 4 : ℂ).re : ℚ) / ((4 * N : ℕ) : ℚ) = 1 / 4
    have h : (1 / 4 : ℂ).re = 1 / 4 := by norm_num
    rw [h, hreal]
    push_cast
    field_simp
  · change (truncateInt (4 * N) (1 / 4 : ℂ).im : ℚ) / ((4 * N : ℕ) : ℚ) = 0
    have h : (1 / 4 : ℂ).im = 0 := by norm_num
    rw [h, himag]
    simp

private theorem truncateInt_abs_le {N : ℕ} (hN : 0 < N) {a : ℝ} (ha : |a| ≤ 1 / 4) :
    (truncateInt (4 * N) a).natAbs ≤ N := by
  have hd : 0 < 4 * N := by positivity
  have hdr : 0 < ((4 * N : ℕ) : ℝ) := by exact_mod_cast hd
  have hb := (truncate_bounds hd a).1.trans ha
  rw [truncateReal, abs_div, abs_of_pos hdr, div_le_iff₀ hdr] at hb
  have hb' : |(truncateInt (4 * N) a : ℝ)| ≤ (N : ℝ) := by
    push_cast at hb
    linarith only [hb]
  exact_mod_cast (show ((truncateInt (4 * N) a).natAbs : ℝ) ≤ (N : ℝ) by
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hb')

theorem roundedEncoding_numerators {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    let v := roundedEncoding N z
    v.1.numerator.natAbs ≤ N ∧ v.2.numerator.natAbs ≤ N :=
  ⟨truncateInt_abs_le hN ((Complex.abs_re_le_norm z).trans hz),
    truncateInt_abs_le hN ((Complex.abs_im_le_norm z).trans hz)⟩

theorem roundedEncoding_bounded {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    let v := roundedEncoding N z
    v.1.Bounded (4 * N).size ∧ v.2.Bounded (4 * N).size := by
  have hd : 0 < 4 * N := by positivity
  obtain ⟨hre, him⟩ := roundedEncoding_numerators hN hz
  have hscale : N ≤ 4 * N := by omega
  exact ⟨⟨hd, Nat.size_le_size (hre.trans hscale), le_rfl⟩,
    ⟨hd, Nat.size_le_size (him.trans hscale), le_rfl⟩⟩

/-- A positive integer mesh meeting the displacement budget with a bound on its size. -/
theorem exists_mesh_within_margin {r ρ r₀ : ℝ} (hρ : 0 ≤ ρ) (hρr : ρ < r) (hr₀ : 0 < r₀) :
    ∃ N : ℕ, 0 < N ∧
      (N : ℝ) ≤ (1 + ρ) / (2 * ((1 - ρ / r) * r₀)) + 1 ∧
      (1 + ρ) * (1 / (2 * (N : ℝ))) ≤ (1 - ρ / r) * r₀ := by
  have hr := hρ.trans_lt hρr
  let margin := (1 - ρ / r) * r₀
  have hm : 0 < margin := mul_pos (sub_pos.mpr ((div_lt_one₀ hr).mpr hρr)) hr₀
  let needed := (1 + ρ) / (2 * margin)
  have hn : 0 ≤ needed := div_nonneg (by positivity) (by positivity)
  let N := ⌊needed⌋₊ + 1
  have hN : 0 < N := Nat.succ_pos _
  have less : needed < (N : ℝ) := by
    simpa only [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one needed
  refine ⟨N, hN, ?_, ?_⟩
  · change (N : ℝ) ≤ needed + 1
    simpa only [N, Nat.cast_add, Nat.cast_one] using add_le_add (Nat.floor_le hn) (le_refl 1)
  · have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
    have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * margin)).mp less
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity : 0 < 2 * (N : ℝ))).mpr
    change 1 + ρ ≤ margin * (2 * (N : ℝ))
    nlinarith only [hmul]

/-- The rounded cloud retains the same index set, the disk, and the literal anchor.
The bound counts bits in the two encoded coordinates before rational reduction. -/
theorem exists_rounded_invariant_cloud {ι : Type*} [Finite ι] (x : ι → ℂ) (a : ι)
    {r ρ r₀ : ℝ} (hρ : 0 ≤ ρ) (hρr : ρ < r) (hr₀ : 0 < r₀)
    (disk : ∀ i, ‖x i‖ ≤ 1 / 4) (anchored : x a = 1 / 4)
    (inside : Metric.closedBall (0 : ℂ) r₀ ⊆ convexHull ℝ (range x))
    (stable : MapsTo (rowAdvance r) (convexHull ℝ (range x)) (convexHull ℝ (range x))) :
    ∃ N : ℕ, 0 < N ∧ (N : ℝ) ≤ (1 + ρ) / (2 * ((1 - ρ / r) * r₀)) + 1 ∧
      (∀ i, let v := roundedEncoding N (x i)
        v.1.Bounded (4 * N).size ∧ v.2.Bounded (4 * N).size) ∧
      (∀ i, InDisk (roundedVertex N (x i))) ∧ roundedVertex N (x a) = anchor ∧
      let hull := convexHull ℝ (range fun i => complexOfVertex (roundedVertex N (x i)))
      MapsTo (rowAdvance ρ) hull hull := by
  obtain ⟨N, hN, hsize, hmargin⟩ := exists_mesh_within_margin hρ hρr hr₀
  refine ⟨N, hN, hsize, fun i => roundedEncoding_bounded hN (disk i),
    fun i => roundedVertex_disk hN (disk i), anchored ▸ roundedVertex_anchor hN, ?_⟩
  exact mapsTo_of_vertex_displacement (hρ.trans_lt hρr) hρ hρr.le hr₀.le inside stable
    (fun i => roundedVertex_error hN (x i)) hmargin

private def switchingCloud : Fin 3 → ℂ := ![1 / 4, ⟨11 / 64, 11 / 64⟩, ⟨3 / 16, 1 / 8⟩]

private theorem roundedVertex_switch_one : roundedVertex 4 (switchingCloud 1) = (1 / 8, 1 / 8) := by
  have h : truncateInt 16 (11 / 64 : ℝ) = 2 := by
    rw [truncateInt, if_pos (by norm_num), Int.floor_eq_iff]
    norm_num
  change ((truncateInt 16 (11 / 64 : ℝ) : ℚ) / 16,
    (truncateInt 16 (11 / 64 : ℝ) : ℚ) / 16) = _
  norm_num [h]

private theorem roundedVertex_switch_two : roundedVertex 4 (switchingCloud 2) = (3 / 16, 1 / 8) := by
  have hre : truncateInt 16 (3 / 16 : ℝ) = 3 := by
    rw [truncateInt, if_pos (by norm_num), Int.floor_eq_iff]
    norm_num
  have him : truncateInt 16 (1 / 8 : ℝ) = 2 := by
    rw [truncateInt, if_pos (by norm_num), Int.floor_eq_iff]
    norm_num
  change ((truncateInt 16 (3 / 16 : ℝ) : ℚ) / 16,
    (truncateInt 16 (1 / 8 : ℝ) : ℚ) / 16) = _
  norm_num [hre, him]

/-- The unique support in direction `(1, 1)` changes from vertex one to vertex two. -/
theorem rounded_support_switch_control :
    let u : ℂ := ⟨1, 1⟩
    let dot := AttenuatedQuadraticTangent.dot
    let y : Fin 3 → ℂ := fun i => complexOfVertex (roundedVertex 4 (switchingCloud i))
    (∀ i, i ≠ 1 → dot (switchingCloud i) u < dot (switchingCloud 1) u) ∧
    (∀ i, i ≠ 2 → dot (y i) u < dot (y 2) u) := by
  dsimp only
  constructor
  · intro i hi
    fin_cases i <;> first | exact (hi rfl).elim | norm_num [switchingCloud, AttenuatedQuadraticTangent.dot]
  · intro i hi
    rw [roundedVertex_switch_two]
    have h : switchingCloud 0 = (1 / 4 : ℂ) := rfl
    fin_cases i <;> first | exact (hi rfl).elim | norm_num [h, roundedVertex_anchor,
      roundedVertex_switch_one, anchor, complexOfVertex, AttenuatedQuadraticTangent.dot]

end
end Max.AttenuatedRationalMargin

/-- info: 'Max.AttenuatedRationalMargin.exists_rounded_invariant_cloud' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedRationalMargin.exists_rounded_invariant_cloud

/-- info: 'Max.AttenuatedRationalMargin.rounded_support_switch_control' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedRationalMargin.rounded_support_switch_control
