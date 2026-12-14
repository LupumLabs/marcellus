import Mhd.Kyp.Hall.Model.Cycle
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A dense obstruction on the eighteen-site Hall cycle

At an explicitly isolated contrast, two live states rotate into each other.
Weighting their performance inequalities cancels the entire storage term
by live symmetry. The supply on this plane is negative. The argument
works directly on real site coordinates without normalizing the states.
-/

namespace Mhd.Kyp.Hall.Locality.DefectResonance
noncomputable section

open Matrix Mhd.HallCycle

/-! ## The parameter and its isolating interval -/

def polynomial (z : ℝ) : ℝ :=
  z^7 - 77*z^6 + 2119*z^5 - 27094*z^4 + 176496*z^3 - 595200*z^2 + 970752*z - 589824

def window : Set ℝ := Set.Icc (2795808750362 / 10^12) (2795808750364 / 10^12)

private theorem coarse {z : ℝ} (hz : z ∈ window) :
    27958/10000 ≤ z ∧ z ≤ 27959/10000 := by
  obtain ⟨lo,hi⟩ := hz
  constructor <;> linarith only [lo,hi]

private theorem decreasing : StrictAntiOn polynomial window := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (by unfold polynomial; fun_prop)
  intro z hz
  have h : HasDerivAt polynomial
      (7*z^6 - 462*z^5 + 10595*z^4 - 108376*z^3 + 529488*z^2 - 1190400*z + 970752) z := by
    have h₁ := (hasDerivAt_pow 7 z).sub ((hasDerivAt_pow 6 z).const_mul 77)
    have h₂ := (h₁.add ((hasDerivAt_pow 5 z).const_mul 2119)).sub
      ((hasDerivAt_pow 4 z).const_mul 27094)
    have h₃ := (h₂.add ((hasDerivAt_pow 3 z).const_mul 176496)).sub
      ((hasDerivAt_pow 2 z).const_mul 595200)
    exact ((h₃.add ((hasDerivAt_id' z).const_mul 970752)).sub_const 589824).congr_deriv
      (by norm_num; ring)
  rw [h.deriv]
  obtain ⟨lo,hi⟩ := coarse (interior_subset hz)
  have lower (k : ℕ) := pow_le_pow_left₀ (by norm_num) lo k
  have upper (k : ℕ) := pow_le_pow_left₀ (by linarith only [lo]) hi k
  linarith only [upper 6, lower 5, upper 4, lower 3, upper 2, lo]

theorem root_unique : ∃! z : ℝ, z ∈ window ∧ polynomial z = 0 := by
  obtain ⟨z,hz,hp⟩ := intermediate_value_Icc'
    (show (2795808750362 / 10^12 : ℝ) ≤ 2795808750364 / 10^12 by norm_num)
    (show ContinuousOn polynomial window by unfold polynomial; fun_prop)
    (show (0 : ℝ) ∈ Set.Icc (polynomial (2795808750364 / 10^12))
      (polynomial (2795808750362 / 10^12)) by
      constructor <;> norm_num [polynomial])
  exact ⟨z,⟨hz,hp⟩,fun w hw => decreasing.injOn hw.1 hz (hw.2.trans hp.symm)⟩

private def oddBase (z : ℝ) : ℝ := -9*z^3 + 186*z^2 - 1296*z + 2304
private def oddSlope (z : ℝ) : ℝ := -2*z^3 + 28*z^2 - 224*z + 512

def contrast (z : ℝ) : ℝ := -oddBase z / oddSlope z

/-- The contrast is an exact algebraic number, independent of its bracket. -/
theorem algebraic {z : ℝ} (hp : polynomial z = 0) : IsAlgebraic ℚ (contrast z) := by
  have hz : IsAlgebraic ℚ z := by
    let t := (Polynomial.X : Polynomial ℚ)
    refine ⟨t^7 - 77*t^6 + 2119*t^5 - 27094*t^4 + 176496*t^3 -
      595200*t^2 + 970752*t - 589824, ?_, ?_⟩
    · intro h
      have he := congrArg (Polynomial.eval (0 : ℚ)) h
      norm_num [t] at he
    · simp only [t, map_pow, map_sub, map_add, map_mul, map_ofNat, Polynomial.aeval_X]
      exact hp
  have hm := mem_algebraicClosure_iff.mpr hz
  rw [← mem_algebraicClosure_iff]
  unfold contrast oddBase oddSlope
  repeat
    first
    | exact hm
    | exact ofNat_mem _ _
    | apply div_mem
    | apply neg_mem
    | apply sub_mem
    | apply add_mem
    | apply pow_mem
    | apply mul_mem

private def oddPart (c z : ℝ) := oddBase z + c*oddSlope z
private def evenPart (c z : ℝ) :=
  z^4 - 9*z^3 + 81*z^2 - 1056*z + 2304 + c*(12*z^3 - 152*z^2 + 384*z)

private theorem slope_pos {z : ℝ} (hz : z ∈ window) : 0 < oddSlope z := by
  obtain ⟨lo,hi⟩ := coarse hz
  unfold oddSlope
  linarith only [hi, pow_le_pow_left₀ (by norm_num) lo 2,
    pow_le_pow_left₀ (by linarith only [lo]) hi 3]

theorem contrast_bounds {z : ℝ} (hz : z ∈ window) :
    10209803 / 10^7 < contrast z ∧ contrast z < 10209804 / 10^7 := by
  have hs := slope_pos hz
  obtain ⟨lo,hi⟩ := hz
  have lower (k : ℕ) := pow_le_pow_left₀ (by norm_num) lo k
  have upper (k : ℕ) := pow_le_pow_left₀ (by linarith only [lo]) hi k
  unfold contrast
  rw [lt_div_iff₀ hs, div_lt_iff₀ hs]
  unfold oddBase oddSlope
  constructor <;> linarith only [lo,hi,lower 2,upper 2,lower 3,upper 3]

private theorem resonance {z : ℝ} (hz : z ∈ window) (hp : polynomial z = 0) :
    evenPart (contrast z) z = 0 ∧ oddPart (contrast z) z = 0 := by
  have hs := (slope_pos hz).ne'
  have ho : oddPart (contrast z) z = 0 := by
    unfold oddPart contrast
    rw [div_mul_cancel₀ _ hs, add_neg_cancel]
  refine ⟨?_,ho⟩
  have identity (c : ℝ) : evenPart c z * oddSlope z =
      (12*z^3 - 152*z^2 + 384*z) * oddPart c z - 2 * polynomial z := by
    unfold evenPart oddPart oddBase oddSlope polynomial
    ring
  apply mul_right_cancel₀ hs
  rw [identity,ho,hp]
  ring

/-! ## The physical cycle -/

open Mhd.Kyp.Hall.Model

abbrev Field := Cycle.Field 9
abbrev C := Cycle.C (m := 9)
abbrev coefficient := Cycle.coefficient (m := 9)
abbrev H := Cycle.H (m := 9)
abbrev G := Cycle.G (m := 9)
abbrev supply := Cycle.supply (m := 9)
abbrev Affine := Cycle.Affine (m := 9)
abbrev Weak := Cycle.Weak (m := 9)

/-! ## Two polynomial vectors

The even sites occur in opposite pairs about the edge between sites 2
and 4. The field at site 12 vanishes. This leaves four free amplitudes. -/

def shape (a b d e : ℝ) : Field := fun i =>
  match i.val with
  | 0 => b
  | 2 => a
  | 4 => -a
  | 6 => -b
  | 8 => -d
  | 10 => -e
  | 14 => e
  | 16 => d
  | _ => 0

private def X (z : ℝ) : Field :=
  shape (-8*z^3 + 104*z^2 - 416*z + 512) (-z^3 + 29*z^2 - 200*z + 384)
    (4*z^2 - 80*z + 256) (-z^2 - 24*z + 128)

private def Y (z : ℝ) : Field :=
  shape (z^3 - 2*z^2 - 40*z + 128) (2*z^2 - 30*z + 96)
    (z^2 - 20*z + 64) (32 - 10*z)

private def first (z : ℝ) : State 9 :=
  fun (k,i) => ![X z i, 0, 0, -4*C (Y z) i] k

private def second (z : ℝ) : State 9 :=
  fun (k,i) => ![0, 4*C (X z) i, z*Y z i, 0] k

private theorem sum18 (f : Field) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 +
      f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 := by
  simp [Fin.sum_univ_succ]
  ring

private def Balanced (f : Field) : Prop :=
  ∀ r : ℕ, (∑ i : Fin 18, if i.val % 2 = r then f i else 0) = 0

private theorem balanced_shape (a b d e : ℝ) : Balanced (shape a b d e) := by
  intro r
  rw [sum18]
  by_cases hr : 0 = r
  · subst r
    norm_num [shape]
  · norm_num [shape,hr]

private theorem balanced_C (f : Field) : Balanced (C f) := by
  intro r
  rw [sum18]
  by_cases he : 0 = r
  · subst r
    simp only [C, Cycle.C, Fin.add_def, Fin.sub_def]
    norm_num
    ring
  by_cases ho : 1 = r
  · subst r
    simp only [C, Cycle.C, Fin.add_def, Fin.sub_def]
    norm_num
    ring
  norm_num [he,ho]

private theorem Balanced.mul {f : Field} (h : Balanced f) (a : ℝ) :
    Balanced (fun i => a*f i) := by
  intro r
  simpa only [Finset.mul_sum, mul_ite, mul_zero] using congrArg (a * ·) (h r)

private theorem balanced_zero : Balanced (fun _ => 0) := by
  intro r
  simp

private theorem live_of_balanced (x : State 9)
    (h : ∀ k : Fin 4, Balanced (fun i => x (k,i))) : Live x := by
  rintro ⟨j,r⟩
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  simpa [mask, block, ite_and, ite_mul] using h j r

private theorem live_first (z : ℝ) : Live (first z) := by
  apply live_of_balanced
  intro k
  fin_cases k
  · exact balanced_shape _ _ _ _
  · exact balanced_zero
  · exact balanced_zero
  · exact (balanced_C (Y z)).mul (-4)

private theorem live_second (z : ℝ) : Live (second z) := by
  apply live_of_balanced
  intro k
  fin_cases k
  · exact balanced_zero
  · exact (balanced_C (X z)).mul 4
  · exact (balanced_shape _ _ _ _).mul z
  · exact balanced_zero

/-! ## The two actions

Only the magnetic entries at sites 2 and 4 need the two scalar relations
on the parameter. All other rows are polynomial identities. -/

private theorem row_first (c z : ℝ) (he : evenPart c z = 0) (ho : oddPart c z = 0)
    (i : Fin 18) :
    4 * (C (fun j => -4 * C (Y z) j) i + H c (X z) i) = z * Y z i := by
  unfold evenPart oddPart oddBase oddSlope at *
  fin_cases i <;>
    simp only [H, Cycle.H, C, Cycle.C, Fin.add_def, Fin.sub_def, Pi.neg_apply] <;>
    norm_num [Cycle.coefficient, X, Y, shape]
  all_goals first | ring1 | linarith only [he,ho]

private theorem row_second (c z : ℝ) (he : evenPart c z = 0) (ho : oddPart c z = 0)
    (i : Fin 18) :
    4 * (C (fun j => 4 * C (X z) j) i - H c (fun j => z * Y z j) i) = -z * X z i := by
  have hz := congrArg (z * ·) ho
  unfold evenPart oddPart oddBase oddSlope at *
  fin_cases i <;>
    simp only [H, Cycle.H, C, Cycle.C, Fin.add_def, Fin.sub_def, Pi.neg_apply] <;>
    norm_num [Cycle.coefficient, X, Y, shape]
  all_goals first | ring1 | linarith only [he,hz]

private theorem rotate (c z : ℝ) (he : evenPart c z = 0) (ho : oddPart c z = 0) :
    (4 : ℝ) • G c (first z) = second z ∧
    (4 : ℝ) • G c (second z) = (-z) • first z := by
  have hz : C (fun _ => 0) = 0 := by ext; simp [C, Cycle.C]
  have hh : H c (fun _ => 0) = 0 := by ext; simp [H, Cycle.H, Cycle.C]
  constructor
  · funext ⟨k,i⟩
    fin_cases k <;> simp [G, Cycle.G, first, second, hz, hh, Matrix.cons_val]
    simpa only [neg_mul] using row_first c z he ho i
  · funext ⟨k,i⟩
    fin_cases k <;> simp [G, Cycle.G, first, second, hz, hh, Matrix.cons_val]
    · simpa only [neg_mul] using row_second c z he ho i
    · simp only [C, Cycle.C]
      ring

private def testPolynomial (z : ℝ) : ℝ :=
  14*z^8 - 538*z^7 + 8210*z^6 - 15220*z^5 - 608144*z^4 +
    5578368*z^3 - 20613120*z^2 + 35487744*z - 23592960

private theorem weighted_supply (z : ℝ) :
    5 * (z * supply (first z) + supply (second z)) = testPolynomial z := by
  unfold supply Cycle.supply
  rw [sum18, sum18]
  simp only [first, second, Matrix.cons_val, C, Cycle.C, Fin.add_def, Fin.sub_def]
  norm_num [X, Y, shape, testPolynomial]
  ring

private theorem negative {z : ℝ} (hz : z ∈ window) :
    z * supply (first z) + supply (second z) < -18767 := by
  obtain ⟨lo,hi⟩ := hz
  have lower (k : ℕ) := pow_le_pow_left₀ (by norm_num) lo k
  have upper (k : ℕ) := pow_le_pow_left₀ (by linarith only [lo]) hi k
  have h : testPolynomial z < -93835 := by
    unfold testPolynomial
    linarith only [upper 8, lower 7, upper 6, lower 5, lower 4, upper 3, lower 2, hi]
  linarith only [h,weighted_supply z]

/-! ## The separator and its consequences -/

/-- A quantitative version of the rotating tests. The first and third
channels are the only ones directly affected by the contrast. -/
theorem amplitude_separator {z : ℝ} (hz : z ∈ window) (hp : polynomial z = 0) :
    ∃ (x y : State 9) (p u v w q b d e : ℝ), Live x ∧ Live y ∧
      (4 : ℝ) • G (contrast z) x = y ∧ (4 : ℝ) • G (contrast z) y = (-z) • x ∧
      z * supply x + supply y < -18767 ∧
      (fun i => x (0,i)) = shape p u v w ∧ (fun i => x (2,i)) = 0 ∧
      (fun i => y (0,i)) = 0 ∧ (fun i => y (2,i)) = shape q b d e ∧
      -13 ≤ p ∧ p ≤ -129/10 ∧ 62 ≤ q ∧ q ≤ 626/10 ∧
      0 ≤ b ∧ b ≤ 78 ∧ 0 ≤ d ∧ d ≤ 45 ∧ 0 ≤ e ∧ e ≤ 12 := by
  obtain ⟨he,ho⟩ := resonance hz hp
  obtain ⟨hx,hy⟩ := rotate _ _ he ho
  refine ⟨first z, second z, -8*z^3 + 104*z^2 - 416*z + 512,
    -z^3 + 29*z^2 - 200*z + 384, 4*z^2 - 80*z + 256, -z^2 - 24*z + 128,
    z*(z^3 - 2*z^2 - 40*z + 128), z*(2*z^2 - 30*z + 96),
    z*(z^2 - 20*z + 64), z*(32 - 10*z), live_first z, live_second z,
    hx, hy, negative hz, rfl, rfl, rfl, ?_, ?_⟩
  · funext i
    change z * Y z i = _
    fin_cases i <;> norm_num [Y, shape] <;> ring
  obtain ⟨lo,hi⟩ := hz
  have lower (k : ℕ) := pow_le_pow_left₀ (by norm_num) lo k
  have upper (k : ℕ) := pow_le_pow_left₀ (by linarith only [lo]) hi k
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    linarith only [lo, hi, lower 2, upper 2, lower 3, upper 3, lower 4, upper 4]

/-- Two real, unnormalized tests. The factor z in the weighted supply
is exactly what cancels the two off-diagonal storage contributions. -/
theorem separator {z : ℝ} (hz : z ∈ window) (hp : polynomial z = 0) :
    ∃ x y : State 9, Live x ∧ Live y ∧
      (4 : ℝ) • G (contrast z) x = y ∧ (4 : ℝ) • G (contrast z) y = (-z) • x ∧
      z * supply x + supply y < 0 := by
  obtain ⟨x,y,_,_,_,_,_,_,_,_,hx,hy,gx,gy,hn,_⟩ := amplitude_separator hz hp
  exact ⟨x,y,hx,hy,gx,gy,hn.trans (by norm_num)⟩

/-- No locality, size bound or ambient symmetry assumption on the offset. -/
theorem affine_excluded {z : ℝ} (hz : z ∈ window) (hp : polynomial z = 0)
    {B : Storage 9} (hs : LiveSymm B) : ¬ Affine (contrast z) B := by
  intro h
  obtain ⟨x,y,hx,hy,gx,gy,hn⟩ := separator hz hp
  have hx' := h x hx
  have hy' := h y hy
  have tx : 4 * ((B *ᵥ x) ⬝ᵥ G (contrast z) x) = (B *ᵥ x) ⬝ᵥ y := by
    rw [← gx, dotProduct_smul, smul_eq_mul]
  have ty : 4 * ((B *ᵥ y) ⬝ᵥ G (contrast z) y) = -z * ((B *ᵥ x) ⬝ᵥ y) := by
    calc
      _ = (B *ᵥ y) ⬝ᵥ ((4 : ℝ) • G (contrast z) y) := by rw [dotProduct_smul,smul_eq_mul]
      _ = _ := by
        rw [gy, dotProduct_smul, smul_eq_mul, dotProduct_comm (B *ᵥ y) x, hs x y hx hy]
  rw [tx] at hx'
  rw [ty] at hy'
  have hz' : 0 ≤ z := by linarith only [(coarse hz).1]
  linarith only [mul_nonneg hz' hx', hy', hn]

/-- The full finite-rate inequality fails even when weak performance is
the sole requirement besides live symmetry. -/
theorem finite_excluded {z : ℝ} (hz : z ∈ window) (hp : polynomial z = 0)
    {B : Storage 9} (hs : LiveSymm B) (l : ℝ) : ¬ Weak (contrast z) l B := by
  intro hw
  apply affine_excluded hz hp (B := l • B)
  · intro x y hx hy
    rw [smul_mulVec, smul_mulVec, dotProduct_smul, smul_dotProduct, hs x y hx hy]
  exact Cycle.Weak.affine hw

/-- One contrast in the stated open interval excludes every dense offset
and every finite-rate storage, including all supported realizations. -/
theorem dense_obstruction :
    ∃ c : ℝ, IsAlgebraic ℚ c ∧ 10209803 / 10^7 < c ∧ c < 10209804 / 10^7 ∧
      ∀ B : Storage 9, LiveSymm B → ¬ Affine c B ∧ ∀ l : ℝ, ¬ Weak c l B := by
  obtain ⟨z,hz,hp⟩ := root_unique.exists
  obtain ⟨lo,hi⟩ := contrast_bounds hz
  exact ⟨contrast z,algebraic hp,lo,hi,fun _ hs => ⟨affine_excluded hz hp hs, finite_excluded hz hp hs⟩⟩

end
end Mhd.Kyp.Hall.Locality.DefectResonance
