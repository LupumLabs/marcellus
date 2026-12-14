import Navier.Arithmetic.PackedConvolution
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate.Native
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessArithmetic

/-! Signed Kronecker substitution for reusable one-dimensional physical moments. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessPacked

open Finset Polynomial

/-- Little-endian signed integer in fixed-width lanes. -/
def pack (bits : ℕ) (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  Nat.rec 0 (fun i total => total + (f i <<< (bits*i))) n

/-- One pass checks an absolute bound on every used coefficient. -/
def within (bound : ℕ) (f : ℕ → ℤ) (n : ℕ) : Bool :=
  Nat.rec true (fun i ok => ok && decide ((f i).natAbs ≤ bound)) n

theorem within_iff (bound : ℕ) (f : ℕ → ℤ) (n : ℕ) :
    within bound f n = true ↔ ∀ i < n, (f i).natAbs ≤ bound := by
  induction n with
  | zero => simp [within]
  | succ n ih =>
    change (within bound f n && decide ((f n).natAbs ≤ bound)) = true ↔ _
    simp only [Bool.and_eq_true, decide_eq_true_eq, ih]
    exact ⟨fun h i hi => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim (h.1 i)
      (fun e => e ▸ h.2), fun h => ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)⟩⟩

/-- A producer supplies numerical literals and two independent kernel-checkable equalities.
Each binding serves every contraction that uses the same direction, weights and lane width. -/
structure Binding (bits n : ℕ) (f : ℕ → ℤ) where
  value : ℤ
  bound : ℕ
  packed : pack bits f n = value
  bounded : within bound f n = true

/-- Reverse the first m+1 slots. Only indices at most m are used. -/
def reversed (m : ℕ) (f : ℕ → ℤ) (i : ℕ) : ℤ := f (m-i)

/-- The balanced digit at place m in a product. Arithmetic right shift implements signed
Euclidean division by a power of two. The rounding bias is zero at place zero. -/
def center (bits m : ℕ) (x y : ℤ) : ℤ :=
  Navier.Arithmetic.PackedConvolution.center bits m x y

private theorem pack_eq (bits : ℕ) (f : ℕ → ℤ) (n : ℕ) :
    pack bits f n = ∑ i ∈ range n, f i*((2:ℤ)^bits)^i := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    change pack bits f n + (f n <<< (bits*n)) = _
    rw [ih,sum_range_succ,Int.shiftLeft_eq,pow_mul]

/-- Independently checked consecutive chunks concatenate by one shift. This lets a data
module check a large binding without a single deep reduction over the whole vector. -/
theorem pack_add (bits : ℕ) (f : ℕ → ℤ) (a b : ℕ) :
    pack bits f (a+b) = pack bits f a + (pack bits (fun j => f (a+j)) b <<< (bits*a)) := by
  rw [pack_eq,pack_eq,pack_eq,sum_range_add,Int.shiftLeft_eq,pow_mul,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add]
  ring

/-- Raw offset-binary source literals have an a priori bound independent of the row length. -/
theorem within_mantissa (source lowBits n : ℕ) :
    within (2^lowBits) (packedMantissa source (lowBits+1)) n = true := by
  rw [within_iff]
  intro i _
  rw [← Nat.cast_le (α := ℤ),Int.natCast_natAbs,abs_le]
  let digit := (source >>> ((lowBits+1)*i)) % 2^(lowBits+1)
  have hn : digit < 2^lowBits*2 := by
    rw [← Nat.pow_succ]
    exact Nat.mod_lt _ (by positivity)
  have hc : (digit : ℤ) < (2:ℤ)^lowBits*2 := by exact_mod_cast hn
  have hzero : 0 ≤ (digit:ℤ) := by positivity
  change -((2^lowBits : ℕ) : ℤ) ≤ (digit : ℤ) - (2:ℤ)^lowBits ∧
    (digit : ℤ) - (2:ℤ)^lowBits ≤ ((2^lowBits : ℕ) : ℤ)
  push_cast
  constructor <;> linarith

/-- The rounded Legendre weights and reversal preserve an explicit magnitude estimate.
This bound also applies to wide exact common denominators. -/
theorem within_weighted_reverse (D bound m : ℕ) (b : ℕ → ℤ) (hb : within bound b (m+1) = true) :
    within (D*bound) (reversed m (fun i => legendreWeightNumerator D i * b i)) (m+1) = true := by
  rw [within_iff] at hb ⊢
  intro i _
  simp only [reversed,legendreWeightNumerator,Int.natAbs_mul]
  exact Nat.mul_le_mul (Nat.div_le_self _ _) (hb (m-i) (by omega))

/-- The kernel-checked product of two bound integer factors computes their ordinary signed dot. -/
theorem dot {bits m : ℕ} (hbits : 0 < bits) (a b : ℕ → ℤ)
    (x : Binding bits (m+1) a) (y : Binding bits (m+1) (reversed m b))
    (width : (m+1)*x.bound*y.bound < 2^(bits-1)) :
    center bits m x.value y.value = ∑ i ∈ range (m+1), a i*b i := by
  rw [← x.packed, ← y.packed, pack_eq, pack_eq]
  refine (Navier.Arithmetic.PackedConvolution.coefficient hbits (Nat.lt_succ_self m)
    a (reversed m b) ((within_iff _ _ _).mp x.bounded)
    ((within_iff _ _ _).mp y.bounded) width).trans ?_
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [reversed, show m - (m - i) = i by omega]

/-- The factor on the reversed side includes the integer mass numerator or other exact
per-index weight. This is the same weighted sum used by the scalar replay. -/
theorem weightedDot {bits m : ℕ} (hbits : 0 < bits) (w a b : ℕ → ℤ)
    (x : Binding bits (m+1) a) (y : Binding bits (m+1) (reversed m (fun i => w i*b i)))
    (width : (m+1)*x.bound*y.bound < 2^(bits-1)) :
    center bits m x.value y.value = weightedNumerator w a b (m+1) := by
  rw [dot hbits a (fun i => w i*b i) x y width,weightedNumerator_eq]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Scaled contraction in precisely the finite-index sum used by the separated tensor ledger. -/
theorem packedMoment {bits m : ℕ} (hbits : 0 < bits) (w a b : ℕ → ℤ)
    (x : Binding bits (m+1) a) (y : Binding bits (m+1) (reversed m (fun i => w i*b i)))
    (width : (m+1)*x.bound*y.bound < 2^(bits-1)) (D ea eb : ℕ) :
    (center bits m x.value y.value : ℚ)/((D : ℚ)*2^(ea+eb)) =
      ∑ i : Fin (m+1), ((w i : ℚ)/D)*((a i : ℚ)/2^ea)*((b i : ℚ)/2^eb) := by
  rw [weightedDot hbits w a b x y width]
  change dyadicWeightedDot w a b (m+1) D ea eb = _
  rw [dyadicWeightedDot_eq]
  exact (Fin.sum_univ_eq_sum_range (fun i => ((w i : ℚ)/D)*((a i : ℚ)/2^ea)*((b i : ℚ)/2^eb)) _).symm

/-- The exact shifted-Legendre squared mass in one coordinate. -/
def weight (i : ℕ) : ℚ := 1/(2*(i : ℚ)+1)

/-- The common integer denominator can be dyadic. Divisibility is unnecessary for the
outward comparison. -/
def roundedWeight (D i : ℕ) : ℚ := (legendreWeightNumerator D i : ℚ)/D

/-- One-sided relative error, uniform for all odd denominators at most M. -/
theorem weight_bounds {D M i : ℕ} (hD : 0 < D) (hi : 2*i+1 ≤ M) :
    (1-(M:ℚ)/D)*weight i ≤ roundedWeight D i ∧ roundedWeight D i ≤ weight i := by
  let den := 2*i+1
  have hz : 0 < den := by dsimp [den]; omega
  have h := Nat.div_add_mod D den
  have hq : (den : ℚ)*(D/den : ℕ) + (D%den : ℕ) = D := by exact_mod_cast h
  have hm : ((D%den : ℕ) : ℚ) ≤ M := by exact_mod_cast (Nat.mod_lt D hz).le.trans hi
  have hn : 0 ≤ ((D%den : ℕ) : ℚ) := by positivity
  have hDr : (0:ℚ) < D := by exact_mod_cast hD
  have hden : (0:ℚ) < den := by exact_mod_cast hz
  have he : weight i = 1/(den : ℚ) := by simp [weight,den]
  rw [he]
  change (1-(M:ℚ)/D)*(1/(den : ℚ)) ≤ ((D/den : ℕ):ℚ)/D ∧
    ((D/den : ℕ):ℚ)/D ≤ 1/(den : ℚ)
  constructor
  · rw [mul_one_div,div_le_div_iff₀ hden hDr,sub_mul,one_mul,div_mul_cancel₀ _ hDr.ne']
    linarith only [hq,hm,show (den:ℚ)*(D/den : ℕ) = ((D/den : ℕ):ℚ)*den by ring]
  · rw [div_le_div_iff₀ hDr hden,one_mul]
    linarith only [hq,hn,show (den:ℚ)*(D/den : ℕ) = ((D/den : ℕ):ℚ)*den by ring]

/-- A physical squared energy summed over arbitrary tensor slots, with rational cell areas.
The coefficients may already contain cancellations between several signed fields. -/
def energy {ι : Type*} (slots : Finset ι) (wx : ℕ → ℚ) (ix iy : ι → ℕ)
    (area coeff : ι → ℚ) : ℚ :=
  ∑ s ∈ slots, (area s*(coeff s)^2)*(wx (ix s)*wx (iy s))

/-- The tensor-product rounded mass sandwiches the complete physical squared residual.
The same metric applies to every cross term in an exact separated expansion. -/
theorem energy_bounds {ι : Type*} (slots : Finset ι) (ix iy : ι → ℕ) (area coeff : ι → ℚ)
    {D M : ℕ} (hD : 0 < D) (hM : M ≤ D) (harea : ∀ s ∈ slots, 0 ≤ area s)
    (cap : ∀ s ∈ slots, 2*ix s+1 ≤ M ∧ 2*iy s+1 ≤ M) :
    (1-(M:ℚ)/D)^2 * energy slots weight ix iy area coeff ≤
      energy slots (roundedWeight D) ix iy area coeff ∧
    energy slots (roundedWeight D) ix iy area coeff ≤ energy slots weight ix iy area coeff := by
  have hDr : (0 : ℚ) < D := by exact_mod_cast hD
  have hrel : 0 ≤ 1-(M:ℚ)/D := sub_nonneg.mpr ((div_le_one hDr).mpr (by exact_mod_cast hM))
  have pos (i : ℕ) : 0 ≤ weight i := by unfold weight; positivity
  have rpos (i : ℕ) : 0 ≤ roundedWeight D i := by
    change 0 ≤ ((D / (2*i+1) : ℕ) : ℚ)/(D : ℚ)
    positivity
  simp only [energy,Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro s hs
    have hx := (weight_bounds hD (cap s hs).1).1
    have hy := (weight_bounds hD (cap s hs).2).1
    have h := mul_le_mul hx hy (mul_nonneg hrel (pos _)) (rpos _)
    convert mul_le_mul_of_nonneg_left h (mul_nonneg (harea s hs) (sq_nonneg (coeff s))) using 1
    ring
  · apply Finset.sum_le_sum
    intro s hs
    exact mul_le_mul_of_nonneg_left (mul_le_mul (weight_bounds hD (cap s hs).1).2
      (weight_bounds hD (cap s hs).2).2 (rpos _) (pos _)) (mul_nonneg (harea s hs) (sq_nonneg _))

/-- A rounded residual-versus-trial comparison yields the desired exact upper ratio. -/
theorem residual_ratio {r u rr uu a t : ℚ} (ht : 0 < t) (ha : 0 ≤ a)
    (r_lower : t^2*r ≤ rr) (u_upper : uu ≤ u) (check : rr ≤ t^2*(a*uu)) : r ≤ a*u := by
  exact (le_of_mul_le_mul_left (r_lower.trans (check.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left u_upper ha) (sq_nonneg _)))) (sq_pos_of_pos ht))

/-- The full replay through order 1601 fits this 40-bit rounding allowance. -/
theorem degree1601_rounding : (3205 : ℚ)/2^40 < 3/1000000000 := by norm_num

open RangeCertificate

/-- Rounded pairing on the actual five RT cell slots, with unit coarse area and quarter fine area. -/
def slotGram {k : ℕ} (D : ℕ) (x y : Slot k → ℚ) : ℚ :=
  ∑ s, (if s.1 = 0 then 1 else 1/4 : ℚ) * x s * y s *
    (roundedWeight D (degrees s.2).1 * roundedWeight D (degrees s.2).2)

/-- Uniform physical comparison for every field on the five original cells, including signed
residuals. The cap accounts for the order-`k+1` coordinate in each RT component. -/
theorem slotGram_bounds {k D : ℕ} (x : Slot k → ℚ) (hD : 2*(k+1)+1 ≤ D) :
    (1-((2*(k+1)+1 : ℕ) : ℚ)/D)^2 * massPair slotMass x x ≤ slotGram D x x ∧
      slotGram D x x ≤ massPair slotMass x x := by
  let ix (s : Slot k) := (degrees s.2).1
  let iy (s : Slot k) := (degrees s.2).2
  let area (s : Slot k) : ℚ := if s.1 = 0 then 1 else 1/4
  have ha (s : Slot k) : 0 ≤ area s := by dsimp [area]; split <;> norm_num
  have hcap (s : Slot k) : 2*ix s+1 ≤ 2*(k+1)+1 ∧ 2*iy s+1 ≤ 2*(k+1)+1 := by
    rcases s with ⟨_, ⟨i,j⟩ | ⟨i,j⟩⟩ <;> simp only [ix,iy,degrees] <;>
      have hi := i.isLt <;> have hj := j.isLt <;> omega
  have e : energy univ weight ix iy area x = massPair slotMass x x := by
    unfold energy massPair dotProduct
    apply Finset.sum_congr rfl
    intro s _
    simp only [weight, ix, iy, area, slotMass, div_eq_mul_inv, mul_inv_rev]
    ring
  have er : energy univ (roundedWeight D) ix iy area x = slotGram D x x := by
    unfold energy slotGram
    apply Finset.sum_congr rfl
    intro s _
    dsimp only [ix,iy,area]
    ring
  simpa only [e,er] using energy_bounds univ ix iy area x (by omega : 0<D) hD
    (fun s _ => ha s) (fun s _ => hcap s)

private theorem defect_add {k : ℕ} (D : ℕ) (x y : Slot k → ℚ) (c : ℚ) :
    let z := fun i => x i + c*y i
    massPair slotMass z z - slotGram D z z =
      (massPair slotMass x x - slotGram D x x) + 2*c*(massPair slotMass x y - slotGram D x y) +
        c^2*(massPair slotMass y y - slotGram D y y) := by
  dsimp only
  unfold massPair slotGram dotProduct
  simp only [mul_sub,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- A two-sided, signed mixed-moment bound using only rounded diagonal masses on the
right. The estimate applies equally to a negative cross term and a positive one. -/
theorem slotGram_cross_error {k D : ℕ} (x y : Slot k → ℚ) (hD : 2*(k+1)+1 ≤ D) :
    let t := 1-((2*(k+1)+1 : ℕ) : ℚ)/D
    t^2 * |2*(massPair slotMass x y - slotGram D x y)| ≤
      (1-t^2)*(slotGram D x x + slotGram D y y) := by
  dsimp only
  have h (c : ℚ) := sub_nonneg.mpr (slotGram_bounds (fun i => x i + c*y i) hD).2
  have hp := h 1
  have hm := h (-1)
  rw [defect_add] at hp hm
  have he : |2*(massPair slotMass x y-slotGram D x y)| ≤
      (massPair slotMass x x-slotGram D x x) + (massPair slotMass y y-slotGram D y y) := by
    apply abs_le.mpr
    constructor <;> linarith
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
  nlinarith only [(slotGram_bounds x hD).1, (slotGram_bounds y hD).1]

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessPacked
