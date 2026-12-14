import Navier.Analysis.ShearMoments
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
#. Polarizing the quartic at the second sensor

The homogeneous numerator is twice the frozen cubic pairing plus the
squared adjoint correction. The two lists per coefficient are replayed
from ordered Fourier interactions in Rust. The analytic identification
with a weak optimum is separate.
-/

namespace Navier.Shear.Nonlinear.Crossover

open Real Set Polynomial

set_option autoImplicit false

def secondQuarticPositive : List Term :=
  [⟨17, 0, 4293, 196⟩, ⟨18, 1, 20061, 77⟩, ⟨18, 2, 36, 1⟩,
   ⟨20, 0, 83662691165628629, 6657660581880000⟩, ⟨20, 1, 142507, 1925⟩, ⟨20, 2, 36, 1⟩,
   ⟨21, 1, 90, 11⟩, ⟨22, 0, 436734357119, 555208500⟩, ⟨23, 1, 1623, 275⟩,
   ⟨24, 0, 235098889, 323400⟩, ⟨24, 1, 3, 1⟩, ⟨26, 0, 646580555225879, 279428380000⟩,
   ⟨26, 1, 91, 25⟩, ⟨28, 0, 4537, 16⟩, ⟨30, 0, 6549832, 88935⟩, ⟨32, 0, 1222357, 24200⟩,
   ⟨34, 0, 1318155767791, 17573556000⟩, ⟨36, 0, 3086667, 2447200⟩,
   ⟨38, 0, 2543523639, 2077825750⟩, ⟨39, 0, 507996529, 523089000⟩,
   ⟨41, 0, 740394503, 164038875⟩, ⟨43, 0, 22680981, 17589250⟩, ⟨44, 0, 9, 200⟩,
   ⟨45, 0, 2161331, 4588500⟩, ⟨48, 0, 114073847401, 4910429160⟩, ⟨50, 0, 361316857, 2766400⟩,
   ⟨52, 0, 6669, 320⟩, ⟨54, 0, 18221500547, 8184048600⟩, ⟨56, 0, 1089, 1805⟩,
   ⟨58, 0, 14454479511, 24919378750⟩, ⟨59, 0, 27, 1150⟩, ⟨60, 0, 153, 490000⟩,
   ⟨61, 0, 66313953, 1311546250⟩, ⟨63, 0, 12447, 245000⟩, ⟨65, 0, 297, 10925⟩,
   ⟨67, 0, 369, 3325⟩, ⟨69, 0, 1036647, 17589250⟩, ⟨72, 0, 81, 264500⟩, ⟨74, 0, 54, 20125⟩,
   ⟨76, 0, 15431, 4802000⟩, ⟨82, 0, 15431, 4802000⟩, ⟨83, 0, 18, 60025⟩, ⟨89, 0, 18, 60025⟩,
   ⟨90, 0, 72, 1500625⟩, ⟨91, 0, 9, 4900⟩, ⟨96, 0, 72, 1500625⟩, ⟨98, 0, 18, 30625⟩,
   ⟨100, 0, 9, 20000⟩, ⟨106, 0, 9, 20000⟩]

def secondQuarticNegative : List Term :=
  [⟨17, 1, 648, 7⟩, ⟨18, 0, 105095304579, 3424590400⟩, ⟨19, 0, 2224270734253, 590741844000⟩,
   ⟨19, 1, 465832, 1925⟩, ⟨19, 2, 72, 1⟩, ⟨21, 0, 26237697, 91960⟩, ⟨22, 1, 4698, 275⟩,
   ⟨23, 0, 62886892432218383, 87600797130000⟩, ⟨25, 0, 501596241, 281750⟩, ⟨25, 1, 16, 25⟩,
   ⟨27, 0, 61331131, 46200⟩, ⟨27, 1, 3, 1⟩, ⟨29, 0, 4692089, 169400⟩, ⟨31, 0, 5939277, 84700⟩,
   ⟨33, 0, 130065347, 1778700⟩, ⟨35, 0, 77509579577, 2624622000⟩,
   ⟨37, 0, 4199302969, 2529527000⟩, ⟨40, 0, 31064786, 9984975⟩, ⟨42, 0, 3652913, 1147125⟩,
   ⟨46, 0, 20306871, 35178500⟩, ⟨47, 0, 78721, 345800⟩, ⟨49, 0, 16538751, 185150⟩,
   ⟨51, 0, 929115773009, 10912064800⟩, ⟨53, 0, 58681, 49400⟩, ⟨55, 0, 29715282, 28511875⟩,
   ⟨57, 0, 550661, 454860⟩, ⟨62, 0, 1107, 21850⟩, ⟨64, 0, 6012, 76475⟩,
   ⟨66, 0, 543516777, 4924990000⟩, ⟨70, 0, 198, 3325⟩, ⟨71, 0, 27, 20125⟩, ⟨77, 0, 27, 20125⟩,
   ⟨79, 0, 15431, 2401000⟩, ⟨86, 0, 36, 60025⟩, ⟨88, 0, 9, 9800⟩, ⟨93, 0, 144, 1500625⟩,
   ⟨94, 0, 9, 9800⟩, ⟨95, 0, 9, 30625⟩, ⟨101, 0, 9, 30625⟩, ⟨103, 0, 9, 10000⟩]

def mixedQuarticPositive : List Term :=
  [⟨6, 0, 576, 1⟩, ⟨8, 0, 26937, 5⟩, ⟨10, 0, 64281, 100⟩, ⟨11, 0, 17702352, 2695⟩,
   ⟨12, 1, 15356673, 1925⟩, ⟨12, 2, 72, 1⟩, ⟨13, 0, 271162326738390389, 10280530260000⟩,
   ⟨14, 1, 3010963, 1155⟩, ⟨14, 2, 72, 1⟩, ⟨15, 1, 32346, 275⟩,
   ⟨16, 0, 39460090040003863, 5140265130000⟩, ⟨17, 1, 652019, 5775⟩,
   ⟨18, 0, 1276289340413, 315315000⟩, ⟨19, 1, 27932, 75⟩,
   ⟨20, 0, 1095368313714169535497909, 217880234484412500000⟩,
   ⟨22, 0, 383102508780527, 333783450000⟩, ⟨22, 1, 576, 1⟩,
   ⟨24, 0, 4240832724924619, 2855702850000⟩, ⟨24, 1, 24876, 175⟩,
   ⟨26, 0, 20922253375307, 46729683000⟩, ⟨26, 1, 24876, 175⟩,
   ⟨28, 0, 461708797752113, 514026513000⟩, ⟨28, 1, 7128, 25⟩,
   ⟨30, 0, 28596824838031277, 26999372400000⟩, ⟨31, 1, 72, 25⟩,
   ⟨32, 0, 281765968147259, 1371799406250⟩, ⟨34, 0, 177116552269, 2890387500⟩,
   ⟨36, 0, 690188905721981, 2906697543750⟩, ⟨38, 0, 904623416643263, 30179586937500⟩,
   ⟨39, 0, 106451924666922509, 15017937309375000⟩, ⟨41, 0, 31306681383, 10817056250⟩,
   ⟨43, 0, 8376835573, 10227035000⟩, ⟨46, 0, 21450300187, 65453024000⟩,
   ⟨47, 0, 85710828601, 1105479375000⟩, ⟨48, 0, 107453124819003, 914776812950000⟩,
   ⟨50, 0, 199946208029, 2901883359375⟩, ⟨52, 0, 22201661, 1708252000⟩, ⟨54, 0, 63207, 8254246⟩,
   ⟨56, 0, 364973548, 30546140625⟩, ⟨58, 0, 1, 18772⟩, ⟨60, 0, 16416, 8421875⟩,
   ⟨64, 0, 467856, 2316015625⟩, ⟨65, 0, 48, 21875⟩, ⟨69, 0, 1707462, 1305390625⟩,
   ⟨71, 0, 4, 4375⟩, ⟨73, 0, 36936, 52215625⟩, ⟨75, 0, 6558, 26640625⟩,
   ⟨78, 0, 15564, 37296875⟩, ⟨80, 0, 22, 46875⟩, ⟨82, 0, 729, 4708900⟩, ⟨84, 0, 9, 27125⟩,
   ⟨86, 0, 29, 112500⟩, ⟨92, 0, 1, 22500⟩]

def mixedQuarticNegative : List Term :=
  [⟨7, 0, 2880, 1⟩, ⟨9, 0, 21942, 5⟩, ⟨11, 1, 18792, 7⟩, ⟨12, 0, 2231059082127, 110110000⟩,
   ⟨13, 1, 45621434, 5775⟩, ⟨13, 2, 144, 1⟩,
   ⟨14, 0, 153063494383075497102876721, 12201293131127100000000⟩,
   ⟨15, 0, 153379192517, 38538500⟩, ⟨16, 1, 271108, 1155⟩,
   ⟨17, 0, 2217732170243556980357761, 435760468968825000000⟩, ⟨18, 1, 267, 5⟩,
   ⟨19, 0, 1428011253083179, 292060518750⟩, ⟨20, 1, 42737, 75⟩, ⟨21, 0, 15164938151, 4777500⟩,
   ⟨21, 1, 33, 1⟩, ⟨23, 0, 190413403408151107, 199185273787500⟩, ⟨23, 1, 50076, 175⟩,
   ⟨25, 0, 918234028281299, 917904487500⟩, ⟨25, 1, 288, 1⟩,
   ⟨27, 0, 36166000937232157, 55686205575000⟩, ⟨27, 1, 24876, 175⟩,
   ⟨29, 0, 2435804711668079, 2336484150000⟩, ⟨29, 1, 3528, 25⟩,
   ⟨31, 0, 63426250987189, 95190095000⟩, ⟨32, 1, 72, 25⟩,
   ⟨33, 0, 1337093749004077, 42749006300000⟩, ⟨35, 0, 14503382313455414, 82993864078125⟩,
   ⟨37, 0, 12317296987, 81331250⟩, ⟨40, 0, 15476058487, 5382650000⟩,
   ⟨42, 0, 9287208841983829, 5532924271875000⟩, ⟨44, 0, 25317830454313, 28742463750000⟩,
   ⟨45, 0, 71308682253281409, 228694203237500000⟩, ⟨49, 0, 30315709, 899080000⟩,
   ⟨51, 0, 1117796454129, 10395191056250⟩, ⟨53, 0, 719156771, 30546140625⟩, ⟨55, 0, 23, 37544⟩,
   ⟨57, 0, 4048626, 2080203125⟩, ⟨59, 0, 17, 28875⟩, ⟨62, 0, 24, 21875⟩,
   ⟨63, 0, 31698, 261078125⟩, ⟨66, 0, 324, 189875⟩, ⟨67, 0, 935712, 2316015625⟩,
   ⟨68, 0, 34, 21875⟩, ⟨70, 0, 10889964, 71796484375⟩, ⟨72, 0, 5472, 6015625⟩,
   ⟨74, 0, 22, 109375⟩, ⟨76, 0, 183951, 924962500⟩, ⟨77, 0, 8, 15625⟩, ⟨79, 0, 729, 2354450⟩,
   ⟨81, 0, 27939, 74593750⟩, ⟨83, 0, 4, 9375⟩, ⟨87, 0, 9, 54250⟩, ⟨89, 0, 1, 11250⟩]

noncomputable section

/-- Translation-invariant fourth-order monomials have no phase.
The exponents are for A, conj A, D, conj D respectively. -/
theorem quartic_characters (i j m n : ℕ) (degree : i + j + m + n = 4)
    (invariant : i + 2 * m = j + 2 * n) : i = j ∧ m = n ∧ i + m = 2 := by omega

def secondNumerator (T : ℝ) :=
  eval secondQuarticPositive (exp (-T)) T - eval secondQuarticNegative (exp (-T)) T

def mixedNumerator (T : ℝ) :=
  eval mixedQuarticPositive (exp (-T)) T - eval mixedQuarticNegative (exp (-T)) T

def secondIsolated (T : ℝ) := secondNumerator T / secondGain T ^ 2

def mixedMoment (T : ℝ) := mixedNumerator T / (G T * secondGain T)

def mixingSlope (T : ℝ) := mixedMoment T - 2 * secondIsolated T

open scoped InnerProductSpace in
/-- The derivative b of a quadratic output has radial component 2q.
Optimize the squared-output coefficient over all tangent corrections. -/
theorem radial_projection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {h b : H} {q : ℝ} (unit : ‖h‖ = 1) (radial : ⟪b,h⟫_ℝ = 2*q) (c : ℝ) :
    IsGreatest {v : ℝ | ∃ z : H, ⟪z,h⟫_ℝ = 0 ∧
      q^2 + 2 * (c + ⟪b,z⟫_ℝ) - ‖z‖^2 = v} (2*c + ‖b‖^2 - 3*q^2) := by
  let p := b - (2*q) • h
  have tangent : ⟪p,h⟫_ℝ = 0 := by
    simp [p, inner_sub_left, real_inner_smul_left, unit, radial]
  have gap (z : H) (hz : ⟪z,h⟫_ℝ = 0) :
      2*c + ‖b‖^2 - 3*q^2 - (q^2 + 2 * (c + ⟪b,z⟫_ℝ) - ‖z‖^2) = ‖z - p‖^2 := by
    unfold p
    rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, radial, hz, real_inner_comm b z, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, unit]
    ring
  constructor
  · refine ⟨p, tangent, ?_⟩
    exact (sub_eq_zero.mp (by simpa using gap p tangent :
      2*c + ‖b‖^2 - 3*q^2 - (q^2 + 2 * (c + ⟪b,p⟫_ℝ) - ‖p‖^2) = 0)).symm
  · rintro _ ⟨z, hz, rfl⟩
    exact sub_nonneg.mp ((sq_nonneg _).trans_eq (gap z hz).symm)

/-- Differentiating the cubic tilt also differentiates its normalizer.
The resulting term is quadratic in the transverse fraction. -/
theorem tilt_derivative (d t : ℝ) :
    HasDerivAt (fun w : ℝ => 2 * d * t * √(1 - t) * √w / √(t + w * (1 - t)))
      (d * t^2 * √(1 - t)) 1 := by
  have a := hasDerivAt_id' (1 : ℝ)
  have eq : t + 1 * (1 - t) = 1 := by ring
  have b := ((a.mul_const (1 - t)).const_add t).sqrt (by simpa only [eq] using one_ne_zero)
  apply (((a.sqrt one_ne_zero).const_mul (2 * d * t * √(1 - t))).div b
    (by simp)).congr_deriv
  simp
  ring

/-- Removing the radial gradient costs 4q² and squaring adds q².
Differentiating the cubic weight at unity adds the last term. -/
def supportQuartic (T l t : ℝ) :=
  isolated T * t^2 + mixedMoment T * t * (1 - t) + secondIsolated T * (1 - t)^2 -
    3 * (coupling T)^2 * t^2 * (1 - t) + l * coupling T * t^2 * √(1 - t)

theorem support_slope (T l : ℝ) : HasDerivAt (supportQuartic T l) (mixingSlope T) 0 := by
  have a := hasDerivAt_id' (0 : ℝ)
  have b := a.const_sub 1
  have c := a.pow 2
  have d := ((c.const_mul (isolated T)).add (((a.const_mul (mixedMoment T)).mul b))).add
    ((b.pow 2).const_mul (secondIsolated T))
  have e := (d.sub ((c.const_mul (3 * (coupling T)^2)).mul b)).add
    ((c.const_mul (l * coupling T)).mul (b.sqrt (by norm_num)))
  apply e.congr_deriv
  simp [mixingSlope]
  ring

/-- The full quartic contributes only a quadratic residual after
subtracting its value and slope at the pure second direction. -/
theorem support_remainder (T l : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |supportQuartic T l t - secondIsolated T - mixingSlope T * t| ≤
      (|isolated T - mixedMoment T + secondIsolated T| + 3 * (coupling T)^2 +
        |l * coupling T|) * t^2 := by
  have bound : √(1 - t) ≤ 1 := (Real.sqrt_le_left zero_le_one).mpr (by linarith only [ht.1])
  have eq : supportQuartic T l t - secondIsolated T - mixingSlope T * t =
      (isolated T - mixedMoment T + secondIsolated T - 3 * (coupling T)^2 * (1 - t) +
        l * coupling T * √(1 - t)) * t^2 := by
    unfold supportQuartic mixingSlope
    ring
  rw [eq, abs_mul, abs_of_nonneg (sq_nonneg t)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add le_rfl ?_)) ?_)
  · rw [abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ht.2))]
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ ht.1)
  · rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_of_le_one_right (abs_nonneg _) bound

variable {T : ℝ}

theorem second_loss_box (p : LinearPeak T) :
    -secondNumerator T * 10^10 ∈ Icc (280443 : ℝ) 280533 := by
  rw [secondNumerator, neg_sub]
  exact_mod_cast p.enclose_difference secondQuarticNegative secondQuarticPositive 280443 280533
    (by decide +kernel) (by decide +kernel)

theorem mixed_numerator_box (p : LinearPeak T) :
    mixedNumerator T * 10^10 ∈ Icc (1591557974 : ℝ) 1591576834 := by
  exact_mod_cast p.enclose_difference mixedQuarticPositive mixedQuarticNegative 1591557974 1591576834
    (by decide +kernel) (by decide +kernel)

end
end Navier.Shear.Nonlinear.Crossover

/-- info: 'Navier.Shear.Nonlinear.Crossover.quartic_characters' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.quartic_characters

/-- info: 'Navier.Shear.Nonlinear.Crossover.support_slope' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.support_slope

/-- info: 'Navier.Shear.Nonlinear.Crossover.second_loss_box' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.second_loss_box

/-- info: 'Navier.Shear.Nonlinear.Crossover.mixed_numerator_box' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.mixed_numerator_box

/-- info: 'Navier.Shear.Nonlinear.Crossover.tilt_derivative' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.tilt_derivative

/-- info: 'Navier.Shear.Nonlinear.Crossover.radial_projection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.radial_projection

/-- info: 'Navier.Shear.Nonlinear.Crossover.support_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.support_remainder
