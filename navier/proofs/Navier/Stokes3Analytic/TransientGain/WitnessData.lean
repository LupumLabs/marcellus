import Navier.Stokes3Analytic.Class
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The exact seven-row initial perturbation and the relevant equilibrium rows. -/

set_option autoImplicit false

namespace Navier.Stokes3Analytic.TransientGain

abbrev RationalRow := Fin 3 → ℚ
abbrev RealRow := Fin 3 → ℝ

/-- The Cartesian bilinear pairing. The seven positive-sector witness rows are real. -/
def rowDot {R : Type*} [AddCommMonoid R] [Mul R] (u v : Fin 3 → R) : R :=
  ∑ j, u j * v j

noncomputable def rowReal (u : RationalRow) : RealRow := fun j => (u j : ℝ)

def shiftedNormal (l : Mode) : Mode := ![960 * l 0 + 15, 640 * l 1, 384 * l 2]

def rationalNormal (l : Mode) : RationalRow := fun j => (shiftedNormal l j : ℚ)

/-- `κ_l + b` for lengths `(2,3,5)` and `b = (π/64,0,0)`. -/
noncomputable def shiftedFrequency (l : Mode) : RealRow :=
  fun j => (Real.pi / 960) * (shiftedNormal l j : ℝ)

def witnessModes : Fin 7 → Mode :=
  ![![0, 0, 0], ![-2, -1, 1], ![-1, -1, -1], ![-1, 1, -2],
    ![1, -1, 2], ![1, 1, 1], ![2, 1, -1]]

private def signedForceNumerators : Fin 7 → Mode :=
  ![![0, 0, 0], ![-8, 12, -20], ![-20, 60, -50], ![-10, -45, -25],
    ![10, 45, 25], ![20, -60, 50], ![8, -12, 20]]

/-- `w₀=e_y` and `w_l=-(l₂/5) P_b(l) s_l` on the six forced rows.
Here `s_l` is the signed force velocity amplitude divided by two. -/
def witnessRows (i : Fin 7) : RationalRow :=
  if i = 0 then ![0, 1, 0] else
    let l := witnessModes i
    let d := rationalNormal l
    let s : RationalRow := fun j => (signedForceNumerators i j : ℚ) / 400
    let normal := rowDot d s / rowDot d d
    fun j => -(l 1 : ℚ) / 5 * (s j - d j * normal)

theorem witnessModes_injective : Function.Injective witnessModes := by
  decide +kernel

theorem witnessModes_primitive (i : Fin 7) :
    let l := witnessModes i
    (-l 0 + 5 * l 1 + 3 * l 2) % 7 = 0 := by
  fin_cases i <;> decide +kernel

theorem witnessRows_solenoidal (i : Fin 7) :
    rowDot (rationalNormal (witnessModes i)) (witnessRows i) = 0 := by
  fin_cases i <;> decide +kernel

/-- Comparison with the archived exact witness coefficients, in the order above. -/
theorem witnessRows_eq_archive (i : Fin 7) :
    witnessRows i =
      (![![0, 1, 0],
        ![-2107328 / 523260125, 12539043 / 2093040500, -4183777 / 418608100],
        ![-366064 / 36252025, 4340643 / 145008100, -290477 / 11600648],
        ![238328 / 47311225, 17012841 / 756979600, 1897057 / 151395920],
        ![241928 / 48751225, 17569641 / 780019600, 1945441 / 156003920],
        ![-373264 / 37692025, 4532643 / 150768100, -1505377 / 60307240],
        ![-2136128 / 537660125, 12923043 / 2150640500, -860717 / 86025620]] :
        Fin 7 → RationalRow) i := by
  fin_cases i <;> decide +kernel

def witnessSupport : Finset Mode := Finset.univ.image witnessModes

def witness (l : Mode) : RationalRow := fun j =>
  ∑ i : Fin 7, if witnessModes i = l then witnessRows i j else 0

theorem witness_at_mode (i : Fin 7) : witness (witnessModes i) = witnessRows i := by
  funext j
  simp [witness, witnessModes_injective.eq_iff]

theorem witness_eq_zero {l : Mode} (h : l ∉ witnessSupport) : witness l = 0 := by
  funext j
  have hne (i : Fin 7) : witnessModes i ≠ l := fun hi => h (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
  simp [witness, hne]

theorem witness_shifted_solenoidal (l : Mode) :
    rowDot (shiftedFrequency l) (rowReal (witness l)) = 0 := by
  by_cases h : l ∈ witnessSupport
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    rw [witness_at_mode]
    have hzero := congrArg (fun x : ℚ => (x : ℝ)) (witnessRows_solenoidal i)
    simp only [rowDot, rationalNormal, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast,
      Rat.cast_zero] at hzero
    simp only [rowDot, shiftedFrequency, rowReal, mul_assoc, ← Finset.mul_sum, hzero,
      mul_zero]
  · simp [witness_eq_zero h, rowDot, rowReal]

/- The 24 nonzero rows of `equilibrium/trial_48.tsv` on the difference set of
   `witnessModes`. The archive SHA-256 is
   013079f9cab17dbac405cc131f4c90cbf07a7d9672ea471afcadd2dbc72c0284.
   The missing zero row is the zero coefficient of the mean-zero trial. -/
def trialDifferenceWords : Fin 24 → Mode × Mode :=
  ![(![-4, -2, 2], ![18752339955852, -145097232034320, -148067020277940]),
    (![-3, -2, 0], ![1591090208886500, -3579952969994625, -627226459345350]),
    (![-3, 0, -1], ![-3513325641541164, 15803111418615540, 26349942311558730]),
    (![-2, -2, -2], ![8373228802020, 1446689517086610, -2432082267149400]),
    (![-2, -1, 1], ![-91112674076245934, 138763656960474840, -224290608780438270]),
    (![-2, 0, -3], ![-34064713936063062, 32495245335993750, 56774523226771770]),
    (![-2, 2, -4], ![906221478236528, -412634200267860, -1476638681352210]),
    (![-1, -2, 3], ![-18610489412821800, 16308208305224064, 2611490272897460]),
    (![-1, -1, -1], ![-223431123671082240, 682366551529086000, -578699776704104400]),
    (![-1, 0, 2], ![52726557807936144, -82889207653824300, 65908197259920180]),
    (![-1, 1, -2], ![-159111054090638112, -457132193700890760, -182054677137444660]),
    (![0, -2, 1], ![44765944592033920, 28175444246196948, 93918147487323160]),
    (![0, 2, -1], ![-44765944592033920, -28175444246196948, -93918147487323160]),
    (![1, -1, 2], ![159111054090638112, 457132193700890760, 182054677137444660]),
    (![1, 0, -2], ![-52726557807936144, 82889207653824300, -65908197259920180]),
    (![1, 1, 1], ![223431123671082240, -682366551529086000, 578699776704104400]),
    (![1, 2, -3], ![18610489412821800, -16308208305224064, -2611490272897460]),
    (![2, -2, 4], ![-906221478236528, 412634200267860, 1476638681352210]),
    (![2, 0, 3], ![34064713936063062, -32495245335993750, -56774523226771770]),
    (![2, 1, -1], ![91112674076245934, -138763656960474840, 224290608780438270]),
    (![2, 2, 2], ![-8373228802020, -1446689517086610, 2432082267149400]),
    (![3, 0, 1], ![3513325641541164, -15803111418615540, -26349942311558730]),
    (![3, 2, 0], ![-1591090208886500, 3579952969994625, 627226459345350]),
    (![4, 2, -2], ![-18752339955852, 145097232034320, 148067020277940])]

def witnessDifferences : Finset Mode :=
  (Finset.univ : Finset (Fin 7 × Fin 7)).image fun p => witnessModes p.1 - witnessModes p.2

/-- Exact key coverage, including the zero difference. -/
theorem trialDifferenceWords_keys :
    witnessDifferences = insert 0 (Finset.univ.image fun i => (trialDifferenceWords i).1) := by
  decide +kernel

theorem trialDifferenceWords_keys_injective :
    Function.Injective (fun i => (trialDifferenceWords i).1) := by
  decide +kernel

/-- Real `a_l` in the convention `ŷ_l = -i a_l`, decoded from `N/2^62`. -/
def trialOnDifferences (l : Mode) : RationalRow := fun j =>
  (∑ i : Fin 24, if (trialDifferenceWords i).1 = l then ((trialDifferenceWords i).2 j : ℚ)
    else 0) / 2 ^ 62

theorem trialOnDifferences_at_key (i : Fin 24) :
    trialOnDifferences (trialDifferenceWords i).1 = fun j => ((trialDifferenceWords i).2 j : ℚ) / 2 ^ 62 := by
  funext j
  simp [trialOnDifferences, trialDifferenceWords_keys_injective.eq_iff]

theorem trialOnDifferences_at_zero : trialOnDifferences 0 = 0 := by
  decide +kernel

/-- Agreement with the archived trial on the modes that can contribute to the form.
The full trial may have arbitrary additional rows outside the difference set. -/
def OnWitnessDifferences (base : Mode → RationalRow) : Prop :=
  ∀ l ∈ witnessDifferences, base l = trialOnDifferences l

/-- A full trial agrees on the form's input as soon as it supplies the 24
archived rows and has zero mean. -/
theorem onWitnessDifferences_of_rows {base : Mode → RationalRow} (hzero : base 0 = 0)
    (hrow : ∀ i : Fin 24, base (trialDifferenceWords i).1 =
      fun j => ((trialDifferenceWords i).2 j : ℚ) / 2 ^ 62) : OnWitnessDifferences base := by
  intro l hl
  rw [trialDifferenceWords_keys] at hl
  rcases Finset.mem_insert.mp hl with rfl | hl
  · rw [hzero, trialOnDifferences_at_zero]
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
    rw [hrow, trialOnDifferences_at_key]

end Navier.Stokes3Analytic.TransientGain
