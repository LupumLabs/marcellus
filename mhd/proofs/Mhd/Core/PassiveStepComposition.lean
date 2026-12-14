import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Composition of passive backward-Euler steps

The common kinetic metric is `M`. A generator `K` has units of inverse time.
The endpoint acceleration is `-K y`, the physical force is `-M K y`, and the
dissipated power is `yᵀ M K y`. Only that power is constrained by passivity.
-/

namespace Mhd.PassiveStepComposition

open Matrix

noncomputable section

variable {n : Type*} [Fintype n]

/-- The kinetic pairing with mass matrix `M`. -/
def pairing (M : Matrix n n ℝ) (x y : n → ℝ) : ℝ := x ⬝ᵥ (M *ᵥ y)

/-- Squared mass norm, twice the kinetic energy. -/
def normSq (M : Matrix n n ℝ) (x : n → ℝ) : ℝ := pairing M x x

/-- The normalized linear generator dissipates nonnegative physical power. -/
def Passive (M K : Matrix n n ℝ) : Prop := ∀ u, 0 ≤ pairing M u (K *ᵥ u)

variable [DecidableEq n]

/-- Every source `x` is recovered from its endpoint `T x` by the backward-Euler equation. -/
def IsBEMap (h : ℝ) (K T : Matrix n n ℝ) : Prop := (1 + h • K) * T = 1

/-- The symmetric endpoint form for a proposed single-step representation. -/
def endpointForm (M T : Matrix n n ℝ) : Matrix n n ℝ :=
  Tᵀ * M + M * T - (2 : ℝ) • (Tᵀ * M * T)

/-- The normalized generator obtained from an invertible endpoint map. -/
def generator (h : ℝ) (T : Matrix n n ℝ) : Matrix n n ℝ := h⁻¹ • (T⁻¹ - 1)

omit [DecidableEq n] in
private theorem pairing_comm {M : Matrix n n ℝ} (hM : M.IsHermitian) (x y : n → ℝ) :
    pairing M x y = pairing M y x := by
  have hs : Mᵀ = M := by simpa only [conjTranspose_eq_transpose_of_trivial] using hM.eq
  simpa only [pairing, hs] using dotProduct_transpose_mulVec M x y

omit [DecidableEq n] in
private theorem pull_pairing (T : Matrix n n ℝ) (x y : n → ℝ) :
    x ⬝ᵥ (Tᵀ *ᵥ y) = (T *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, vecMul_transpose]

omit [DecidableEq n] in
private theorem pairing_smul (M : Matrix n n ℝ) (x y : n → ℝ) (a : ℝ) :
    pairing M x (a • y) = a * pairing M x y := by
  simp only [pairing, mulVec_smul, dotProduct_smul, smul_eq_mul]

theorem step_increment {h : ℝ} {K T : Matrix n n ℝ} (hmap : IsBEMap h K T) (x : n → ℝ) :
    x - T *ᵥ x = h • (K *ᵥ (T *ᵥ x)) := by
  have hx := congrArg (fun A : Matrix n n ℝ ↦ A *ᵥ x) hmap
  simp only [← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec] at hx
  exact sub_eq_iff_eq_add.mpr (hx.symm.trans (add_comm _ _))

/-- The matrix representation is equivalent to the state equation for every source. -/
theorem isBEMap_iff_forall (h : ℝ) (K T : Matrix n n ℝ) :
    IsBEMap h K T ↔ ∀ x, x - T *ᵥ x = h • (K *ᵥ (T *ᵥ x)) := by
  refine ⟨step_increment, fun hx ↦ ext_iff_mulVec.mpr fun x ↦ ?_⟩
  simp only [← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec]
  rw [← hx, add_sub_cancel]

theorem passive_unit_mass {K : Matrix n n ℝ} (hK : K.PosSemidef) : Passive 1 K := by
  intro u
  simpa only [pairing, one_mulVec, star_trivial] using hK.dotProduct_mulVec_nonneg u

omit [DecidableEq n] in
private theorem endpoint_work {M : Matrix n n ℝ} (hM : M.IsHermitian)
    (T : Matrix n n ℝ) (x : n → ℝ) :
    x ⬝ᵥ (endpointForm M T *ᵥ x) = 2 * pairing M (T *ᵥ x) (x - T *ᵥ x) := by
  have hc := pairing_comm hM x (T *ᵥ x)
  simp only [pairing] at hc
  simp only [endpointForm, pairing, sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, pull_pairing, mulVec_sub]
  linarith

omit [DecidableEq n] in
/-- Positive semidefiniteness tests exactly the signed work of the net increment
at every endpoint. -/
theorem endpointForm_posSemidef_iff {M : Matrix n n ℝ} (hM : M.IsHermitian)
    (T : Matrix n n ℝ) :
    (endpointForm M T).PosSemidef ↔ ∀ x, 0 ≤ pairing M (T *ᵥ x) (x - T *ᵥ x) := by
  have hs : Mᵀ = M := by simpa only [conjTranspose_eq_transpose_of_trivial] using hM.eq
  have herm : (endpointForm M T).IsHermitian := by
    simp only [IsHermitian, endpointForm, conjTranspose_eq_transpose_of_trivial, transpose_sub,
      transpose_add, transpose_mul, transpose_smul, transpose_transpose, hs, Matrix.mul_assoc]
    rw [add_comm (M * T)]
  rw [posSemidef_iff_dotProduct_mulVec]
  simp only [herm, true_and, star_trivial, endpoint_work hM]
  exact forall_congr' fun _ ↦ by constructor <;> intro h <;> linarith

theorem generator_isBEMap {h : ℝ} (hh : 0 < h) {T : Matrix n n ℝ} (hT : IsUnit T) :
    IsBEMap h (generator h T) T := by
  simp only [IsBEMap, generator, smul_smul, mul_inv_cancel₀ hh.ne', one_smul, add_sub_cancel,
    nonsing_inv_mul _ (T.isUnit_iff_isUnit_det.mp hT)]

/-- For any representation of an invertible map, endpoint work characterizes
passivity of its generator, including generators with a skew component. -/
theorem passive_iff_endpointForm {M K T : Matrix n n ℝ} (hM : M.PosDef) {h : ℝ} (hh : 0 < h)
    (hT : IsUnit T) (hmap : IsBEMap h K T) :
    Passive M K ↔ (endpointForm M T).PosSemidef := by
  rw [endpointForm_posSemidef_iff hM.isHermitian]
  simp only [step_increment hmap, pairing_smul]
  constructor
  · exact fun hp x ↦ mul_nonneg hh.le (hp (T *ᵥ x))
  · intro hw u
    obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.mpr hT u
    exact nonneg_of_mul_nonneg_right (hw x) hh

/-- An invertible endpoint map admits a passive backward-Euler representation
exactly when its endpoint form is positive semidefinite. The reverse implication
uses the explicit generator `h⁻¹ (T⁻¹ - I)`. -/
theorem exists_passive_generator_iff {M T : Matrix n n ℝ} (hM : M.PosDef)
    {h : ℝ} (hh : 0 < h) (hT : IsUnit T) :
    (∃ K, Passive M K ∧ IsBEMap h K T) ↔ (endpointForm M T).PosSemidef := by
  constructor
  · rintro ⟨K, hp, hm⟩
    exact (passive_iff_endpointForm hM hh hT hm).mp hp
  · intro hf
    have hm := generator_isBEMap hh hT
    exact ⟨generator h T, (passive_iff_endpointForm hM hh hT hm).mpr hf, hm⟩

section Trajectory

omit [DecidableEq n]

private theorem normSq_sub {M : Matrix n n ℝ} (hM : M.IsHermitian) (x y : n → ℝ) :
    normSq M (x - y) = normSq M x - 2 * pairing M x y + normSq M y := by
  have hc := pairing_comm hM x y
  simp only [normSq, pairing, mulVec_sub, sub_dotProduct, dotProduct_sub] at hc ⊢
  linarith

private theorem stage_loss {M : Matrix n n ℝ} (hM : M.IsHermitian) {x y : n → ℝ}
    (hw : 0 ≤ pairing M y (x - y)) : normSq M (x - y) ≤ normSq M x - normSq M y := by
  rw [normSq_sub hM, pairing_comm hM x y]
  simp only [normSq, pairing, mulVec_sub, dotProduct_sub] at hw ⊢
  linarith

private theorem differences_sum {V : Type*} [AddCommGroup V] (v : ℕ → V) (k : ℕ) :
    ∑ i ∈ Finset.range k, (v i - v (i + 1)) = v 0 - v k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; abel

/-- Nonnegativity of the sum of squared deviations from the average increment. -/
private theorem mean_increment_le {M : Matrix n n ℝ} (hM : M.PosSemidef) (v : ℕ → n → ℝ)
    {k : ℕ} (hk : 0 < k) :
    normSq M (∑ i ∈ Finset.range k, v i) / k ≤ ∑ i ∈ Finset.range k, normSq M (v i) := by
  let s := ∑ i ∈ Finset.range k, v i
  let a := (k : ℝ)⁻¹ • s
  have nn : 0 ≤ ∑ i ∈ Finset.range k, normSq M (v i - a) := by
    exact Finset.sum_nonneg fun i _ ↦ by
      simpa only [normSq, pairing, star_trivial] using hM.dotProduct_mulVec_nonneg (v i - a)
  have hsum : ∑ i ∈ Finset.range k, pairing M (v i) s = normSq M s := by
    exact (sum_dotProduct _ _ _).symm
  have ha : normSq M a = (k : ℝ)⁻¹ * ((k : ℝ)⁻¹ * normSq M s) := by
    simp only [normSq, a, pairing, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have variance : ∑ i ∈ Finset.range k, normSq M (v i - a) =
      (∑ i ∈ Finset.range k, normSq M (v i)) - normSq M s / k := by
    simp_rw [normSq_sub hM.isHermitian, ha, a, pairing_smul, ← mul_assoc]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    field_simp
    ring
  exact sub_nonneg.mp (variance ▸ nn)

/-- Along an unforced path of `k > 0` passive backward-Euler stages with a common
mass, the loss controls the squared net velocity increment with coefficient
`1/k`. The timesteps and generators may vary from stage to stage. -/
theorem stages_energy_bound {M : Matrix n n ℝ} (hM : M.PosDef) (u : ℕ → n → ℝ)
    {k : ℕ} (hk : 0 < k)
    (stage : ∀ i < k, ∃ (h : ℝ) (K : Matrix n n ℝ), 0 < h ∧ Passive M K ∧
      u i - u (i + 1) = h • (K *ᵥ u (i + 1))) :
    normSq M (u k) + normSq M (u 0 - u k) / k ≤ normSq M (u 0) := by
  have hw (i : ℕ) (hi : i ∈ Finset.range k) :
      normSq M (u i - u (i + 1)) ≤ normSq M (u i) - normSq M (u (i + 1)) := by
    obtain ⟨h, K, hh, hp, he⟩ := stage i (Finset.mem_range.mp hi)
    apply stage_loss hM.isHermitian
    rw [he, pairing_smul]
    exact mul_nonneg hh.le (hp _)
  have hsum := (mean_increment_le hM.posSemidef (fun i ↦ u i - u (i + 1)) hk).trans
    (Finset.sum_le_sum hw)
  rw [differences_sum u, differences_sum (fun i ↦ normSq M (u i))] at hsum
  linarith

end Trajectory

section Sharpness

abbrev Vec₂ := Fin 2 → ℝ
abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℝ

/-- A positive endpoint-work pairing can be realized by a strictly positive
symmetric generator in two dimensions. Its first row factor measures the
increment and its second measures the direction perpendicular to the endpoint. -/
private theorem exists_posDef_action (u d : Vec₂) (h : 0 < u ⬝ᵥ d) :
    ∃ K : Mat₂, K.PosDef ∧ K *ᵥ u = d := by
  let F : Mat₂ := !![d 0, d 1; -u 1, u 0]
  let D : Mat₂ := diagonal ![(u ⬝ᵥ d)⁻¹, 1]
  have hdet : F.det = u ⬝ᵥ d := by
    simp [F, det_fin_two, dotProduct, Fin.sum_univ_two]
    ring
  have hF : IsUnit F := F.isUnit_iff_isUnit_det.mpr (hdet ▸ isUnit_iff_ne_zero.mpr h.ne')
  have hcoord : 0 < u 0 * d 0 + u 1 * d 1 := by
    simpa only [dotProduct, Fin.sum_univ_two] using h
  have hD : D.PosDef := by
    apply posDef_diagonal_iff.mpr
    intro i
    fin_cases i <;> simp [hcoord]
  have hFu : F *ᵥ u = ![u ⬝ᵥ d, 0] := by
    ext i
    fin_cases i <;> simp [F, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hDfu : D *ᵥ ![u ⬝ᵥ d, 0] = ![1, 0] := by
    ext i
    fin_cases i <;> simp [D, mulVec_diagonal, hcoord.ne']
  refine ⟨Fᵀ * D * F, ?_, ?_⟩
  · simpa only [conjTranspose_eq_transpose_of_trivial] using
      hD.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hF)
  · rw [← mulVec_mulVec, ← mulVec_mulVec, hFu, hDfu]
    ext i
    fin_cases i <;> simp [F, mulVec, dotProduct, Fin.sum_univ_two]

private theorem posDef_resolvent {K : Mat₂} (hK : K.PosDef) {u d : Vec₂} (hact : K *ᵥ u = d) :
    let T := (1 + K)⁻¹
    T.PosDef ∧ IsBEMap 1 K T ∧ T *ᵥ (u + d) = u := by
  have h := (PosDef.one : (1 : Mat₂).PosDef).add hK
  have hdet := (1 + K).isUnit_iff_isUnit_det.mp h.isUnit
  have he : (1 + K) *ᵥ u = u + d := by rw [add_mulVec, one_mulVec, hact]
  refine ⟨h.inv, by simpa only [IsBEMap, one_smul] using mul_nonsing_inv _ hdet, ?_⟩
  rw [← he, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]

/-- Every coefficient greater than `1/2` fails for some two unit-duration
stages in the Euclidean plane. Both generators and both resolvents are
strictly positive definite. -/
theorem two_stage_sharp (c : ℝ) (hc : 1 / 2 < c) :
    ∃ (K₁ K₂ T₁ T₂ : Mat₂) (x : Vec₂),
      K₁.PosDef ∧ K₂.PosDef ∧ T₁.PosDef ∧ T₂.PosDef ∧ IsBEMap 1 K₁ T₁ ∧ IsBEMap 1 K₂ T₂ ∧
      let y := T₂ *ᵥ (T₁ *ᵥ x)
      normSq 1 x < normSq 1 y + c * normSq 1 (x - y) := by
  let t := Real.sqrt ((4 * c - 2) / 10)
  have hr : 0 < (4 * c - 2) / 10 := by linarith
  have ht : 0 < t := Real.sqrt_pos.mpr hr
  have ht2 : t ^ 2 = (4 * c - 2) / 10 := Real.sq_sqrt hr.le
  let y : Vec₂ := ![t ^ 3 - t, 1]
  let z : Vec₂ := ![t ^ 3, 1 + t ^ 2]
  let x : Vec₂ := ![t ^ 3 + t, 1 + t ^ 2]
  have hw₁ : 0 < z ⬝ᵥ (x - z) := by
    convert! pow_pos ht 4 using 1
    simp [x, z, dotProduct, Fin.sum_univ_two]
    ring
  have hw₂ : 0 < y ⬝ᵥ (z - y) := by
    convert! pow_pos ht 4 using 1
    simp [z, y, dotProduct, Fin.sum_univ_two]
    ring
  obtain ⟨K₁, hK₁, hd₁⟩ := exists_posDef_action z (x - z) hw₁
  obtain ⟨K₂, hK₂, hd₂⟩ := exists_posDef_action y (z - y) hw₂
  obtain ⟨ht₁, hm₁, hz⟩ := posDef_resolvent hK₁ hd₁
  obtain ⟨ht₂, hm₂, hy⟩ := posDef_resolvent hK₂ hd₂
  simp only [add_sub_cancel] at hz hy
  refine ⟨K₁, K₂, _, _, x, hK₁, hK₂, ht₁, ht₂, hm₁, hm₂, ?_⟩
  dsimp only
  rw [hz, hy]
  have loss : normSq 1 x - normSq 1 y = 2 * t ^ 2 + 5 * t ^ 4 := by
    simp [normSq, pairing, x, y, dotProduct, Fin.sum_univ_two]
    ring
  have move : normSq 1 (x - y) = 4 * t ^ 2 + t ^ 4 := by
    simp [normSq, pairing, x, y, dotProduct, Fin.sum_univ_two]
    ring
  have hgap : 0 < (4 * c - 2 - 5 * t ^ 2) * t ^ 2 :=
    mul_pos (by linarith) (sq_pos_of_pos ht)
  rw [move]
  nlinarith [mul_nonneg (show 0 ≤ c by linarith) (sq_nonneg (t ^ 2))]

end Sharpness

namespace MagneticSwitch

/-- The xy restriction of `‖B‖² I - B Bᵀ` for a uniform field `B = (b₁,b₂,0)`.
The periodic harmonic currents are retained and the magnetic prefactor is one. -/
def drag (b : Vec₂) : Mat₂ := (b ⬝ᵥ b) • 1 - vecMulVec b b

theorem drag_posSemidef (b : Vec₂) : (drag b).PosSemidef := by
  let v : Vec₂ := ![-b 1, b 0]
  have he : drag b = vecMulVec v v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [drag, v, vecMulVec, dotProduct, Fin.sum_univ_two] <;> ring
  rw [he]
  simpa only [star_trivial] using posSemidef_vecMulVec_self_star v

def field₁ : Vec₂ := ![3, 0]
def field₂ : Vec₂ := ![9 / 5, 12 / 5]

def first : Mat₂ := !![1, 0; 0, 1 / 10]
def second : Mat₂ := !![53 / 125, 54 / 125; 54 / 125, 169 / 250]
def source : Vec₂ := ![1, -3]
def endpoint : Vec₂ := ![184 / 625, 573 / 2500]

/-- Each field defines a separate, unforced unit step at the same unit mass.
Both field magnitudes are three. -/
theorem stage_maps :
    field₁ ⬝ᵥ field₁ = 9 ∧ field₂ ⬝ᵥ field₂ = 9 ∧
    (drag field₁).PosSemidef ∧ (drag field₂).PosSemidef ∧
    Passive 1 (drag field₁) ∧ Passive 1 (drag field₂) ∧
    IsBEMap 1 (drag field₁) first ∧ IsBEMap 1 (drag field₂) second := by
  refine ⟨by norm_num [field₁, dotProduct, Fin.sum_univ_two],
    by norm_num [field₂, dotProduct, Fin.sum_univ_two], drag_posSemidef _, drag_posSemidef _,
    passive_unit_mass (drag_posSemidef _), passive_unit_mass (drag_posSemidef _), ?_, ?_⟩
  all_goals
    unfold IsBEMap
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [field₁, field₂, first, second, drag, vecMulVec, dotProduct, Fin.sum_univ_two,
        Matrix.mul_apply, Matrix.one_apply]

/-- Exact endpoint and both source/endpoint and increment/endpoint pairings
for this composed map. The fields are frozen separately on the two stages. -/
theorem endpoint_pairings :
    (second * first) *ᵥ source = endpoint ∧ source ⬝ᵥ endpoint = -(983 / 2500) ∧
    pairing 1 endpoint (source - endpoint) = -(133101 / 250000) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← mulVec_mulVec]
    ext i
    fin_cases i <;> norm_num [source, endpoint, first, second, mulVec, dotProduct, Fin.sum_univ_two]
  · norm_num [source, endpoint, dotProduct, Fin.sum_univ_two]
  · norm_num [pairing, source, endpoint, dotProduct, Fin.sum_univ_two]

/-- These two passive stages have no single passive generator at any positive
duration in the original Euclidean mass, even allowing a skew component. -/
theorem no_passive_collapse :
    ¬ (endpointForm 1 (second * first)).PosSemidef ∧
      ∀ h : ℝ, 0 < h → ¬ ∃ K : Mat₂, Passive 1 K ∧ IsBEMap h K (second * first) := by
  obtain ⟨_, _, _, _, _, _, hf, hs⟩ := stage_maps
  have hu : IsUnit (second * first) :=
    (IsUnit.of_mul_eq_one_right _ hs).mul (IsUnit.of_mul_eq_one_right _ hf)
  have bad : ¬ (endpointForm 1 (second * first)).PosSemidef := by
    intro he
    have hw := (endpointForm_posSemidef_iff isHermitian_one _).mp he source
    rw [endpoint_pairings.1, endpoint_pairings.2.2] at hw
    norm_num at hw
  exact ⟨bad, fun _ hh hK ↦ bad ((exists_passive_generator_iff PosDef.one hh hu).mp hK)⟩

end MagneticSwitch

end

/-- info: 'Mhd.PassiveStepComposition.isBEMap_iff_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isBEMap_iff_forall

/-- info: 'Mhd.PassiveStepComposition.generator_isBEMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generator_isBEMap

/-- info: 'Mhd.PassiveStepComposition.exists_passive_generator_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_passive_generator_iff

/-- info: 'Mhd.PassiveStepComposition.stages_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stages_energy_bound

/-- info: 'Mhd.PassiveStepComposition.two_stage_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_stage_sharp

/-- info: 'Mhd.PassiveStepComposition.MagneticSwitch.stage_maps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MagneticSwitch.stage_maps

/-- info: 'Mhd.PassiveStepComposition.MagneticSwitch.endpoint_pairings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MagneticSwitch.endpoint_pairings

/-- info: 'Mhd.PassiveStepComposition.MagneticSwitch.no_passive_collapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MagneticSwitch.no_passive_collapse

end Mhd.PassiveStepComposition
