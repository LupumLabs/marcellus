import Navier.UnitSignCapture.Capacity.Model.Unreachable
import Navier.UnitSignCapture.Capacity.Hypotheses

/-! Word-dependent corollaries, hypothesis P3, at the 35-limb word.
`scale_cofactor`: for primitive `p` the factor of an accepted `Positive` certificate is `q p`,
`q > 0`. `verify_scale_transfer` and `verify_scale_transfer_exists`: the certificate transfers to
scale 1 and root `[1]` with a factor slice of the same length carrying the coefficients of `p`,
same leaves; such a slice exists. `verify_contentTwo_scale_two` and
`verify_contentTwo_scale_one`: `contentTwo`, of content 2, is accepted with scale 2 and root
`[2]`, and with scale 1 and root `[1]`. The 128-bit word refused every certificate of scale 1
for it; the wide word does not. -/

namespace Navier.UnitSignCapture.Capacity

open Aeneas Aeneas.Std Result WP ControlFlow NavierUnitSignCapture Polynomial
  Navier.Semantics.UnitSign

set_option autoImplicit false

theorem wordRange_divClosed : DivClosed WordRange := by
  intro x q hq hx
  unfold WordRange at hx ⊢
  rw [abs_mul, abs_of_pos (by omega)] at hx
  exact lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg x) hq) hx

/-- For `p` with `∃ x, ∑ i ∈ Finset.range 33, x i * sliceCoef p i = 1` (primitive): if
`verify_unit_sign .Positive p cert` returns `Ok proof`, there is `q > 0` with
`sliceCoef cert.factor i = q * sliceCoef p i` for every `i`. -/
theorem scale_cofactor {p : Slice I128} {cert : kernel.UnitSignCertificate}
    {proof : kernel.UnitSignProof}
    (primitive : ∃ x : ℕ → ℤ, ∑ i ∈ Finset.range 33, x i * sliceCoef p i = 1)
    (call : kernel.verify_unit_sign .Positive p cert = ok (.Ok proof)) :
    ∃ q : ℤ, 0 < q ∧ ∀ i, sliceCoef cert.factor i = q * sliceCoef p i := by
  obtain ⟨⟨left0, right0, c, rootIs, c0⟩, scalePos, fitsP, -, fitsF, identity, -, -, -⟩ :=
    verify_accepted call
  rw [left0, right0] at identity
  set k : ℤ := (cert.scale.val : ℤ) with hk
  obtain ⟨x, bezout⟩ := primitive
  have coeffs (i : ℕ) (hi : i < 33) : k * sliceCoef p i = c.val ^ 2 * sliceCoef cert.factor i :=
    identity_coeff rootIs identity hi
  set q : ℤ := ∑ i ∈ Finset.range 33, x i * sliceCoef cert.factor i with hq
  have kq : k = c.val ^ 2 * q := by
    have e1 : c.val ^ 2 * q =
        ∑ i ∈ Finset.range 33, x i * (c.val ^ 2 * sliceCoef cert.factor i) := by
      rw [hq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have e2 : ∑ i ∈ Finset.range 33, x i * (c.val ^ 2 * sliceCoef cert.factor i) =
        k * ∑ i ∈ Finset.range 33, x i * sliceCoef p i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← coeffs i (Finset.mem_range.mp hi)]
      ring
    rw [e1, e2, bezout, mul_one]
  have c2 : 0 < c.val ^ 2 := by positivity
  have qpos : 0 < q := by
    have : (0 : ℤ) < k := by rw [hk]; exact_mod_cast scalePos
    rw [kq] at this
    exact pos_of_mul_pos_right this c2.le
  refine ⟨q, qpos, fun i => ?_⟩
  by_cases inside : i < 33
  · have e := coeffs i inside
    rw [kq] at e
    have : c.val ^ 2 * (sliceCoef cert.factor i - q * sliceCoef p i) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left c2.ne'
    linarith
  · rw [sliceCoef_ge _ (by omega), sliceCoef_ge _ (by omega), mul_zero]

/-- For `p` with `∃ x, ∑ i ∈ Finset.range 33, x i * sliceCoef p i = 1` (primitive): if
`verify_unit_sign .Positive p cert` returns `Ok proof`, then for every slice `g` with
`g.length = cert.factor.length` and `∀ k, sliceCoef g k = sliceCoef p k`,
`verify_unit_sign .Positive p (unitCert g cert.leaves)` returns `Ok ⟨.Positive, p⟩`. -/
theorem verify_scale_transfer {p : Slice I128} {cert : kernel.UnitSignCertificate}
    {proof : kernel.UnitSignProof}
    (primitive : ∃ x : ℕ → ℤ, ∑ i ∈ Finset.range 33, x i * sliceCoef p i = 1)
    (call : kernel.verify_unit_sign .Positive p cert = ok (.Ok proof)) (g : Slice I128)
    (length : g.length = cert.factor.length) (same : ∀ k, sliceCoef g k = sliceCoef p k) :
    kernel.verify_unit_sign .Positive p (unitCert g cert.leaves) = ok (.Ok ⟨.Positive, p⟩) := by
  obtain ⟨-, -, fitsP, -, fitsF, -, factorw, sameF, -, cover⟩ := verify_accepted call
  obtain ⟨q, qpos, relation⟩ := scale_cofactor primitive call
  have factorIs : ∀ i, coef factorw i = q * sliceCoef p i := fun i => (sameF i).trans (relation i)
  obtain ⟨gw, deg, sameG, canonG, degVal, eq⟩ :=
    verify_unit .Positive (by simp) p g cert.leaves fitsP (by omega) same
  have cover' : CoverAccepts gw deg.val cert.leaves := by
    rw [degVal, length]
    obtain ⟨count0, count1, tiles, accepts⟩ := cover
    refine ⟨count0, count1, tiles, fun l hl => ?_⟩
    obtain ⟨depth, fits, pass⟩ := accepts l hl
    have gwIs : coef gw = sliceCoef p := funext fun i => (sameG i).trans (same i)
    have fwIs : coef factorw = fun i => q * sliceCoef p i := funext factorIs
    rw [fwIs] at fits pass
    refine ⟨depth, ?_, ?_⟩
    · rw [gwIs]
      exact leafFits_of_smul wordRange_divClosed (by omega) fits
    · rw [gwIs]
      exact (controlsPass_smul _ qpos _ _ _).1 pass
  obtain ⟨r, leavesCall, post⟩ := spec_imp_exists
    (check_leaves_result gw deg cert.leaves (by omega) canonG)
  rw [eq, leavesCall, post.1.2 cover']
  rfl

/-- For `p` with `∃ x, ∑ i ∈ Finset.range 33, x i * sliceCoef p i = 1` (primitive): if
`verify_unit_sign .Positive p cert` returns `Ok proof`, some slice `g` with
`g.length = cert.factor.length` and `∀ k, sliceCoef g k = sliceCoef p k` has
`verify_unit_sign .Positive p (unitCert g cert.leaves) = ok (.Ok ⟨.Positive, p⟩)`. -/
theorem verify_scale_transfer_exists {p : Slice I128} {cert : kernel.UnitSignCertificate}
    {proof : kernel.UnitSignProof}
    (primitive : ∃ x : ℕ → ℤ, ∑ i ∈ Finset.range 33, x i * sliceCoef p i = 1)
    (call : kernel.verify_unit_sign .Positive p cert = ok (.Ok proof)) :
    ∃ g : Slice I128, g.length = cert.factor.length ∧ (∀ k, sliceCoef g k = sliceCoef p k) ∧
      kernel.verify_unit_sign .Positive p (unitCert g cert.leaves) =
        ok (.Ok ⟨.Positive, p⟩) := by
  obtain ⟨-, -, -, -, fitsF, -, -, -, -, -⟩ := verify_accepted call
  obtain ⟨q, qpos, relation⟩ := scale_cofactor primitive call
  set L := cert.factor.length with hL
  let g : Slice I128 := ⟨List.ofFn fun i : Fin L => (p.val[i.val]?).getD 0#i128, by
    simp only [List.length_ofFn]
    scalar_tac⟩
  have glen : g.length = L := by simp [g, Slice.length]
  have same : ∀ k, sliceCoef g k = sliceCoef p k := by
    intro k
    by_cases inside : k < L
    · simp [sliceCoef, g, inside]
    · have zero : sliceCoef cert.factor k = 0 := sliceCoef_ge _ (by omega)
      rw [relation k] at zero
      have pz := (mul_eq_zero.mp zero).resolve_left qpos.ne'
      rw [pz, sliceCoef_ge _ (by rw [glen]; omega)]
  exact ⟨g, glen, same, verify_scale_transfer primitive call g glen same⟩

/-! Without primitivity. -/

/-- `(H, H, H + 2)` with `H = 3 · 2^124`, of content 2. -/
def contentTwo : Slice I128 :=
  ⟨[63802943797675961899382738893456539648#i128, 63802943797675961899382738893456539648#i128,
    63802943797675961899382738893456539650#i128], by scalar_tac⟩

/-- `(A, A, A + 1)` with `A = 3 · 2^123`, half of `contentTwo`. -/
def contentTwoHalf : Slice I128 :=
  ⟨[31901471898837980949691369446728269824#i128, 31901471898837980949691369446728269824#i128,
    31901471898837980949691369446728269825#i128], by scalar_tac⟩

/-- The single leaf `[0, 1]`. -/
def rootLeafSlice : Slice kernel.DyadicLeaf := ⟨[⟨0#u32, 0#u64⟩], by scalar_tac⟩

theorem sliceCoef_contentTwo (i : ℕ) : sliceCoef contentTwo i =
    if i = 0 ∨ i = 1 then 63802943797675961899382738893456539648
    else if i = 2 then 63802943797675961899382738893456539650 else 0 := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | rfl | big
  · rfl
  · rfl
  · rfl
  · rw [sliceCoef_ge _ (by simpa [contentTwo] using big), if_neg (by omega), if_neg (by omega)]

theorem sliceCoef_contentTwoHalf (i : ℕ) : sliceCoef contentTwoHalf i =
    if i = 0 ∨ i = 1 then 31901471898837980949691369446728269824
    else if i = 2 then 31901471898837980949691369446728269825 else 0 := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | rfl | big
  · rfl
  · rfl
  · rfl
  · rw [sliceCoef_ge _ (by simpa [contentTwoHalf] using big), if_neg (by omega), if_neg (by omega)]

/-- `verify_unit_sign .Positive contentTwo (constCert 2 2 contentTwoHalf rootLeafSlice)` returns
`Ok ⟨.Positive, contentTwo⟩`. -/
theorem verify_contentTwo_scale_two :
    kernel.verify_unit_sign .Positive contentTwo
      (constCert 2#u64 2#i128 contentTwoHalf rootLeafSlice) = ok (.Ok ⟨.Positive, contentTwo⟩) := by
  have kv : ((2#u64 : U64).val : ℤ) = 2 := by rfl
  have cv : (2#i128 : I128).val = 2 := by rfl
  obtain ⟨gw, deg, sameG, canonG, degVal, eq⟩ := verify_const contentTwo contentTwoHalf
    rootLeafSlice 2#u64 2#i128 (by simp [contentTwo]) (by simp [contentTwoHalf]) (by decide)
    (by rw [cv]; norm_num)
    (fun i => by
      rw [kv, cv, sliceCoef_contentTwo, sliceCoef_contentTwoHalf]
      split_ifs <;> norm_num)
  have deg2 : deg.val = 2 := by rw [degVal]; rfl
  have coefIs : coef gw = sliceCoef contentTwoHalf := funext sameG
  have cover : CoverAccepts gw deg.val rootLeafSlice := by
    rw [deg2]
    have dep : (⟨0#u32, 0#u64⟩ : kernel.DyadicLeaf).depth.val = 0 := rfl
    have ind : (⟨0#u32, 0#u64⟩ : kernel.DyadicLeaf).index.val = 0 := rfl
    refine ⟨by simp [rootLeafSlice], by simp [rootLeafSlice], ?_, ?_⟩
    · simp [rootLeafSlice, toLeaf, DyadicTiling, Contiguous, Leaf.low, Leaf.high, Leaf.width,
        dep, ind]
    · intro l hl
      simp only [rootLeafSlice, List.mem_singleton] at hl
      subst hl
      unfold LeafAccepts
      rw [dep, ind, coefIs]
      refine ⟨by norm_num, ?_, ?_⟩
      · exact leaf_caps (wordRange_of_le (by norm_num)) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (fun j _ => abs_sliceCoef contentTwoHalf j)
      · have c0 : accCoef (sliceCoef contentTwoHalf) 2 0 1 2 0 =
            31901471898837980949691369446728269824 := by
          simp [accCoef, stepCoef, prev, powerCoef, sliceCoef_contentTwoHalf]
        have c1 : accCoef (sliceCoef contentTwoHalf) 2 0 1 2 1 =
            95704415696513942849074108340184809472 := by
          simp [accCoef, stepCoef, prev, powerCoef, sliceCoef_contentTwoHalf]
        have c2 : accCoef (sliceCoef contentTwoHalf) 2 0 1 2 2 =
            95704415696513942849074108340184809473 := by
          simp [accCoef, stepCoef, prev, powerCoef, sliceCoef_contentTwoHalf]
        simp only [Nat.cast_zero, pow_zero]
        refine ⟨by rw [c0]; norm_num, by rw [c2]; norm_num, fun k _ => ?_⟩
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 2 < k by omega) with rfl | rfl | rfl | big
        · rw [c0]; norm_num
        · rw [c1]; norm_num
        · rw [c2]; norm_num
        · rw [accCoef_high _ _ _ _ big]
  obtain ⟨r, call, post⟩ := spec_imp_exists
    (check_leaves_result gw deg rootLeafSlice (by omega) canonG)
  rw [eq, call, post.1.2 cover]
  rfl

/-- `verify_unit_sign .Positive contentTwo (unitCert contentTwo rootLeafSlice)` returns
`Ok ⟨.Positive, contentTwo⟩`: scale 1 and root `[1]`, refused at 128 bits, are accepted. -/
theorem verify_contentTwo_scale_one :
    kernel.verify_unit_sign .Positive contentTwo (unitCert contentTwo rootLeafSlice) =
      ok (.Ok ⟨.Positive, contentTwo⟩) := by
  obtain ⟨gw, deg, sameG, canonG, degVal, eq⟩ := verify_unit .Positive (by simp) contentTwo
    contentTwo rootLeafSlice (by simp [contentTwo]) (by simp [contentTwo]) (fun _ => rfl)
  have deg2 : deg.val = 2 := by rw [degVal]; rfl
  have coefIs : coef gw = sliceCoef contentTwo := funext sameG
  have cover : CoverAccepts gw deg.val rootLeafSlice := by
    rw [deg2]
    have dep : (⟨0#u32, 0#u64⟩ : kernel.DyadicLeaf).depth.val = 0 := rfl
    have ind : (⟨0#u32, 0#u64⟩ : kernel.DyadicLeaf).index.val = 0 := rfl
    refine ⟨by simp [rootLeafSlice], by simp [rootLeafSlice], ?_, ?_⟩
    · simp [rootLeafSlice, toLeaf, DyadicTiling, Contiguous, Leaf.low, Leaf.high, Leaf.width,
        dep, ind]
    · intro l hl
      simp only [rootLeafSlice, List.mem_singleton] at hl
      subst hl
      unfold LeafAccepts
      rw [dep, ind, coefIs]
      refine ⟨by norm_num, ?_, ?_⟩
      · exact leaf_caps (wordRange_of_le (by norm_num)) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (fun j _ => abs_sliceCoef contentTwo j)
      · have c0 : accCoef (sliceCoef contentTwo) 2 0 1 2 0 =
            63802943797675961899382738893456539648 := by
          simp [accCoef, stepCoef, prev, powerCoef, sliceCoef_contentTwo]
        have c1 : accCoef (sliceCoef contentTwo) 2 0 1 2 1 =
            191408831393027885698148216680369618944 := by
          simp [accCoef, stepCoef, prev, powerCoef, sliceCoef_contentTwo]
        have c2 : accCoef (sliceCoef contentTwo) 2 0 1 2 2 =
            191408831393027885698148216680369618946 := by
          simp [accCoef, stepCoef, prev, powerCoef, sliceCoef_contentTwo]
        simp only [Nat.cast_zero, pow_zero]
        refine ⟨by rw [c0]; norm_num, by rw [c2]; norm_num, fun k _ => ?_⟩
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 2 < k by omega) with rfl | rfl | rfl | big
        · rw [c0]; norm_num
        · rw [c1]; norm_num
        · rw [c2]; norm_num
        · rw [accCoef_high _ _ _ _ big]
  obtain ⟨r, call, post⟩ := spec_imp_exists
    (check_leaves_result gw deg rootLeafSlice (by omega) canonG)
  rw [eq, call, post.1.2 cover]
  rfl

end Navier.UnitSignCapture.Capacity
