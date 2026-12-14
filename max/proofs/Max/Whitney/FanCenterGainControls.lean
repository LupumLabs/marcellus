import Max.Whitney.FanCenterGain

/-! # Controls for the centre instance

The notation is that of `Max.FanCenterGain`: the fields `b` and the read `g` realize the middle
tables, `V` is the span of the fields of center `0`, `ĝ` the projection of `g` onto `V`, and
`centerY b`, `centerY' b` the projections onto the two planes.

`start_storage_le_Y`: if a constant storage `s * l ^ 2` after the first letter `centerY b`
satisfies the step inequality from the start storage `191 / 4180 * l ^ 2` at every input in `V`,
then `s ≤ 3 / 440`. `start_storage_le_Y'` gives `s ≤ 49 / 1320` for the first letter `centerY' b`.
These are the constants that `centerCertificate` uses.

`memory_two_impossible`: there are no reals `A11 A12 A22 B11 B12 B22 sY sZ` with `sY ≤ 3 / 440`
and `sZ ≤ 49 / 1320` such that the forms `quad A11 A12 A22 z l`, the storage at `z • aV b`, and
`quad B11 B12 B22 z l`, the storage at `z • bV b`, are nonnegative, satisfy the steps of a
two-node cycle between the two lines, and satisfy the entry steps into the line of `bV b` from a
node after `centerY b` with storage `sY * l ^ 2` and into the line of `aV b` from a node after
`centerY' b` with storage `sZ * l ^ 2`, at the states `z • aV b` and `z • bV b`. The right-hand
sides are the supplies of `supply_line_a` and `supply_line_b`. The proof shows that the cycle
forces equal coefficients of `l ^ 2`, that the first entry forces `13 / 2310` and the second
`1 / 990`. These conditions are what a certificate with quadratic storages on the lines imposes
when both branches enter the cycle right after two letters; Lean does not derive them from a
`StorageCertificate`. `centerCertificate` avoids the obstruction with two more nodes on the branch
of `centerY' b`.

`jump_two_letter`: let `centerYpp b` be the projection onto the span of `comb b 0 eC` and
`a2V b`, where `eC = aC + (middleProjection + aC / 132) / 100`; by `centerY_read`, `ĝ + aV b / 132`
is `ĝ - centerY b ĝ`. For the word `[centerY b, centerYpp b]` and the input `comb b 0 jumpC`, the
squared read is `27389451817 / 13757233017` times `‖ĝ‖ ^ 2 * (2 * loss w x)`, with positive loss,
and by `jump_exceeds` that factor exceeds `199 / 100`. By `jump_near`, the squared cosine between
`aV b` and `comb b 0 eC` is `73568000 / 73568091`. So adding this one nearby plane as a letter
gives a two-letter word whose coefficient is far above the bound `12033 / 10285` that
`center_read_sq_le` proves for every word over the three letters of the instance. This is one
fixture, not a family in the distance of the plane. `model_jump_exceeds` states `jump_exceeds` for
the fields and read of `Max.FanConstantOneModel`.
-/

namespace Max.FanCenterGainControls

open Matrix RemeshingProjectionCycle RemeshingProjectionNested FanConstantOneData FanConstantOne
open FanCenterGain
open scoped InnerProductSpace

set_option autoImplicit false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {b : Fin 4 → Fin 5 → H} {g : H}

section Start

private theorem load_p : middleLoad ⬝ᵥ middleProjection = 187 / 4788 := by decide +kernel

/-- The largest constant storage after the first letter `centerY b`. -/
theorem start_storage_le_Y (tables : Tables middleGram middleLoad b g) (s : ℝ)
    (h : ∀ x ∈ Submodule.span ℝ (Set.range (b 0)), ∀ l : ℝ,
      s * l ^ 2 - 191 / 4180 * l ^ 2 ≤ ‖x - centerY b x‖ ^ 2 - 2 * l * ⟪g, x - centerY b x⟫_ℝ) :
    s ≤ 3 / 440 := by
  have F := facts tables
  have h1 := h (comb b 0 middleProjection) (comb_mem b _) 1
  have n1 : ‖comb b 0 middleProjection - (-1 / 132 : ℝ) • aV b‖ ^ 2 = 65 / 1672 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, F.pp,
      F.pa, F.ap, F.aa]
    norm_num
  rw [centerY_read F, n1, inner_sub_right, real_inner_smul_right, read_comb tables, load_p,
    F.ga] at h1
  norm_num at h1
  linarith

/-- The largest constant storage after the first letter `centerY' b`. -/
theorem start_storage_le_Y' (tables : Tables middleGram middleLoad b g) (s : ℝ)
    (h : ∀ x ∈ Submodule.span ℝ (Set.range (b 0)), ∀ l : ℝ,
      s * l ^ 2 - 191 / 4180 * l ^ 2 ≤
        ‖x - centerY' b x‖ ^ 2 - 2 * l * ⟪g, x - centerY' b x⟫_ℝ) :
    s ≤ 49 / 1320 := by
  have F := facts tables
  have h1 := h (comb b 0 middleProjection) (comb_mem b _) 1
  have n1 : ‖comb b 0 middleProjection - (13 / 132 : ℝ) • bV b‖ ^ 2 = 43 / 5016 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, F.pp,
      F.pb, F.bp, F.bb]
    norm_num
  rw [centerY'_read F, n1, inner_sub_right, real_inner_smul_right, read_comb tables, load_p,
    F.gb] at h1
  norm_num at h1
  linarith

end Start

section Memory

private theorem cross_zero {a m : ℝ} (h : ∀ z l : ℝ, a * z ^ 2 + 2 * m * z * l ≤ 0) : m = 0 := by
  by_contra hm
  have h1 := h 1 ((1 - a) / (2 * m))
  have e : a * 1 ^ 2 + 2 * m * 1 * ((1 - a) / (2 * m)) = 1 := by
    field_simp
    ring
  linarith

private theorem linear_zero {m s : ℝ} (h : ∀ t : ℝ, 0 ≤ 2 * t * m + t ^ 2 * s) : m = 0 := by
  by_contra hm
  set k := |s| + 1 with hk
  have kpos : 0 < k := by positivity
  have h1 := h (-m / k)
  have e : 2 * (-m / k) * m + (-m / k) ^ 2 * s = m ^ 2 * (s - 2 * k) / k ^ 2 := by
    field_simp
    ring
  rw [e, le_div_iff₀ (by positivity), zero_mul] at h1
  have hs : s - 2 * k < 0 := by
    have := le_abs_self s
    rw [hk]
    linarith [abs_nonneg s]
  have hm2 : 0 < m ^ 2 := by positivity
  have := mul_neg_of_pos_of_neg hm2 hs
  linarith

/-- No quadratic storages on the two lines satisfy acceptance, both cycle steps, and both entries
right after two letters. -/
theorem memory_two_impossible (A11 A12 A22 B11 B12 B22 sY sZ : ℝ) (hY : sY ≤ 3 / 440)
    (hZ : sZ ≤ 49 / 1320) (acceptA : ∀ z l, 0 ≤ quad A11 A12 A22 z l)
    (acceptB : ∀ z l, 0 ≤ quad B11 B12 B22 z l)
    (entryB : ∀ z l, quad B11 B12 B22 (4 / 11 * z) l - sY * l ^ 2 ≤
      30 / 11 * z ^ 2 + 2 * (3 / 22) * z * l)
    (entryA : ∀ z l, quad A11 A12 A22 (4 / 11 * z) l - sZ * l ^ 2 ≤
      30 / 11 * z ^ 2 - 2 * (7 / 22) * z * l)
    (stepAB : ∀ z l, quad B11 B12 B22 (4 / 11 * z) l - quad A11 A12 A22 z l ≤
      30 / 11 * z ^ 2 + 2 * (3 / 22) * z * l)
    (stepBA : ∀ z l, quad A11 A12 A22 (4 / 11 * z) l - quad B11 B12 B22 z l ≤
      30 / 11 * z ^ 2 - 2 * (7 / 22) * z * l) : False := by
  have e22 : A22 = B22 := by
    have h1 := stepAB 0 1
    have h2 := stepBA 0 1
    simp only [quad] at h1 h2
    norm_num at h1 h2
    linarith
  subst e22
  have c1 : 4 / 11 * B12 - A12 - 3 / 22 = 0 :=
    cross_zero (a := 16 / 121 * B11 - A11 - 30 / 11) fun z l => by
      have h := stepAB z l
      have e : quad B11 B12 A22 (4 / 11 * z) l - quad A11 A12 A22 z l -
          (30 / 11 * z ^ 2 + 2 * (3 / 22) * z * l) =
          (16 / 121 * B11 - A11 - 30 / 11) * z ^ 2 + 2 * (4 / 11 * B12 - A12 - 3 / 22) * z * l := by
        unfold quad
        ring
      linarith
  have c2 : 4 / 11 * A12 - B12 + 7 / 22 = 0 :=
    cross_zero (a := 16 / 121 * A11 - B11 - 30 / 11) fun z l => by
      have h := stepBA z l
      have e : quad A11 A12 A22 (4 / 11 * z) l - quad B11 B12 A22 z l -
          (30 / 11 * z ^ 2 - 2 * (7 / 22) * z * l) =
          (16 / 121 * A11 - B11 - 30 / 11) * z ^ 2 + 2 * (4 / 11 * A12 - B12 + 7 / 22) * z * l := by
        unfold quad
        ring
      linarith
  have hB12 : B12 = 13 / 42 := by linarith
  have hA12 : A12 = -1 / 42 := by linarith
  have nullB : quad B11 B12 A22 1 (-55) = 0 := by
    have h := entryB (11 / 4) (-55)
    have hl : sY * (-55) ^ 2 ≤ 3 / 440 * (-55) ^ 2 := by nlinarith
    have h0 := acceptB 1 (-55)
    have e : quad B11 B12 A22 (4 / 11 * (11 / 4)) (-55) = quad B11 B12 A22 1 (-55) := by
      norm_num
    rw [e] at h
    norm_num at h hl
    linarith
  have nullA : quad A11 A12 A22 7 165 = 0 := by
    have h := entryA (77 / 4) 165
    have hl : sZ * 165 ^ 2 ≤ 49 / 1320 * 165 ^ 2 := by nlinarith
    have h0 := acceptA 7 165
    have e : quad A11 A12 A22 (4 / 11 * (77 / 4)) 165 = quad A11 A12 A22 7 165 := by
      norm_num
    rw [e] at h
    norm_num at h hl
    linarith
  have vB : B12 - 55 * A22 = 0 := linear_zero (s := A22) fun t => by
    have h := acceptB 1 (-55 + t)
    have e : quad B11 B12 A22 1 (-55 + t) =
        quad B11 B12 A22 1 (-55) + (2 * t * (B12 - 55 * A22) + t ^ 2 * A22) := by
      unfold quad
      ring
    linarith
  have vA : 7 * A12 + 165 * A22 = 0 := linear_zero (s := A22) fun t => by
    have h := acceptA 7 (165 + t)
    have e : quad A11 A12 A22 7 (165 + t) =
        quad A11 A12 A22 7 165 + (2 * t * (7 * A12 + 165 * A22) + t ^ 2 * A22) := by
      unfold quad
      ring
    linarith
  rw [hB12] at vB
  rw [hA12] at vA
  linarith

end Memory

section Jump

/-- `aC + (middleProjection + aC / 132) / 100`. -/
def eC : Fin 5 → ℚ := fun k => aC k + 1 / 100 * (middleProjection k + aC k / 132)
/-- The input of the jump fixture. -/
def jumpC : Fin 5 → ℚ := ![-91128, 19, 45601, 19, 37]

private theorem e_a2 : eC ⬝ᵥ (block middleGram 0 0 *ᵥ a2C) = 0 := by decide +kernel
private theorem a2_e : a2C ⬝ᵥ (block middleGram 0 0 *ᵥ eC) = 0 := by decide +kernel
private theorem a_e : aC ⬝ᵥ (block middleGram 0 0 *ᵥ eC) = 22 / 7 := by decide +kernel
private theorem e_e : eC ⬝ᵥ (block middleGram 0 0 *ᵥ eC) = 73568091 / 23408000 := by
  decide +kernel
private theorem load_e : middleLoad ⬝ᵥ eC = -16447 / 702240 := by decide +kernel
private theorem j_a : jumpC ⬝ᵥ (block middleGram 0 0 *ᵥ aC) = 501638 / 7 := by decide +kernel
private theorem j_a2 : jumpC ⬝ᵥ (block middleGram 0 0 *ᵥ a2C) = -577144 / 33 := by
  decide +kernel
private theorem j_j : jumpC ⬝ᵥ (block middleGram 0 0 *ᵥ jumpC) = 156500317884 / 77 := by
  decide +kernel
private theorem load_j : middleLoad ⬝ᵥ jumpC = -11587 / 21 := by decide +kernel

/-- The projection onto the span of `comb b 0 eC` and `a2V b`. -/
noncomputable def centerYpp (b : Fin 4 → Fin 5 → H) : Projection H :=
  Projection.ofSubmodule (Submodule.span ℝ {comb b 0 eC, a2V b})

/-- For the word `[centerY b, centerYpp b]` and the input `comb b 0 jumpC`, the squared read is
`27389451817 / 13757233017 * ‖ĝ‖ ^ 2 * (2 * loss w x)`, and the loss is positive. -/
theorem jump_two_letter (tables : Tables middleGram middleLoad b g) :
    ⟪g, wordMap [centerY b, centerYpp b] (comb b 0 jumpC) - comb b 0 jumpC⟫_ℝ ^ 2 =
        27389451817 / 13757233017 *
          ‖(Submodule.span ℝ (Set.range (b 0))).starProjection g‖ ^ 2 *
          (2 * loss [centerY b, centerYpp b] (comb b 0 jumpC)) ∧
      0 < 2 * loss [centerY b, centerYpp b] (comb b 0 jumpC) := by
  have F := facts tables
  have i := inner_comb tables
  have ea2 : ⟪comb b 0 eC, a2V b⟫_ℝ = 0 := by rw [a2V, i, e_a2]; norm_num
  have a2e : ⟪a2V b, comb b 0 eC⟫_ℝ = 0 := by rw [a2V, i, a2_e]; norm_num
  have ae : ⟪aV b, comb b 0 eC⟫_ℝ = 22 / 7 := by rw [aV, i, a_e]; norm_num
  have ee : ⟪comb b 0 eC, comb b 0 eC⟫_ℝ = 73568091 / 23408000 := by rw [i, e_e]; norm_num
  have ge : ⟪g, comb b 0 eC⟫_ℝ = -16447 / 702240 := by rw [read_comb tables, load_e]; norm_num
  have ja : ⟪comb b 0 jumpC, aV b⟫_ℝ = 501638 / 7 := by rw [aV, i, j_a]; norm_num
  have ja2 : ⟪comb b 0 jumpC, a2V b⟫_ℝ = -577144 / 33 := by rw [a2V, i, j_a2]; norm_num
  have jj : ⟪comb b 0 jumpC, comb b 0 jumpC⟫_ℝ = 156500317884 / 77 := by rw [i, j_j]; norm_num
  have gj : ⟪g, comb b 0 jumpC⟫_ℝ = -11587 / 21 := by rw [read_comb tables, load_j]; norm_num
  have ypp : ∀ v, centerYpp b v = (⟪v, comb b 0 eC⟫_ℝ / (73568091 / 23408000)) • comb b 0 eC +
      (⟪v, a2V b⟫_ℝ / (76 / 99)) • a2V b := fun v => by
    rw [centerYpp, ofSubmodule_apply, pair_starProjection _ _ _ ea2 (by rw [ee]; norm_num)
      (by rw [F.a2a2]; norm_num), ee, F.a2a2]
  have hW : wordMap [centerY b, centerYpp b] (comb b 0 jumpC) =
      ((250819 / 11 * (22 / 7)) / (73568091 / 23408000) : ℝ) • comb b 0 eC +
        (-22782 : ℝ) • a2V b := by
    simp only [wordMap_cons, wordMap_nil]
    rw [centerY_apply F, ja, ja2, ypp]
    simp only [inner_add_left, real_inner_smul_left, ae, a2e, F.aa2, F.a2a2]
    congr 1
    · congr 1
      norm_num
    · congr 1
      norm_num
  have read : ⟪g, wordMap [centerY b, centerYpp b] (comb b 0 jumpC) - comb b 0 jumpC⟫_ℝ =
      (250819 / 11 * (22 / 7)) / (73568091 / 23408000) * (-16447 / 702240) - (-11587 / 21) := by
    rw [hW, inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, ge,
      F.ga2, gj]
    ring
  have lossv : 2 * loss [centerY b, centerYpp b] (comb b 0 jumpC) =
      156500317884 / 77 - (((250819 / 11 * (22 / 7)) / (73568091 / 23408000)) ^ 2 *
        (73568091 / 23408000) + (-22782) ^ 2 * (76 / 99)) := by
    rw [word_loss, hW, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, jj]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, ee,
      ea2, a2e, F.a2a2]
    ring
  rw [read, lossv, center_eta_sq tables]
  constructor <;> norm_num

/-- The factor of `jump_two_letter` exceeds `199 / 100`. -/
theorem jump_exceeds (tables : Tables middleGram middleLoad b g) :
    199 / 100 * ‖(Submodule.span ℝ (Set.range (b 0))).starProjection g‖ ^ 2 *
        (2 * loss [centerY b, centerYpp b] (comb b 0 jumpC)) <
      ⟪g, wordMap [centerY b, centerYpp b] (comb b 0 jumpC) - comb b 0 jumpC⟫_ℝ ^ 2 := by
  obtain ⟨h, pos⟩ := jump_two_letter tables
  rw [h, center_eta_sq tables]
  linarith

/-- The squared cosine between `aV b` and `comb b 0 eC` is `73568000 / 73568091`. -/
theorem jump_near (tables : Tables middleGram middleLoad b g) :
    ⟪aV b, comb b 0 eC⟫_ℝ ^ 2 = 73568000 / 73568091 * (‖aV b‖ ^ 2 * ‖comb b 0 eC‖ ^ 2) := by
  have F := facts tables
  have i := inner_comb tables
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, F.aa, aV, i, i, a_e, e_e]
  norm_num

section Model

open FanConstantOneModel

/-- `jump_exceeds` for the fields `middleFields` and the read `middleRead`. -/
theorem model_jump_exceeds :
    199 / 100 *
        ‖(Submodule.span ℝ (Set.range (middleFields 0))).starProjection middleRead‖ ^ 2 *
        (2 * loss [centerY middleFields, centerYpp middleFields] (comb middleFields 0 jumpC)) <
      ⟪middleRead, wordMap [centerY middleFields, centerYpp middleFields]
          (comb middleFields 0 jumpC) - comb middleFields 0 jumpC⟫_ℝ ^ 2 :=
  jump_exceeds middle_realized

end Model

end Jump

end Max.FanCenterGainControls

/-- info: 'Max.FanCenterGainControls.memory_two_impossible' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FanCenterGainControls.memory_two_impossible

/-- info: 'Max.FanCenterGainControls.start_storage_le_Y' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FanCenterGainControls.start_storage_le_Y

/-- info: 'Max.FanCenterGainControls.jump_exceeds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FanCenterGainControls.jump_exceeds

/-- info: 'Max.FanCenterGainControls.model_jump_exceeds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FanCenterGainControls.model_jump_exceeds
