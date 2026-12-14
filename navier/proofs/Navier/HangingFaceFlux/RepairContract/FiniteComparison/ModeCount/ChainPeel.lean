import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.ChainContinuant

/-! Tridiagonal matrices and static condensation of one chain.

`tridiag r a e` is the symmetric tridiagonal matrix with diagonal `a` and off-diagonal `e`. If
every `e i` with `i + 1 < r` is nonzero, its form has `sigNeg` the number of sign changes of the
continuants `cont a e 0, ..., cont a e r` after deleting zeros, a radical of dimension
`[cont a e r = 0]`, and `sigPos` the rest (`sigNeg_tridiag`); for integer data the continuants are
integers (`sigNeg_tridiag_int`).

Static condensation (`peel`). Let `A` be symmetric on `Fin n`, `idx : Fin r → Fin n` injective
with `0 < r`, the block of `A` on `idx` equal to `tridiag r a e`, every chain row other than the
last one vanishing off the chain, every `e i` with `i + 1 < r` nonzero, and either
`cont a e r ≠ 0` or the last chain row vanishing off the chain. If `B` vanishes on the chain rows
and columns and equals `A k l - rootRatio a e r * A root k * A root l` elsewhere, with `root` the
last chain coordinate, then `sigNeg A` is the number of sign changes of the continuants plus
`sigNeg B`, `sigPos A + V + [cont a e r = 0] = r + sigPos B`, and the radical of `A` plus `r`
equals `[cont a e r = 0]` plus the radical of `B`. -/

open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount

noncomputable section

open Finset Matrix QuadraticMap Module

/-! ### Tridiagonal matrices -/

/-- The symmetric tridiagonal matrix with diagonal `a` and off-diagonal `e`. -/
def tridiag (r : ℕ) (a e : ℕ → ℝ) : Matrix (Fin r) (Fin r) ℝ := fun i j =>
  if (i : ℕ) = j then a i else if (j : ℕ) = i + 1 then e i else
    if (i : ℕ) = j + 1 then e j else 0

theorem tridiag_isSymm (r : ℕ) (a e : ℕ → ℝ) : (tridiag r a e).IsSymm := by
  ext i j
  simp only [transpose_apply, tridiag]
  split_ifs <;> first | rfl | (exfalso; omega) | congr 1

private theorem sum_first_coord {r : ℕ} (c : ℝ) (y : Fin r → ℝ) :
    ∑ j : Fin r, (if (j : ℕ) = 0 then c else 0) * y j = c * coord y 0 := by
  rcases r with _ | r
  · simp [coord]
  · rw [Fin.sum_univ_succ]
    simp [coord]

/-- The form of `tridiag r a e` is `chainValue r a e`. -/
theorem tridiag_form : ∀ (r : ℕ) (a e : ℕ → ℝ) (x : Fin r → ℝ),
    x ⬝ᵥ tridiag r a e *ᵥ x = chainValue r a e x
  | 0, a, e, x => by simp [chainValue]
  | r + 1, a, e, x => by
    have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
    have h00 : tridiag (r + 1) a e 0 0 = a 0 := by simp [tridiag]
    have h0s : ∀ j : Fin r, tridiag (r + 1) a e 0 j.succ = if (j : ℕ) = 0 then e 0 else 0 := by
      intro j
      simp only [tridiag, Fin.val_zero, Fin.val_succ]
      split_ifs <;> first | rfl | (exfalso; omega)
    have hs0 : ∀ i : Fin r, tridiag (r + 1) a e i.succ 0 = if (i : ℕ) = 0 then e 0 else 0 := by
      intro i
      simp only [tridiag, Fin.val_zero, Fin.val_succ]
      by_cases hi : (i : ℕ) = 0 <;> simp [hi]
    have hss : ∀ i j : Fin r, tridiag (r + 1) a e i.succ j.succ =
        tridiag r (fun k => a (k + 1)) (fun k => e (k + 1)) i j := by
      intro i j
      simp only [tridiag, Fin.val_succ]
      by_cases h1 : (i : ℕ) = j
      · simp [h1]
      · rw [if_neg (by omega), if_neg h1]
        by_cases h2 : (j : ℕ) = i + 1
        · rw [if_pos (by omega), if_pos h2]
        · rw [if_neg (by omega), if_neg h2]
          by_cases h3 : (i : ℕ) = j + 1
          · rw [if_pos (by omega), if_pos h3]
          · rw [if_neg (by omega), if_neg h3]
    have ih : ∑ i : Fin r, x i.succ * ∑ j : Fin r,
        tridiag r (fun k => a (k + 1)) (fun k => e (k + 1)) i j * x j.succ =
        chainValue r (fun k => a (k + 1)) (fun k => e (k + 1)) (Fin.tail x) := by
      have := tridiag_form r (fun k => a (k + 1)) (fun k => e (k + 1)) (Fin.tail x)
      simpa [dotProduct, mulVec, Fin.tail] using this
    have e1 : ∑ j : Fin r, (if (j : ℕ) = 0 then e 0 else 0) * x j.succ =
        e 0 * coord (Fin.tail x) 0 := sum_first_coord (e 0) (Fin.tail x)
    have e2 : ∑ i : Fin r, x i.succ * ((if (i : ℕ) = 0 then e 0 else 0) * x 0) =
        e 0 * coord (Fin.tail x) 0 * x 0 := by
      rw [← e1, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hsplit : ∑ i : Fin r, x i.succ * ((if (i : ℕ) = 0 then e 0 else 0) * x 0 +
        ∑ j, tridiag r (fun k => a (k + 1)) (fun k => e (k + 1)) i j * x j.succ) =
        ∑ i : Fin r, x i.succ * ((if (i : ℕ) = 0 then e 0 else 0) * x 0) +
          ∑ i : Fin r, x i.succ *
            ∑ j, tridiag r (fun k => a (k + 1)) (fun k => e (k + 1)) i j * x j.succ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    conv_rhs => rw [hx, chainValue_cons]
    simp only [dotProduct, mulVec, Fin.sum_univ_succ, h00, h0s, hs0, hss]
    rw [hsplit, e1, e2, ih]
    ring

/-- Inertia of a symmetric tridiagonal matrix from its continuants. If every `e i` with
`i + 1 < r` is nonzero: `sigNeg` of the form of `tridiag r a e` is the number of sign changes of
`cont a e 0, ..., cont a e r` after deleting zeros, its radical has dimension
`[cont a e r = 0]`, and `sigPos + sigNeg + [cont a e r = 0] = r`. -/
theorem sigNeg_tridiag (r : ℕ) (a e : ℕ → ℝ) (he : ∀ i, i + 1 < r → e i ≠ 0) :
    sigNeg (tridiag r a e).toQuadraticForm' = variations (contList a e r) ∧
      finrank ℝ (tridiag r a e).toQuadraticForm'.radical = (if cont a e r = 0 then 1 else 0) ∧
      sigPos (tridiag r a e).toQuadraticForm' + variations (contList a e r) +
        (if cont a e r = 0 then 1 else 0) = r := by
  set T := (tridiag r a e).toQuadraticForm'
  have hR : (0 : QuadraticForm ℝ (Fin 0 → ℝ)) - rootRatio a e r •
      linMulLin (0 : (Fin 0 → ℝ) →ₗ[ℝ] ℝ) 0 = 0 := by
    ext x
    simp
  obtain ⟨n0, p0, z0⟩ := chain_signature (W := Fin 0 → ℝ) r a e 0 0 (T.prod 0) he (Or.inr rfl)
    fun x w => by
    simp [T, matrixForm_apply, tridiag_form]
  rw [hR] at n0 p0 z0
  obtain ⟨pp, pn, pz⟩ := sig_prod T (0 : QuadraticForm ℝ (Fin 0 → ℝ))
  obtain ⟨e1, e2, e3⟩ := sig_emptyFactor (0 : QuadraticForm ℝ (Fin 0 → ℝ))
    (Q := (0 : QuadraticForm ℝ (Fin 0 → ℝ)).prod (0 : QuadraticForm ℝ (Fin 0 → ℝ)))
    fun _ _ => by simp
  have h0 : ∀ q : ℕ, q ≤ finrank ℝ (Fin 0 → ℝ) → q = 0 := fun q hq => by simpa using hq
  have s1 : sigPos (0 : QuadraticForm ℝ (Fin 0 → ℝ)) = 0 := h0 _ (sigPos_le_finrank _)
  have s2 : sigNeg (0 : QuadraticForm ℝ (Fin 0 → ℝ)) = 0 := by
    have h := sigPos_le_finrank (-(0 : QuadraticForm ℝ (Fin 0 → ℝ)))
    rw [sigPos_neg] at h
    exact h0 _ h
  have s3 : finrank ℝ (0 : QuadraticForm ℝ (Fin 0 → ℝ)).radical = 0 :=
    h0 _ (Submodule.finrank_le _)
  rw [pn, s2] at n0
  rw [pp, s1] at p0
  rw [pz, s3] at z0
  refine ⟨by omega, by omega, by omega⟩

/-- Integer version of `sigNeg_tridiag`: for integer `a` and `e` with every `e i`, `i + 1 < r`,
nonzero, the counts are read from the integer continuants. -/
theorem sigNeg_tridiag_int (r : ℕ) (a e : ℕ → ℤ) (he : ∀ i, i + 1 < r → e i ≠ 0) :
    sigNeg (tridiag r (fun i => (a i : ℝ)) (fun i => (e i : ℝ))).toQuadraticForm' =
        variations ((List.range (r + 1)).map (cont (K := ℤ) a e)) ∧
      finrank ℝ (tridiag r (fun i => (a i : ℝ)) (fun i => (e i : ℝ))).toQuadraticForm'.radical =
        (if cont (K := ℤ) a e r = 0 then 1 else 0) ∧
      sigPos (tridiag r (fun i => (a i : ℝ)) (fun i => (e i : ℝ))).toQuadraticForm' +
        variations ((List.range (r + 1)).map (cont (K := ℤ) a e)) +
          (if cont (K := ℤ) a e r = 0 then 1 else 0) = r := by
  have hcast : ∀ k, cont (fun i => (a i : ℝ)) (fun i => (e i : ℝ)) k =
      ((cont (K := ℤ) a e k : ℤ) : ℝ) :=
    fun k => by simpa using cont_map a e (Int.castRingHom ℝ) k
  have hl : contList (fun i => (a i : ℝ)) (fun i => (e i : ℝ)) r =
      ((List.range (r + 1)).map (cont (K := ℤ) a e)).map (fun z : ℤ => (z : ℝ)) := by
    simp [contList, List.map_map, Function.comp_def, hcast]
  have hv : variations (contList (fun i => (a i : ℝ)) (fun i => (e i : ℝ)) r) =
      variations ((List.range (r + 1)).map (cont (K := ℤ) a e)) := by
    rw [hl, variations_map _ (fun x => by simp) (fun x => by simp)]
  have hz : (cont (fun i => (a i : ℝ)) (fun i => (e i : ℝ)) r = 0) ↔ cont (K := ℤ) a e r = 0 := by
    rw [hcast]
    exact Int.cast_eq_zero
  obtain ⟨h1, h2, h3⟩ := sigNeg_tridiag r (fun i => (a i : ℝ)) (fun i => (e i : ℝ))
    (fun i hi => by exact_mod_cast he i hi)
  rw [hv] at h1 h3
  by_cases h0 : cont (K := ℤ) a e r = 0
  · rw [if_pos (hz.mpr h0)] at h2 h3
    rw [if_pos h0]
    exact ⟨h1, h2, h3⟩
  · rw [if_neg (fun h => h0 (hz.mp h))] at h2 h3
    rw [if_neg h0]
    exact ⟨h1, h2, h3⟩

/-! ### Static condensation of one chain -/

section Peel

variable {n r : ℕ}

/-- `y` placed on the chain coordinates `idx`, zero elsewhere. -/
def chainEmbed (idx : Fin r → Fin n) (y : Fin r → ℝ) : Fin n → ℝ :=
  fun k => ∑ s, if idx s = k then y s else 0

/-- `chainEmbed idx` as a linear map. -/
def chainEmbedL (idx : Fin r → Fin n) : (Fin r → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun := chainEmbed idx
  map_add' y z := by
    funext k
    simp only [chainEmbed, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
  map_smul' c y := by
    funext k
    simp only [chainEmbed, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp

/-- Functions vanishing on the chain coordinates. -/
def offChain (idx : Fin r → Fin n) : Submodule ℝ (Fin n → ℝ) where
  carrier := {x | ∀ s, x (idx s) = 0}
  add_mem' hx hy s := by simp [hx s, hy s]
  zero_mem' _ := rfl
  smul_mem' c x hx s := by simp [hx s]

theorem chainEmbed_apply_idx {idx : Fin r → Fin n} (hidx : Function.Injective idx)
    (y : Fin r → ℝ) (s : Fin r) : chainEmbed idx y (idx s) = y s := by
  simp only [chainEmbed, hidx.eq_iff]
  simp

theorem chainEmbed_apply_off {idx : Fin r → Fin n} (y : Fin r → ℝ) {k : Fin n}
    (hk : ∀ t, idx t ≠ k) : chainEmbed idx y k = 0 := by
  simp [chainEmbed, hk]

theorem sum_chainEmbed (idx : Fin r → Fin n) (y : Fin r → ℝ) (f : Fin n → ℝ) :
    ∑ k, chainEmbed idx y k * f k = ∑ s, y s * f (idx s) := by
  simp only [chainEmbed, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => by simp [ite_mul]

/-- `(y, w) ↦ chainEmbed idx y + w` from `(Fin r → ℝ) × offChain idx` onto `Fin n → ℝ`. -/
def chainSplit {idx : Fin r → Fin n} (hidx : Function.Injective idx) :
    ((Fin r → ℝ) × offChain idx) ≃ₗ[ℝ] (Fin n → ℝ) :=
  LinearEquiv.ofBijective
    ((chainEmbedL idx).comp (LinearMap.fst ℝ (Fin r → ℝ) (offChain idx)) +
      (offChain idx).subtype.comp (LinearMap.snd ℝ (Fin r → ℝ) (offChain idx)))
    ⟨by
      rintro ⟨y, w⟩ ⟨y', w'⟩ h
      have hy : y = y' := by
        funext s
        have := congrFun h (idx s)
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
          LinearMap.snd_apply, Submodule.subtype_apply, Pi.add_apply] at this
        change chainEmbed idx y (idx s) + (w : Fin n → ℝ) (idx s) =
          chainEmbed idx y' (idx s) + (w' : Fin n → ℝ) (idx s) at this
        rwa [chainEmbed_apply_idx hidx, chainEmbed_apply_idx hidx, w.2 s, w'.2 s, add_zero,
          add_zero] at this
      subst hy
      have hw : (w : Fin n → ℝ) = w' := by
        have := h
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
          LinearMap.snd_apply, Submodule.subtype_apply] at this
        exact add_left_cancel this
      exact Prod.ext rfl (Subtype.ext hw),
    by
      intro x
      refine ⟨(fun s => x (idx s), ⟨x - chainEmbed idx (fun s => x (idx s)), fun s => ?_⟩), ?_⟩
      · simp [chainEmbed_apply_idx hidx]
      · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
          LinearMap.snd_apply, Submodule.subtype_apply]
        change chainEmbed idx _ + (x - chainEmbed idx _) = x
        abel⟩

theorem chainSplit_apply {idx : Fin r → Fin n} (hidx : Function.Injective idx)
    (y : Fin r → ℝ) (w : offChain idx) : chainSplit hidx (y, w) = chainEmbed idx y + w := rfl

/-- The zero form on `Fin m → ℝ` has `sigPos = sigNeg = 0` and a radical of dimension `m`. -/
theorem sig_zeroForm (m : ℕ) :
    sigPos (0 : QuadraticForm ℝ (Fin m → ℝ)) = 0 ∧ sigNeg (0 : QuadraticForm ℝ (Fin m → ℝ)) = 0 ∧
      finrank ℝ (0 : QuadraticForm ℝ (Fin m → ℝ)).radical = m := by
  have hrad : (0 : QuadraticForm ℝ (Fin m → ℝ)).radical = ⊤ := by
    ext x
    simp [QuadraticMap.mem_radical_iff']
  have t := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := (0 : QuadraticForm ℝ (Fin m → ℝ)))
  rw [hrad, finrank_top, Module.finrank_fin_fun] at t
  rw [hrad, finrank_top, Module.finrank_fin_fun]
  refine ⟨by omega, by omega, rfl⟩

/-- Static condensation of one chain. Let `A` be symmetric on `Fin n`, `idx : Fin r → Fin n`
injective with `0 < r`, the block of `A` on `idx` equal to `tridiag r a e`, every chain row other
than the last one vanishing off the chain, every `e i` with `i + 1 < r` nonzero, and either
`cont a e r ≠ 0` or the last chain row vanishing off the chain. If `B` vanishes on the chain rows
and columns and equals `A k l - rootRatio a e r * A root k * A root l` elsewhere, `root` the last
chain coordinate, then `sigNeg A = V + sigNeg B`, `sigPos A + V + [cont a e r = 0] = r + sigPos B`
and `finrank (radical A) + r = [cont a e r = 0] + finrank (radical B)`, with `V` the number of sign
changes of `cont a e 0, ..., cont a e r` after deleting zeros. -/
theorem peel (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) (idx : Fin r → Fin n)
    (hidx : Function.Injective idx) (hr : 0 < r) (a e : ℕ → ℝ)
    (hblock : ∀ s t, A (idx s) (idx t) = tridiag r a e s t)
    (hoff : ∀ s : Fin r, (s : ℕ) + 1 < r → ∀ k, (∀ t, idx t ≠ k) → A (idx s) k = 0)
    (he : ∀ i, i + 1 < r → e i ≠ 0)
    (hD : cont a e r ≠ 0 ∨ ∀ k, (∀ t, idx t ≠ k) → A (idx ⟨r - 1, by omega⟩) k = 0)
    (hB : ∀ k l, B k l = if (∃ s, idx s = k) ∨ (∃ s, idx s = l) then 0 else
      A k l - rootRatio a e r * A (idx ⟨r - 1, by omega⟩) k * A (idx ⟨r - 1, by omega⟩) l) :
    sigNeg A.toQuadraticForm' = variations (contList a e r) + sigNeg B.toQuadraticForm' ∧
      sigPos A.toQuadraticForm' + variations (contList a e r) + (if cont a e r = 0 then 1 else 0) =
        r + sigPos B.toQuadraticForm' ∧
      finrank ℝ A.toQuadraticForm'.radical + r =
        (if cont a e r = 0 then 1 else 0) + finrank ℝ B.toQuadraticForm'.radical := by
  set root := idx ⟨r - 1, by omega⟩
  set W := offChain idx
  let β : W →ₗ[ℝ] ℝ := (LinearMap.proj root ∘ₗ A.mulVecLin) ∘ₗ W.subtype
  let R : QuadraticForm ℝ W := A.toQuadraticForm'.comp W.subtype
  let φ := chainSplit hidx
  have hβ : ∀ w : W, β w = ∑ k, A root k * (w : Fin n → ℝ) k := fun w => by
    simp [β, mulVec, dotProduct]
  have hβ0 : cont a e r ≠ 0 ∨ β = 0 := by
    rcases hD with h | h
    · exact Or.inl h
    · right
      ext w
      rw [hβ]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : ∃ t, idx t = k
      · obtain ⟨t, rfl⟩ := hk
        rw [w.2 t, mul_zero]
      · push Not at hk
        rw [h k hk, zero_mul]
  -- the form of `A` in the split coordinates
  have hQ : ∀ y (w : W), A.toQuadraticForm'.comp φ.toLinearMap (y, w) =
      chainValue r a e y + 2 * coord y (r - 1) * β w + R w := fun y w => by
    change A.toQuadraticForm' (chainEmbed idx y + (w : Fin n → ℝ)) = _
    have hcross : (chainEmbed idx y) ⬝ᵥ A *ᵥ (w : Fin n → ℝ) = coord y (r - 1) * β w := by
      rw [dotProduct, sum_chainEmbed]
      have hterm : ∀ s : Fin r, y s * (A *ᵥ (w : Fin n → ℝ)) (idx s) =
          if (s : ℕ) = r - 1 then coord y (r - 1) * β w else 0 := fun s => by
        by_cases hs : (s : ℕ) = r - 1
        · have hs' : s = ⟨r - 1, by omega⟩ := Fin.ext hs
          have hy : coord y (r - 1) = y s := by
            rw [hs']
            simp [coord, show r - 1 < r by omega]
          rw [if_pos hs, hβ, hy, hs']
          simp [mulVec, dotProduct, root]
        · rw [if_neg hs]
          have : (A *ᵥ (w : Fin n → ℝ)) (idx s) = 0 := by
            simp only [mulVec, dotProduct]
            refine Finset.sum_eq_zero fun k _ => ?_
            by_cases hk : ∃ t, idx t = k
            · obtain ⟨t, rfl⟩ := hk
              rw [w.2 t, mul_zero]
            · push Not at hk
              rw [hoff s (by omega) k hk, zero_mul]
          rw [this, mul_zero]
      rw [Finset.sum_congr rfl fun s _ => hterm s,
        Finset.sum_eq_single (⟨r - 1, by omega⟩ : Fin r)]
      · simp
      · intro b _ hb
        rw [if_neg (fun h => hb (Fin.ext h))]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hchain : (chainEmbed idx y) ⬝ᵥ A *ᵥ chainEmbed idx y = chainValue r a e y := by
      rw [← tridiag_form]
      simp only [dotProduct, mulVec]
      rw [sum_chainEmbed]
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      rw [show (∑ k, A (idx s) k * chainEmbed idx y k) =
          ∑ k, chainEmbed idx y k * A (idx s) k from Finset.sum_congr rfl fun k _ => mul_comm _ _,
        sum_chainEmbed]
      exact Finset.sum_congr rfl fun t _ => by rw [hblock, mul_comm]
    have hsymm : (w : Fin n → ℝ) ⬝ᵥ A *ᵥ chainEmbed idx y =
        (chainEmbed idx y) ⬝ᵥ A *ᵥ (w : Fin n → ℝ) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]
    rw [matrixForm_apply, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      hsymm, hcross, hchain]
    simp only [R, QuadraticMap.comp_apply, Submodule.subtype_apply, matrixForm_apply]
    ring
  obtain ⟨cn, cp, cz⟩ := chain_signature r a e β R _ he hβ0 hQ
  obtain ⟨ap, an, az⟩ := sig_equivalent
    (⟨⟨φ, fun _ => rfl⟩⟩ : QuadraticMap.Equivalent (A.toQuadraticForm'.comp φ.toLinearMap)
      A.toQuadraticForm')
  -- the form of `B` in the split coordinates
  set R' := R - rootRatio a e r • linMulLin β β
  have hBform : ∀ y (w : W), B.toQuadraticForm'.comp φ.toLinearMap (y, w) =
      ((0 : QuadraticForm ℝ (Fin r → ℝ)).prod R') (y, w) := fun y w => by
    change B.toQuadraticForm' (chainEmbed idx y + (w : Fin n → ℝ)) = _
    have hx : ∀ k, (∀ t, idx t ≠ k) →
        (chainEmbed idx y + (w : Fin n → ℝ)) k = (w : Fin n → ℝ) k := fun k hk => by
      simp [chainEmbed_apply_off y hk]
    have hBw : ∀ k l, (chainEmbed idx y + (w : Fin n → ℝ)) k * B k l *
        (chainEmbed idx y + (w : Fin n → ℝ)) l =
        (w : Fin n → ℝ) k * (A k l - rootRatio a e r * A root k * A root l) *
          (w : Fin n → ℝ) l := fun k l => by
      rw [hB]
      by_cases hk : ∃ s, idx s = k
      · obtain ⟨s, rfl⟩ := hk
        rw [if_pos (Or.inl ⟨s, rfl⟩), w.2 s]
        ring
      by_cases hl : ∃ s, idx s = l
      · obtain ⟨s, rfl⟩ := hl
        rw [if_pos (Or.inr ⟨s, rfl⟩), w.2 s]
        ring
      push Not at hk hl
      rw [if_neg (by push Not; exact ⟨hk, hl⟩), hx k hk, hx l hl]
    rw [matrixForm_apply]
    have hsum : (chainEmbed idx y + (w : Fin n → ℝ)) ⬝ᵥ B *ᵥ (chainEmbed idx y + (w : Fin n → ℝ)) =
        ∑ k, ∑ l, (chainEmbed idx y + (w : Fin n → ℝ)) k * B k l *
          (chainEmbed idx y + (w : Fin n → ℝ)) l := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hsum]
    simp only [hBw]
    simp only [QuadraticMap.prod_apply, QuadraticMap.zero_apply, zero_add, R', R,
      QuadraticMap.sub_apply, QuadraticMap.smul_apply, QuadraticMap.comp_apply, linMulLin_apply,
      Submodule.subtype_apply, matrixForm_apply, hβ, smul_eq_mul]
    simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, mul_sub, sub_mul,
      Finset.sum_sub_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hBeq :
      B.toQuadraticForm'.comp φ.toLinearMap = (0 : QuadraticForm ℝ (Fin r → ℝ)).prod R' := by
    ext ⟨y, w⟩
    exact hBform y w
  obtain ⟨bp, bn, bz⟩ := sig_equivalent
    (⟨⟨φ, fun _ => rfl⟩⟩ : QuadraticMap.Equivalent (B.toQuadraticForm'.comp φ.toLinearMap)
      B.toQuadraticForm')
  rw [hBeq] at bp bn bz
  obtain ⟨pp, pn, pz⟩ := sig_prod (0 : QuadraticForm ℝ (Fin r → ℝ)) R'
  obtain ⟨zp, zn, zz⟩ := sig_zeroForm r
  rw [pp, zp] at bp
  rw [pn, zn] at bn
  rw [pz, zz] at bz
  refine ⟨?_, ?_, ?_⟩
  · rw [← an, cn, ← bn, zero_add]
  · rw [← ap, cp, ← bp, zero_add]
  · rw [← az, cz, ← bz]
    ring

end Peel

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount
