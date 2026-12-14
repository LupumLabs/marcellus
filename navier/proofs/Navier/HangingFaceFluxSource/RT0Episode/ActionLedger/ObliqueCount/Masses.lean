import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount.Count

/-! # Oblique masses: at most `4n - 1` pieces

`n` cells with masses `mᵢ = αᵢ + βᵢ z` affine in the progress `z = x₁ + x₂` and progress forms
`aᵢ dz² + 2bᵢ dz dy + cᵢ dy²`: the coefficients are `A = Σ aᵢ/mᵢ`, `B = Σ bᵢ/mᵢ`, `C = Σ cᵢ/mᵢ`,
with no `y`. With `P = ∏ mᵢ` (degree at most `n`) and the cleared sums `P Σ kᵢ/mᵢ` (degree at
most `n - 1`), the thresholds are `L = N₀/√(D₀ P)`, `N₀ = P B`, `D₀ = P A`, and
`H = N₁/√(D₁ P)`, `N₁ = P (B + C)`, `D₁ = P (A + 2B + C)`. A level point of either threshold
is a root of `N_t² - p² D_t P`, of degree at most `2n - 1`. If that polynomial vanishes, the
threshold squares to `p²` and, being continuous, equals `p` everywhere or nowhere. The count on
the real line then gives at most `2 (2n - 1) + 1 = 4n - 1` pieces. Positive definite cells with
positive masses give an elliptic sum.
-/

open Polynomial Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount

open StopCalibration.Slope

noncomputable section

variable {n : ℕ} (α β : Fin n → ℝ)

/-- `Σᵢ kᵢ / (αᵢ + βᵢ z)`. -/
def cellSum (k : Fin n → ℝ) (z : ℝ) : ℝ := ∑ i, k i / (α i + β i * z)

/-- The mass `αᵢ + βᵢ z` as a polynomial. -/
def massPoly (i : Fin n) : ℝ[X] := C (α i) + C (β i) * X

/-- `P = ∏ mᵢ`. -/
def massProd : ℝ[X] := ∏ i, massPoly α β i

/-- `P Σ kᵢ/mᵢ = Σ kᵢ ∏_{j ≠ i} mⱼ`. -/
def cleared (k : Fin n → ℝ) : ℝ[X] := ∑ i, C (k i) * ∏ j ∈ Finset.univ.erase i, massPoly α β j

/-- `N² - p² D P`: its roots contain the level points of the threshold `N/√(D P)`. -/
def levelPoly (N D : ℝ[X]) (p : ℝ) : ℝ[X] := N ^ 2 - C (p ^ 2) * D * massProd α β

variable {α β}

theorem eval_massPoly (i : Fin n) (z : ℝ) : (massPoly α β i).eval z = α i + β i * z := by
  simp [massPoly]

theorem eval_massProd (z : ℝ) : (massProd α β).eval z = ∏ i, (α i + β i * z) := by
  simp [massProd, eval_prod, eval_massPoly]

theorem eval_cleared (k : Fin n → ℝ) {z : ℝ} (hz : ∀ i, α i + β i * z ≠ 0) :
    (cleared α β k).eval z = (∏ i, (α i + β i * z)) * cellSum α β k z := by
  simp only [cleared, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_massPoly, cellSum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hi := hz i
  calc k i * ∏ x ∈ Finset.univ.erase i, (α x + β x * z)
      = (∏ x ∈ Finset.univ.erase i, (α x + β x * z)) * k i *
          ((α i + β i * z) * (α i + β i * z)⁻¹) := by rw [mul_inv_cancel₀ hi]; ring
    _ = _ := by ring

theorem natDegree_massPoly_le (i : Fin n) : (massPoly α β i).natDegree ≤ 1 := by
  unfold massPoly
  compute_degree

theorem natDegree_massProd_le : (massProd α β).natDegree ≤ n := by
  refine (natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => natDegree_massPoly_le (α := α) (β := β) i).trans ?_
  simp

theorem natDegree_cleared_le (k : Fin n → ℝ) : (cleared α β k).natDegree ≤ n - 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun j _ => natDegree_massPoly_le (α := α) (β := β) j).trans ?_
  simp [Finset.card_erase_of_mem]

theorem natDegree_levelPoly_le {N D : ℝ[X]} (p : ℝ) (hn : 1 ≤ n) (hN : N.natDegree ≤ n - 1)
    (hD : D.natDegree ≤ n - 1) : (levelPoly α β N D p).natDegree ≤ 2 * n - 1 := by
  unfold levelPoly
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_pow_le).trans (by omega)
  · refine (natDegree_mul_le).trans ?_
    have h₁ := (natDegree_C_mul_le (p ^ 2) D).trans hD
    have h₂ := natDegree_massProd_le (α := α) (β := β)
    omega

theorem cellSum_add_two (a b c : Fin n → ℝ) (z : ℝ) :
    cellSum α β (fun i => a i + 2 * b i + c i) z =
      cellSum α β a z + 2 * cellSum α β b z + cellSum α β c z := by
  simp only [cellSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem cellSum_add (b c : Fin n → ℝ) (z : ℝ) :
    cellSum α β (fun i => b i + c i) z = cellSum α β b z + cellSum α β c z := by
  simp only [cellSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem cellSum_continuousOn (k : Fin n → ℝ) {s : Set ℝ} (hm : ∀ i, ∀ z ∈ s, α i + β i * z ≠ 0) :
    ContinuousOn (cellSum α β k) s := by
  unfold cellSum
  exact continuousOn_finsetSum _ fun i _ =>
    continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      (hm i)

/-- Positive definite cells with positive masses give an elliptic sum. -/
theorem cellSum_elliptic {a b c : Fin n → ℝ} {z : ℝ} (hn : 0 < n) (mass : ∀ i, 0 < α i + β i * z)
    (cell : ∀ i, 0 < a i ∧ b i ^ 2 < a i * c i) :
    0 < cellSum α β a z ∧ cellSum α β b z ^ 2 < cellSum α β a z * cellSum α β c z := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hA : 0 < cellSum α β a z :=
    Finset.sum_pos (fun i _ => div_pos (cell i).1 (mass i)) Finset.univ_nonempty
  have lin₀ (X Y W : ℝ) : ∑ i, (a i * X - 2 * b i * Y + c i * W) / (α i + β i * z) =
      X * cellSum α β a z - 2 * Y * cellSum α β b z + W * cellSum α β c z := by
    simp only [cellSum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  set A := cellSum α β a z
  set B := cellSum α β b z
  set Cc := cellSum α β c z
  have lin : ∑ i, (a i * B ^ 2 - 2 * b i * (B * A) + c i * A ^ 2) / (α i + β i * z) =
      B ^ 2 * A - 2 * (B * A) * B + A ^ 2 * Cc := lin₀ _ _ _
  have pos : 0 < ∑ i, (a i * B ^ 2 - 2 * b i * (B * A) + c i * A ^ 2) / (α i + β i * z) := by
    refine Finset.sum_pos (fun i _ => div_pos ?_ (mass i)) Finset.univ_nonempty
    have ha := (cell i).1
    have hd := (cell i).2
    have e : a i * (a i * B ^ 2 - 2 * b i * (B * A) + c i * A ^ 2) =
        (a i * B - b i * A) ^ 2 + (a i * c i - b i ^ 2) * A ^ 2 := by ring
    have : 0 < a i * (a i * B ^ 2 - 2 * b i * (B * A) + c i * A ^ 2) := by
      rw [e]
      have : 0 < (a i * c i - b i ^ 2) * A ^ 2 := mul_pos (by linarith) (by positivity)
      nlinarith [sq_nonneg (a i * B - b i * A)]
    exact pos_of_mul_pos_right this ha.le
  rw [lin] at pos
  refine ⟨hA, ?_⟩
  nlinarith

/-! ## Level points are roots -/

theorem level_root {P A B p : ℝ} (hA : 0 < A) (h : B / Real.sqrt A = p) :
    (P * B) ^ 2 - p ^ 2 * (P * A) * P = 0 := by
  have s := Real.sq_sqrt hA.le
  have hs := Real.sqrt_pos.2 hA
  rw [← h, div_pow, s]
  field_simp
  ring

theorem level_sq {P A B p : ℝ} (hP : 0 < P) (hA : 0 < A)
    (h : (P * B) ^ 2 - p ^ 2 * (P * A) * P = 0) :
    (B / Real.sqrt A) ^ 2 = p ^ 2 := by
  have s := Real.sq_sqrt hA.le
  rw [div_pow, s, div_eq_iff hA.ne']
  have : P ^ 2 * (B ^ 2 - p ^ 2 * A) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h' | h'
  · exact absurd h' (by positivity)
  · linarith

/-- A continuous threshold whose level points are roots of `Q`, and which squares to `p²` when
`Q = 0`, equals `p` on the whole open interval or has at most `deg Q` level points there. -/
theorem level_alternative {T : ℝ → ℝ} {Q : ℝ[X]} {k : ℕ} {z₀ z₁ p : ℝ}
    (hT : ContinuousOn T (Icc z₀ z₁)) (hdeg : Q.natDegree ≤ k)
    (root : ∀ z ∈ Icc z₀ z₁, T z = p → Q.eval z = 0)
    (zero : Q = 0 → ∀ z ∈ Icc z₀ z₁, T z ^ 2 = p ^ 2) :
    (∀ z ∈ Ioo z₀ z₁, T z = p) ∨ {z ∈ Ioo z₀ z₁ | T z = p}.encard ≤ k := by
  by_cases hQ : Q = 0
  · have sq := zero hQ
    by_cases hex : ∃ z ∈ Ioo z₀ z₁, T z = p
    · left
      obtain ⟨z, hz, hTz⟩ := hex
      intro z' hz'
      by_contra hne
      have hneg : T z' = -p := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 (sq z' (Ioo_subset_Icc_self hz')) with h | h
        · exact absurd h hne
        · exact h
      have sub : uIcc z z' ⊆ Icc z₀ z₁ :=
        uIcc_subset_Icc (Ioo_subset_Icc_self hz) (Ioo_subset_Icc_self hz')
      have mem : (0 : ℝ) ∈ uIcc (T z) (T z') := by
        rw [hTz, hneg, mem_uIcc]
        rcases le_total 0 p with h | h
        · exact Or.inr ⟨by linarith, h⟩
        · exact Or.inl ⟨h, by linarith⟩
      obtain ⟨w, hw, hw0⟩ := intermediate_value_uIcc (hT.mono sub) mem
      have hp : p = 0 := by
        have := sq w (sub hw)
        rw [hw0] at this
        nlinarith [sq_nonneg p]
      exact hne (by rw [hneg, hp, neg_zero])
    · right
      have : {z ∈ Ioo z₀ z₁ | T z = p} = ∅ := by
        ext z
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
        exact fun hz e => hex ⟨z, hz, e⟩
      rw [this, encard_empty]
      exact zero_le
  · right
    calc {z ∈ Ioo z₀ z₁ | T z = p}.encard ≤ (↑Q.roots.toFinset : Set ℝ).encard := by
          refine encard_le_encard fun z hz => ?_
          simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hQ, IsRoot.def]
          exact root z (Ioo_subset_Icc_self hz.1) hz.2
      _ = Q.roots.toFinset.card := encard_coe_eq_coe_finsetCard _
      _ ≤ k := by exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' Q).trans hdeg)

/-- The thresholds in cleared form: `L = N₀/√(D₀ P)`. -/
theorem threshold_eq_cleared (a b : Fin n → ℝ) {z : ℝ} (hm : ∀ i, 0 < α i + β i * z) :
    threshold (cellSum α β a z) (cellSum α β b z) =
      (cleared α β b).eval z / Real.sqrt ((cleared α β a).eval z * (massProd α β).eval z) := by
  have hz : ∀ i, α i + β i * z ≠ 0 := fun i => (hm i).ne'
  have hP : 0 < ∏ i, (α i + β i * z) := Finset.prod_pos fun i _ => hm i
  rw [eval_cleared _ hz, eval_cleared _ hz, eval_massProd,
    show (∏ i, (α i + β i * z)) * cellSum α β a z * ∏ i, (α i + β i * z) =
      (∏ i, (α i + β i * z)) ^ 2 * cellSum α β a z by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hP.le, threshold_eq, mul_div_mul_left _ _ hP.ne']

/-- `H = N₁/√(D₁ P)`, `N₁ = P (B + C)`, `D₁ = P (A + 2B + C)`. -/
theorem upper_eq_cleared (a b c : Fin n → ℝ) {z : ℝ} (hm : ∀ i, 0 < α i + β i * z) :
    upper (cellSum α β a z) (cellSum α β b z) (cellSum α β c z) =
      (cleared α β (fun i => b i + c i)).eval z /
        Real.sqrt ((cleared α β (fun i => a i + 2 * b i + c i)).eval z *
          (massProd α β).eval z) := by
  have := threshold_eq_cleared (fun i => a i + 2 * b i + c i) (fun i => b i + c i) hm
  rw [← this, threshold_eq, cellSum_add, cellSum_add_two, upper_eq]

/-- X2: at most `4n - 1` pieces under oblique mass symmetry. -/
theorem oblique_pieces_le {n : ℕ} (α β a b c : Fin n → ℝ) {z₀ z₁ p : ℝ}
    (mass : ∀ i, ∀ z ∈ Icc z₀ z₁, 0 < α i + β i * z)
    (ell : ∀ z ∈ Icc z₀ z₁, 0 < ∑ i, a i / (α i + β i * z) ∧
      (∑ i, b i / (α i + β i * z)) ^ 2 <
        (∑ i, a i / (α i + β i * z)) * ∑ i, c i / (α i + β i * z)) :
    (pieces (fun z => Regime.ofSlope (clampSlope (∑ i, a i / (α i + β i * z))
      (∑ i, b i / (α i + β i * z)) (∑ i, c i / (α i + β i * z)) p)) z₀ z₁).encard ≤
        (4 * n - 1 : ℕ) := by
  rcases le_or_gt z₁ z₀ with hz | hz
  · have : pieces (fun z => Regime.ofSlope (clampSlope (∑ i, a i / (α i + β i * z))
        (∑ i, b i / (α i + β i * z)) (∑ i, c i / (α i + β i * z)) p)) z₀ z₁ = ∅ := by
      ext q
      simp only [mem_empty_iff_false, iff_false]
      intro hq
      exact absurd (hq.1.trans_lt hq.2.1) (not_lt.2 (hq.2.2.1.trans hz))
    rw [this, encard_empty]
    exact zero_le
  have hn : 1 ≤ n := by
    by_contra h0
    have : n = 0 := by omega
    subst this
    have := (ell z₀ ⟨le_rfl, hz.le⟩).1
    simp at this
  set A := cellSum α β a
  set B := cellSum α β b
  set Cc := cellSum α β c
  have hm : ∀ i, ∀ z ∈ Icc z₀ z₁, α i + β i * z ≠ 0 := fun i z h => (mass i z h).ne'
  have E (z : ℝ) (h : z ∈ Icc z₀ z₁) : Elliptic (A z) (B z) (Cc z) := ⟨(ell z h).1, (ell z h).2⟩
  have cA := cellSum_continuousOn a hm
  have cB := cellSum_continuousOn b hm
  have cC := cellSum_continuousOn c hm
  have cL := threshold_continuousOn cA cB fun z h => (E z h).pos
  have cH := upper_continuousOn cA cB cC E
  have nhds {f : ℝ → ℝ} (hf : ContinuousOn f (Icc z₀ z₁)) :
      ∀ x ∈ Ioo z₀ z₁, ContinuousAt f x := fun x hx => hf.continuousAt (Icc_mem_nhds hx.1 hx.2)
  have hP (z : ℝ) (h : z ∈ Icc z₀ z₁) : 0 < ∏ i, (α i + β i * z) :=
    Finset.prod_pos fun i _ => mass i z h
  have evalLevel (kN kD : Fin n → ℝ) (z : ℝ) (h : z ∈ Icc z₀ z₁) :
      (levelPoly α β (cleared α β kN) (cleared α β kD) p).eval z =
        ((∏ i, (α i + β i * z)) * cellSum α β kN z) ^ 2 -
          p ^ 2 * ((∏ i, (α i + β i * z)) * cellSum α β kD z) * ∏ i, (α i + β i * z) := by
    simp only [levelPoly, eval_sub, eval_pow, eval_mul, eval_C, eval_cleared _ (fun i => hm i z h),
      eval_massProd]
  have zL := level_alternative (k := 2 * n - 1) (p := p) cL
    (natDegree_levelPoly_le p hn (natDegree_cleared_le b) (natDegree_cleared_le a))
    (fun z h e => by rw [evalLevel b a z h]; exact level_root (E z h).pos e)
    (fun h0 z h => level_sq (hP z h) (E z h).pos (by
      have := congrArg (eval z) h0
      rwa [eval_zero, evalLevel b a z h] at this))
  have q1 (z : ℝ) (h : z ∈ Icc z₀ z₁) :
      0 < cellSum α β (fun i => a i + 2 * b i + c i) z := by
    rw [cellSum_add_two]
    have := (E z h).quad_pos 1
    simp only [quad] at this
    linarith
  have hHz (z : ℝ) : upper (A z) (B z) (Cc z) =
      cellSum α β (fun i => b i + c i) z /
        Real.sqrt (cellSum α β (fun i => a i + 2 * b i + c i) z) := by
    rw [cellSum_add, cellSum_add_two, upper_eq]
  have zH := level_alternative (k := 2 * n - 1) (p := p) cH
    (natDegree_levelPoly_le p hn (natDegree_cleared_le _) (natDegree_cleared_le _))
    (fun z h e => by
      rw [evalLevel _ _ z h]
      rw [hHz z] at e
      exact level_root (q1 z h) e)
    (fun h0 z h => by
      rw [hHz z]
      refine level_sq (hP z h) (q1 z h) ?_
      have := congrArg (eval z) h0
      rwa [eval_zero, evalLevel _ _ z h] at this)
  have count := encard_regime_le (p := p) (nhds cL) (nhds cH) zL zH
  refine (le_of_eq (congrArg Set.encard (pieces_clampSlope (A := A) (B := B) (C := Cc)
    fun z h => E z (Ioo_subset_Icc_self h)))).trans (count.trans ?_)
  exact_mod_cast (by omega : 2 * (2 * n - 1) + 1 ≤ 4 * n - 1)

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount
