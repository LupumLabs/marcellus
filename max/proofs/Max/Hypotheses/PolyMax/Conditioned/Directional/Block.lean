import Max.Hypotheses.PolyMax.Conditioned.Directional.Separation
import Max.Hypotheses.PolyMax.Conditioned.Directional.Transfer

/-! # One signed field approximant across an arbitrary radial gap -/

namespace Max.Hypotheses.PolyMax.Conditioned.Directional

open Electrostatics Finset

set_option autoImplicit false
noncomputable section

/-- A center and the fixed subset of sites expanded from the inside. -/
structure Block (n : ℕ) where
  center : Space
  near : Finset (Fin n)

namespace Block

variable {n g e d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {s : Block n}
  {r W : ℝ} {u v : Space} {b : Space →L[ℝ] ℝ}

def series (s : Block n) (p : Fin n → Space) (q : Fin n → ℝ) : Laurent where
  outer z := ∑ i ∈ s.nearᶜ, source (p i - s.center) (q i) z
  inner z := ∑ i ∈ s.near, inverted (p i - s.center) (q i) z

/-- The `g` octaves on either side of the observation radius are free
of sites, with a fixed safety margin at the two ends. -/
structure Gap (s : Block n) (p : Fin n → Space) (r : ℝ) (g : ℕ) : Prop where
  pos : 0 < r
  inside : ∀ i ∈ s.near, dist s.center (p i) ≤ r/2^g/8
  outside : ∀ i ∉ s.near, 4*(2^g*r) ≤ dist s.center (p i)

namespace Gap

theorem clear (h : s.Gap p r g) (i) :
    dist s.center (p i) ≤ r/2^g/8 ∨ 4*(2^g*r) ≤ dist s.center (p i) := by
  by_cases hi : i ∈ s.near
  · exact Or.inl (h.inside i hi)
  exact Or.inr (h.outside i hi)

theorem value (h : s.Gap p r g) (q : Fin n → ℝ) (lo : r/2^g ≤ ‖v‖) :
    (s.series p q).value v = field p q (s.center + v) := by
  have pos := h.pos
  have nv := norm_pos_iff.mp ((by positivity : 0 < r/2^g).trans_le lo)
  have id (i) : weight p q (s.center+v) i • (s.center+v - p i) =
      source (p i - s.center) (q i) v := by
    rw [source,weight,dist_eq_norm,dist_eq_norm,show s.center+v - p i = v - (p i - s.center)
      by abel]
  rw [field,← sum_compl_add_sum s.near,Laurent.value]
  simp_rw [id]
  refine congrArg (fun z : Space => (s.series p q).outer v + z) ?_
  change ‖v‖⁻¹ • (∑ i ∈ s.near, inverted (p i - s.center) (q i) (flip v)) = _
  rw [smul_sum]
  apply sum_congr rfl
  intro i hi
  have ne : v ≠ p i - s.center := by
    intro e
    rw [e,← dist_eq_norm,dist_comm] at lo
    linarith [h.inside i hi, show 0 < r/2^g by positivity]
  rw [inverted_flip _ nv ne,inv_smul_smul₀ (norm_ne_zero_iff.mpr nv)]

theorem valid (h : s.Gap p r g) (q : Fin n → ℝ) (hg : 1 ≤ g) :
    (s.series p q).Valid (2^g*r) (2^g/r) := by
  have pos := h.pos
  refine ⟨by positivity, by positivity, ?_, ?_, ?_⟩
  · rw [show (2:ℝ)^g*r*(2^g/r) = 2^g*2^g by field_simp]
    have a : (2:ℝ)^1 ≤ 2^g := pow_le_pow_right₀ (by norm_num) hg
    nlinarith
  · intro b z hz
    change Harm (fun v => b (∑ i ∈ s.nearᶜ, source (p i - s.center) (q i) v)) z
    simp_rw [map_sum]
    apply Harm.sum
    intro i hi
    have ne : z ≠ p i - s.center := by
      intro e
      rw [e,← dist_eq_norm,dist_comm] at hz
      linarith [h.outside i (mem_compl.mp hi),show 0 < 2^g*r by positivity]
    exact source_harm (q i) b ne
  · intro b z hz
    change Harm (fun v => b (∑ i ∈ s.near, inverted (p i - s.center) (q i) v)) z
    simp_rw [map_sum]
    apply Harm.sum
    intro i hi
    apply inverted_harm
    rw [← dist_eq_norm,dist_comm]
    refine (mul_le_mul (h.inside i hi) hz (norm_nonneg _) (by positivity)).trans_lt ?_
    rw [show r / 2^g / 8 * (2^g/r) = 1/8 by field_simp]
    norm_num

/-- The output accuracy increases by an entire factor of `2^d` with each
additional empty octave. This compensates for both the propagation loss
and the allowed dependence of the initial test on the gap. -/
theorem approximate (h : s.Gap p r (g+14)) (hu : ‖u‖ = r)
    (small : Bound p q b (s.center+u) (r/64) e W)
    (hw : 0 ≤ W) (hd : 0 < d) (lo : r/2 ≤ ‖v‖) (hi : ‖v‖ ≤ 2*r) :
    |b (field p q (s.center+v) - ((s.series p q).trunc d).value v)| ≤
      (2:ℝ)^(e + 132*n*257*(g+14+1) + 3) * W / 2^((g+1)*d) := by
  have pos := h.pos
  let D := (2:ℝ)^(g+14)
  have size : (2:ℝ)^1 ≤ D := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_one] at size
  have dp : 0 < D := by linarith
  have outer : r/D ≤ D*r := by
    have a : r/D ≤ r := div_le_self pos.le (by linarith)
    exact a.trans (le_mul_of_one_le_left pos.le (by linarith))
  let B := (2:ℝ)^(e + 132*n*257*(g+14+1)) * W
  have at_edge (w : Space) (eq : ‖w‖ = D*r ∨ ‖w‖ = r/D) :
      |b ((s.series p q).value w)| ≤ B := by
    have a := small.spheres h.pos _ h.clear hu w eq
    have le : r/D ≤ ‖w‖ := eq.elim (fun e => e.symm ▸ outer) (fun e => e.ge)
    rw [h.value q le]
    exact a _ (by rw [dist_self]; positivity)
  have near : r/D ≤ ‖v‖ := (div_le_div_of_nonneg_left pos.le (by norm_num) size).trans lo
  have nv : 0 < ‖v‖ := (by positivity : 0 < r/2).trans_le lo
  rw [← h.value q near]
  let β := 1 / (2:ℝ)^(g+1)
  have bp : 0 < β := by unfold β; positivity
  have bp' : β ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have eq : β * D = 8192 := by
    unfold β D
    rw [pow_add (2:ℝ) g 14, pow_succ]
    field_simp
    ring
  have ox : 2048 * ‖v‖ / (D*r) ≤ β := by
    rw [div_le_iff₀ (by positivity),← mul_assoc,eq]
    linarith
  have ix : 2048 * ‖flip v‖ / (D/r) ≤ β := by
    rw [norm_flip,div_le_iff₀ (by positivity),← mul_div_assoc β D r,eq]
    field_simp
    linarith
  have first : 1 / (D/r) = r/D := by field_simp
  have est := Laurent.error_le (b := b) (B := B) (h.valid q (by omega))
    (fun z hz => at_edge z (.inl hz)) (fun z hz => at_edge z (.inr (hz.trans first)))
    (by unfold B; positivity) (norm_pos_iff.mp nv) bp' ox ix hd
  refine est.trans_eq ?_
  unfold β B
  rw [div_pow, one_pow, ← pow_mul, pow_add _ _ 3]
  ring

end Gap
end Block
end
end Max.Hypotheses.PolyMax.Conditioned.Directional
