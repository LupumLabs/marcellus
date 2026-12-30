import Max.Hypotheses.PolyMax.Annulus.Distance.Pole
import Max.Hypotheses.PolyMax.Annulus.Distance.Sparse

/-! # Qualitative general position and a geometric contact bound -/

namespace Max.Hypotheses.PolyMax.Annulus.Distance

open Filter Topology Finset
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {M : ℝ}

private theorem combination_bound {ι : Type} [Fintype ι] (v : ι → Ambient)
    (li : LinearIndependent ℂ v) : ∃ M : ℝ,
      ∀ c : ι → ℂ, ∀ i, ‖c i‖ ≤ M * ‖∑ j, c j • v j‖ := by
  let f := Fintype.linearCombination ℂ v
  have inject : Function.Injective f :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp li
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inject)
  let G := LinearMap.toContinuousLinearMap g
  refine ⟨‖G‖, fun c i => (norm_le_pi_norm c i).trans ?_⟩
  have step := G.le_opNorm (f c)
  have eq : G (f c) = c := DFunLike.congr_fun hg c
  rwa [eq, show f c = ∑ j, c j • v j from Fintype.linearCombination_apply ..] at step

/-- The existence of a margin is exactly the qualitative independence
condition, including the column at infinity. -/
theorem exists_margin_iff (p : Fin n → Space) :
    (∃ M : ℝ, 2 ≤ M ∧ Margin p M) ↔
    ∀ s : Finset (Option (Fin n)), s.card ≤ 4 →
      LinearIndependent ℂ (fun i : s => column p i) := by
  constructor
  · rintro ⟨M, _, margin⟩ s hs
    rw [Fintype.linearIndependent_iff]
    intro c h i
    let d (k : Option (Fin n)) := if hk : k ∈ s then c ⟨k,hk⟩ else 0
    have le := margin s hs d i i.property
    have eq : ∑ k ∈ s, d k • column p k = 0 := by
      rw [sum_subtype s (p := fun i => i ∈ s) (F := inferInstanceAs (Fintype ↥s))
        (fun _ => Iff.rfl)]
      simpa [d] using h
    rw [eq, norm_zero, mul_zero] at le
    simpa [d] using norm_le_zero_iff.mp le
  intro li
  let I := {s : Finset (Option (Fin n)) // s.card ≤ 4}
  choose C bound using fun i : I => combination_bound _ (li i.val i.property)
  obtain ⟨M, upper⟩ := Finite.exists_le C
  refine ⟨max 2 M, le_max_left .., ?_⟩
  intro s hs c i hi
  have v := bound ⟨s,hs⟩ (fun j => c j) ⟨i,hi⟩
  rw [sum_subtype s (p := fun i => i ∈ s) (F := inferInstanceAs (Fintype ↥s))
    (fun _ => Iff.rfl)]
  exact v.trans (mul_le_mul_of_nonneg_right ((upper _).trans (le_max_right ..)) (norm_nonneg _))

private theorem three_of_size {x : Fin 3 → ℂ} (hM : 2 ≤ M) (hn : (n:ℝ) ≤ M)
    (sites : ∀ i, ‖p i‖ ≤ M) (margin : Margin p M)
    (size : ‖lift x‖ ≤ M^10 * scale x) (s : Finset (Fin n))
    (tiny : ∀ k ∈ s, M^90 * ‖square x (p k)‖ ≤ scale x) : s.card ≤ 3 := by
  have mp : 0 < M := by linarith
  by_cases low : s.card ≤ 1
  · omega
  obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp (not_le.mp low)
  have sep := margin.separation ne
  have enough : ∃ j ∈ s, 1 ≤ 16 * M^2 * ‖x - coords (p j)‖ := by
    by_contra! h
    have u := mul_le_mul_of_nonneg_left
      (norm_sub_le_norm_sub_add_norm_sub (coords (p a)) x (coords (p b))) mp.le
    rw [norm_sub_rev (coords (p a)) x] at u
    have lb : 2 * M ≤ 16 * M^2 := by nlinarith
    linarith [h a ha, h b hb, mul_le_mul_of_nonneg_right lb (norm_nonneg (x - coords (p a))),
      mul_le_mul_of_nonneg_right lb (norm_nonneg (x - coords (p b)))]
  obtain ⟨j, hj, sepj⟩ := enough
  have ctx : Contact M x := ⟨size, polar_lower hM
    (real_clearance hM (sites j) sepj) (tiny j hj)⟩
  exact ctx.sparse hM hn (margin.marked j) hj tiny

/-- Relative to any comparison label, at most three lifted site
hyperplanes can be very close. No force equation is assumed here. -/
theorem three_near {x : Fin 3 → ℂ} (hM : 2 ≤ M) (hn : (n:ℝ) ≤ M)
    (sites : ∀ i, ‖p i‖ ≤ M) (margin : Margin p M) (i : Fin n)
    (s : Finset (Fin n)) (small : ∀ j ∈ s, M^100 * ‖square x (p j)‖ ≤ ‖square x (p i)‖) :
    s.card ≤ 3 := by
  have mp : 0 < M := by linarith
  by_cases low : s.card ≤ 1
  · omega
  obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0 < s.card)
  have c2 : 2 * ‖square x (p j)‖ ≤ ‖square x (p i)‖ := by
    have step : M ≤ M^100 := le_self_pow₀ (by linarith) (by decide)
    exact (mul_le_mul_of_nonneg_right (hM.trans step) (norm_nonneg _)).trans (small j hj)
  obtain ⟨size, bound⟩ := contact_scale hM (sites j) (sites i) c2
  have tiny (k : Fin n) (hk : k ∈ s) : M^90 * ‖square x (p k)‖ ≤ scale x := by
    apply le_of_mul_le_mul_left _ (show 0 < M^10 by positivity)
    rw [← mul_assoc, ← pow_add]
    exact (small k hk).trans (bound _ (sites i))
  exact three_of_size hM hn sites margin size s tiny

/-- Four general sites suffice to control the whole graph coordinate by
one bilinear squared distance, including along complex null directions. -/
theorem graph_bound {x : Fin 3 → ℂ} (hM : 2 ≤ M) (hn : (n:ℝ) ≤ M)
    (sites : ∀ i, ‖p i‖ ≤ M) (margin : Margin p M) (four : 4 ≤ n) :
    ∃ i, ‖lift x‖ ≤ M^100 * ‖square x (p i)‖ := by
  by_contra! small
  have mp : 0 < M := by linarith
  let i : Fin n := ⟨0,by omega⟩
  have two : 2 * ‖square x (p i)‖ ≤ ‖lift x‖ :=
    (mul_le_mul_of_nonneg_right (hM.trans (le_self_pow₀ (by linarith) (by decide)))
      (norm_nonneg _)).trans (small i).le
  have budget : 12 * M^2 * scale x ≤ M^10 * scale x := by
    rw [show M^10 = M^8 * M^2 from pow_add M 8 2]
    have pow : (2:ℝ)^8 ≤ M^8 := by gcongr
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (sq_nonneg _)) (scale_pos _).le
  have size : ‖lift x‖ ≤ M^10 * scale x := by
    have hu := scale_one x
    have su : scale x ≤ 12 * M^2 * scale x := le_mul_of_one_le_left (by linarith) (by nlinarith)
    have lo : ‖(lift x).2.2‖ ≤ ‖square x (p i)‖ + 6 * M^2 * scale x := by
      linarith [(abs_le.mp ((abs_norm_sub_norm_le ..).trans
        (square_change x (p i) hM (sites i)))).1]
    have last : ‖lift x‖ ≤ max (scale x) ‖(lift x).2.2‖ := by
      rw [Prod.norm_def,Prod.norm_def]
      change max ‖(1:ℂ)‖ (max ‖x‖ ‖(lift x).2.2‖) ≤ _
      rw [norm_one,← max_assoc]
      exact le_rfl
    rcases le_max_iff.mp last with h|h
    · exact h.trans (su.trans budget)
    linarith
  have tiny (k : Fin n) (_ : k ∈ univ) : M^90 * ‖square x (p k)‖ ≤ scale x := by
    apply le_of_mul_le_mul_left _ (show 0 < M^10 by positivity)
    rw [← mul_assoc,← pow_add]
    exact (small k).le.trans size
  have le := three_of_size hM hn sites margin size univ tiny
  rw [card_univ,Fintype.card_fin] at le
  omega

end
end Max.Hypotheses.PolyMax.Annulus.Distance
