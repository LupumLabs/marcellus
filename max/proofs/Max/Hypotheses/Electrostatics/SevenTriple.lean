import Max.Hypotheses.Electrostatics.SevenBoundary
import Max.Hypotheses.Electrostatics.SevenSystem
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Applying triple rigidity to projective solution sequences

At three concurrent distinct coordinate lines, complete the two coordinate
directions to a basis with the limiting vector of cubes. Normalize the last
basis coefficient to one, then apply the local complex rigidity theorem.
-/

namespace Max.Hypotheses.Electrostatics.SevenSystem

open Filter Topology

set_option autoImplicit false

noncomputable section

variable {ι : Type*} [Fintype ι] {W : Submodule ℂ (ι → ℂ)} {a s : ι → ℂ}
  {t : ℕ → ι → ℂ} {i j k : ι}

private theorem split_sum [DecidableEq ι] (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (f : ι → ℂ) :
    ∑ l, f l = f i + f j + f k + ∑ l : {l // l ≠ i ∧ l ≠ j ∧ l ≠ k}, f l := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (show j ∈ Finset.univ.erase i by simp [hij.symm]),
    ← Finset.add_sum_erase _ _ (show k ∈ (Finset.univ.erase i).erase j by
      simp [hik.symm, hjk.symm]),
    ← Finset.sum_subtype (((Finset.univ.erase i).erase j).erase k)
      (p := fun l => l ≠ i ∧ l ≠ j ∧ l ≠ k) (by simp only [Finset.mem_erase, Finset.mem_univ]; tauto)]
  ring

omit [Fintype ι] in
private theorem expand_basis (u v : ι → ℂ) (hu : u ∈ W) (hv : v ∈ W)
    (hui : u i = 1) (huj : u j = 0) (hvi : v i = 0) (hvj : v j = 1)
    (dim : Module.finrank ℂ W = 3) (mem : cube s ∈ W)
    (si : s i = 0) (sj : s j = 0) {m : ι} (sm : s m ≠ 0)
    (w : ι → ℂ) (hw : w ∈ W) :
    ∃ c : ℂ, w = w i • u + w j • v + c • cube s := by
  let b : Fin 3 → W := ![⟨u, hu⟩, ⟨v, hv⟩, ⟨cube s, mem⟩]
  have apply (r : Fin 3 → ℂ) (l : ι) :
      (∑ d, r d • b d : W).val l =
        r 0 * u l + r 1 * v l + r 2 * s l ^ 3 := by
    rw [Fin.sum_univ_three]
    rfl
  have ind : LinearIndependent ℂ b := by
    apply Fintype.linearIndependent_iff.mpr
    intro r he d
    have hz (l : ι) := (apply r l).symm.trans
      (congrArg (fun w : W => w.val l) he)
    have h₀ : r 0 = 0 := by simpa [hui, hvi, si] using hz i
    have h₁ : r 1 = 0 := by simpa [huj, hvj, sj] using hz j
    have h₂ : r 2 = 0 := by simpa [h₀, h₁, sm] using hz m
    fin_cases d <;> assumption
  have top := ind.span_eq_top_of_card_eq_finrank (by rw [dim, Fintype.card_fin])
  have hmem : (⟨w, hw⟩ : W) ∈ Submodule.span ℂ (Set.range b) := by rw [top]; trivial
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  have eq (l : ι) : w l = r 0 * u l + r 1 * v l + r 2 * s l ^ 3 :=
    (congrArg (fun w : W => w.val l) hr.symm).trans (apply r l)
  have wi : w i = r 0 := by simpa [hui, hvi, si] using eq i
  have wj : w j = r 1 := by simpa [huj, hvj, sj] using eq j
  exact ⟨r 2, by rw [wi, wj]; exact funext eq⟩

private theorem patch (u v : ι → ℂ) (hu : u ∈ W) (hv : v ∈ W)
    (hui : u i = 1) (huj : u j = 0) (hvi : v i = 0) (hvj : v j = 1)
    (dim : Module.finrank ℂ W = 3) (mem : cube s ∈ W)
    (si : s i = 0) (sj : s j = 0) (hs : s ≠ 0)
    (ht : ∀ n, Solution W a (t n)) (lim : Tendsto t atTop (𝓝 s)) :
    ∃ d : ℕ → ℂ, Tendsto d atTop (𝓝 1) ∧
      ∀ n l, t n l ^ 3 = t n i ^ 3 * u l + t n j ^ 3 * v l + d n ^ 3 * s l ^ 3 := by
  obtain ⟨m, hm⟩ : ∃ m, s m ≠ 0 := by
    by_contra! h
    exact hs (funext h)
  choose c hc using fun n => expand_basis u v hu hv hui huj hvi hvj dim mem si sj hm _ (ht n).mem
  have he (n : ℕ) (l : ι) :
      t n l ^ 3 = t n i ^ 3 * u l + t n j ^ 3 * v l + c n * s l ^ 3 :=
    congrFun (hc n) l
  have hl := tendsto_pi_nhds.mp lim
  have hlim : Tendsto c atTop (𝓝 1) := by
    have h := (((hl m).pow 3).sub
      ((((hl i).pow 3).mul_const (u m)).add (((hl j).pow 3).mul_const (v m)))).div_const
      (s m ^ 3)
    simp only [si, sj, zero_pow (by decide : 3 ≠ 0), zero_mul, add_zero, sub_zero,
      div_self (pow_ne_zero _ hm)] at h
    apply h.congr'
    exact Eventually.of_forall fun n =>
      (div_eq_iff (pow_ne_zero _ hm)).mpr (by linear_combination he n m)
  refine ⟨fun n => c n ^ ((1 : ℂ) / 3), ?_, ?_⟩
  · simpa using hlim.cpow (tendsto_const_nhds (x := (1 : ℂ) / 3)) Complex.one_mem_slitPlane
  · intro n l
    rw [← Complex.cpow_mul_nat]
    norm_num
    exact he n l

private theorem scale_solution {x : ι → ℂ} (hx : Solution W a x) {d : ℂ} (hd : d ≠ 0) :
    Solution W a (fun l => x l / d) := by
  refine ⟨fun l => div_ne_zero (hx.ne l) hd, ?_, ?_⟩
  · have he : cube (fun l => x l / d) = (d ^ 3)⁻¹ • cube x := by
      funext l
      simp [cube, mul_pow, div_eq_inv_mul]
    exact he.symm ▸ W.smul_mem _ hx.mem
  · intro w hw
    have he (l : ι) : a l * w l / (x l / d) ^ 2 = d ^ 2 * (a l * w l / x l ^ 2) := by
      rw [div_pow, div_div_eq_mul_div]
      ring
    simp only [he, ← Finset.mul_sum, hx.grad w hw, mul_zero]

private theorem euler {x : ι → ℂ} (hx : Solution W a x) : ∑ l, a l * x l = 0 := by
  have he (l : ι) : a l * cube x l / x l ^ 2 = a l * x l := by
    have hn := hx.ne l
    unfold cube
    field_simp
  simpa only [he] using hx.grad _ hx.mem

private theorem triple_in_patch (ha : ∀ l, a l ≠ 0)
    (ht : ∀ᶠ n in atTop, Solution W a (t n)) (lim : Tendsto t atTop (𝓝 s))
    (hz : ∀ l, s l = 0 ↔ l = i ∨ l = j ∨ l = k)
    (u v : ι → ℂ) (hu : u ∈ W) (hv : v ∈ W)
    (hui : u i = 1) (huj : u j = 0) (hvi : v i = 0) (hvj : v j = 1)
    (huk : u k ≠ 0) (hvk : v k ≠ 0)
    (eq : ∀ᶠ n in atTop, ∀ l,
      t n l ^ 3 = s l ^ 3 + u l * t n i ^ 3 + v l * t n j ^ 3) :
    ∃ r : ℂ, r ≠ 0 ∧ ∀ᶠ n in atTop, cube (t n) j = r * cube (t n) i := by
  classical
  have hij : i ≠ j := fun h => one_ne_zero (hui.symm.trans ((congrArg u h).trans huj))
  have hik : i ≠ k := fun h => hvk ((congrArg v h.symm).trans hvi)
  have hjk : j ≠ k := fun h => huk ((congrArg u h.symm).trans huj)
  let J := {l // l ≠ i ∧ l ≠ j ∧ l ≠ k}
  let V (n : ℕ) (l : J) := t n l
  let w (l : J) := s l
  have hw (l : J) : w l ≠ 0 := by
    intro h
    rcases (hz l).mp h with h' | h' | h'
    · exact l.property.1 h'
    · exact l.property.2.1 h'
    · exact l.property.2.2 h'
  have hl := tendsto_pi_nhds.mp lim
  have si := (hz i).mpr (Or.inl rfl)
  have sk := (hz k).mpr (Or.inr (Or.inr rfl))
  have hh : Tendsto (fun n => t n i) atTop (𝓝 0) := si ▸ hl i
  have hn := ht.mono fun _ h => h.ne i
  have hV (l : J) : Tendsto (fun n => V n l) atTop (𝓝 (w l)) := hl l
  refine SevenBoundary.triple_rigidity (y := fun n => t n j) (t := fun n => t n k)
    (fun l : J => a l) (fun l : J => u l) (fun l : J => v l)
    hh hn hw hV (ha i) (ha j) (ha k) huk hvk ?_ ?_ ?_ ?_ ?_
  · filter_upwards [eq] with n h
    simpa [sk] using h k
  · filter_upwards [eq] with n h
    exact fun l => h l
  · filter_upwards [ht] with n h
    exact (split_sum hij hik hjk _).symm.trans (euler h)
  · filter_upwards [ht] with n h
    have g := h.grad u hu
    rw [split_sum hij hik hjk, hui, huj, mul_one, mul_zero, zero_div, add_zero] at g
    exact g
  · filter_upwards [ht] with n h
    have g := h.grad v hv
    rw [split_sum hij hik hjk, hvi, hvj, mul_one, mul_zero, zero_div, zero_add] at g
    exact g

/-- If a solution sequence tends to a nonzero vector with exactly three
zero entries, and the corresponding three coordinate lines are pairwise
distinct in the projective plane, the projected tail lies on a line.
The two directions u and v witness independence in the chart. -/
theorem triple_line (ha : ∀ l, a l ≠ 0)
    (ht : ∀ n, Solution W a (t n)) (lim : Tendsto t atTop (𝓝 s)) (hs : s ≠ 0)
    (hz : ∀ l, s l = 0 ↔ l = i ∨ l = j ∨ l = k)
    (u v : ι → ℂ) (hu : u ∈ W) (hv : v ∈ W)
    (hui : u i = 1) (huj : u j = 0) (hvi : v i = 0) (hvj : v j = 1)
    (huk : u k ≠ 0) (hvk : v k ≠ 0) (dim : Module.finrank ℂ W = 3) (mem : cube s ∈ W) :
    ∃ r : ℂ, r ≠ 0 ∧ ∀ᶠ n in atTop, cube (t n) j = r * cube (t n) i := by
  have si := (hz i).mpr (Or.inl rfl)
  have sj := (hz j).mpr (Or.inr (Or.inl rfl))
  obtain ⟨d, hd, he⟩ := patch u v hu hv hui huj hvi hvj dim mem si sj hs ht lim
  let T (n : ℕ) (l : ι) := t n l / d n
  have hT : ∀ᶠ n in atTop, Solution W a (T n) :=
    (hd.eventually_ne one_ne_zero).mono fun n hn => scale_solution (ht n) hn
  have hlim : Tendsto T atTop (𝓝 s) := by
    apply tendsto_pi_nhds.mpr
    intro l
    have hx := (tendsto_pi_nhds.mp lim l).div hd one_ne_zero
    rw [div_one] at hx
    exact hx
  have he' : ∀ᶠ n in atTop, ∀ l,
      T n l ^ 3 = s l ^ 3 + u l * T n i ^ 3 + v l * T n j ^ 3 := by
    filter_upwards [hd.eventually_ne one_ne_zero] with n hn
    intro l
    unfold T
    rw [div_pow, div_pow, div_pow]
    field_simp
    linear_combination he n l
  obtain ⟨r, hr, hh⟩ := triple_in_patch ha hT hlim hz u v hu hv hui huj hvi hvj huk hvk he'
  refine ⟨r, hr, ?_⟩
  filter_upwards [hh, hd.eventually_ne one_ne_zero] with n h hn
  unfold cube T at h
  rw [div_pow, div_pow, ← mul_div_assoc] at h
  exact (div_left_inj' (pow_ne_zero 3 hn)).mp h

end

end Max.Hypotheses.Electrostatics.SevenSystem
