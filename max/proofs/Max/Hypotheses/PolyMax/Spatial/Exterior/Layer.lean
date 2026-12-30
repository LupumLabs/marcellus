import Max.Hypotheses.PolyMax.Spatial.Exterior.NullLayer

/-! # From null moments to spherical layer moments

Subtract an area density that reproduces all lower moments. Its pairing
with the top layer vanishes. The adjusted functional now annihilates
every null power, hence every polynomial through the target degree.
-/

namespace Max.Hypotheses.PolyMax.Spatial.Exterior

open Electrostatics SpherePolynomial Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Space} {w : ι → ℝ} {a : Space}
  {d k : ℕ} {f : Space → ℝ}

theorem sample (h : Rule p w a d) (hg : f ∈ extensions d) :
    ∑ i, w i * f (p i) = (∑ i, w i) * f a := by
  let e := (Fintype.equivFin ι).symm
  have rule : Rule (p ∘ e) (w ∘ e) a d := by
    intro z j hj
    simp only [Function.comp_apply]
    rw [e.sum_comp (fun i => (w i : ℂ) * z.coord (p i) ^ j),
      e.sum_comp (fun i => (w i : ℂ))]
    exact h z j hj
  have eq := hg.2 _ _ _ _ rule
  simp only [Function.comp_apply] at eq
  rw [e.sum_comp (fun i => w i * f (p i)), e.sum_comp w] at eq
  exact eq

private theorem null_zero (unit : ∀ i, ‖p i‖ = 1)
    (lower : ∀ g ∈ space Space k, ∑ i, w i * g (p i) = 0)
    (top : ∀ z : NullDirection, ∑ i, (w i : ℂ) * z.coord (p i) ^ (k+1) = 0)
    (hf : f ∈ space Space (k+1)) : ∑ i, w i * f (p i) = 0 := by
  have mass : ∑ i, w i = 0 := by simpa using lower _ (const_mem 1)
  have h : Rule p w 0 (k+1) := by
    intro z j hj
    rw [← Complex.ofReal_sum, mass, Complex.ofReal_zero, zero_mul]
    rcases Nat.eq_zero_or_pos j with rfl | pos
    · simp [← Complex.ofReal_sum, mass]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rcases eq_or_lt_of_le hj with e | lt
    · rw [e, top]
    obtain ⟨re, im⟩ := null_layer z m
    apply Complex.ext
    · simpa [Complex.re_sum] using lower _ (mono (by omega : m+1 ≤ k) re.1)
    · simpa [Complex.im_sum] using lower _ (mono (by omega : m+1 ≤ k) im.1)
  obtain ⟨g, hg, trace⟩ := exists_extension hf
  simpa only [trace _ (unit _), mass, zero_mul] using sample h hg

private theorem layer_zero (unit : ∀ i, ‖p i‖ = 1)
    (top : ∀ z : NullDirection, ∑ i, (w i : ℂ) * z.coord (p i) ^ (k+1) = 0)
    (hf : Band.Layer k f) : ∑ i, w i * f (p i) = 0 := by
  obtain ⟨g, hg, rep⟩ := Band.density (w := w) (L := k) (D := k) dimension unit
    (fun _ a b => False.elim (by omega))
  obtain ⟨n, _, q, _, hq, _, _, v, _, _, rule⟩ :=
    exists_area_quadrature (EuclideanSpace.basisFun (Fin 3) ℝ) 0 ((k+1)+k)
  let u := Sum.elim p q
  let c := Sum.elim w (fun i => -(v i * g (q i)))
  have eq (b) (hb : b ∈ space Space (k+1)) : ∑ i, c i * b (u i) =
      ∑ i, w i * b (p i) - Band.pair b g := by
    have pair : (∑ i, v i * (b (q i) * g (q i))) = Band.pair b g := rule _ (mul_mem hb hg)
    rw [Fintype.sum_sum_type, ← pair, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    simp only [c, u, Sum.elim_inr]
    ring
  have vanish (b) (hb : Band.Layer k b) (zero : ∑ i, w i * b (p i) = 0) :
      ∑ i, c i * b (u i) = 0 := by rw [eq b hb.1, hb.2 g hg, zero, sub_zero]
  have test (z : NullDirection) : ∑ i, (c i : ℂ) * z.coord (u i) ^ (k+1) = 0 := by
    obtain ⟨re, im⟩ := null_layer z k
    apply Complex.ext
    · simpa [Complex.re_sum] using vanish _ re (by
        simpa [Complex.re_sum] using congrArg Complex.re (top z))
    · simpa [Complex.im_sum] using vanish _ im (by
        simpa [Complex.im_sum] using congrArg Complex.im (top z))
  have eu (i) : ‖u i‖ = 1 := by cases i with
    | inl j => exact unit j
    | inr j => exact hq j
  have val := null_zero eu (fun b hb => by
    rw [eq b (mono (Nat.le_succ _) hb), rep b hb, sub_self]) test hf.1
  rwa [eq _ hf.1, hf.2 g hg, sub_zero] at val

theorem layer (unit : ∀ i, ‖p i‖ = 1) {r : ℝ} (ha : ‖a‖ = 1)
    (h : Rule p w (r • a) d) (hk : k < d) (hf : Band.Layer k f) :
    ∑ i, w i * f (p i) = (∑ i, w i) * r ^ (k+1) * f a := by
  let u (i : Option ι) := i.elim a p
  let c (i : Option ι) := i.elim (-((∑ l, w l) * r ^ (k+1))) w
  have eu (i) : ‖u i‖ = 1 := by cases i with
    | none => exact ha
    | some j => exact unit j
  have top (z : NullDirection) : ∑ i, (c i : ℂ) * z.coord (u i) ^ (k+1) = 0 := by
    rw [Fintype.sum_option]
    change ((-((∑ l, w l) * r ^ (k+1)) : ℝ) : ℂ) * z.coord a ^ (k+1) +
      (∑ i, (w i : ℂ) * z.coord (p i) ^ (k+1)) = 0
    rw [h z (k+1) hk, map_smul, Complex.real_smul, mul_pow]
    push_cast
    ring
  have val := layer_zero eu top hf
  rw [Fintype.sum_option] at val
  change -((∑ l, w l) * r ^ (k+1)) * f a + (∑ i, w i * f (p i)) = 0 at val
  linarith

end
end Max.Hypotheses.PolyMax.Spatial.Exterior
