import Max.Hypotheses.PolyMax.Sheet.Selective.Interpolation

/-! # A signed rule on one rational arc

A nonconstant re-signing has nonzero transverse dipole. Its total
charge can simultaneously avoid an arbitrary finite list.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Selective

open Electrostatics Realization Modes Filter Topology Finset

set_option autoImplicit false
noncomputable section

variable {m D : ℕ} {b : ℝ} {j : Fin 3}

abbrev Label (m : ℕ) := Option (Fin m)

def amount {ι : Type*} [Fintype ι] (w : ι → ℝ) (s : ι → Bool) :=
  ∑ i, polarity (s i) * w i

private theorem polarity_injective : Function.Injective polarity := by
  rintro (_ | _) (_ | _) h <;> first | rfl | norm_num [polarity] at h

private theorem varies {t : Fin m → ℝ} (inj : Function.Injective t) (nz : ∀ i, t i ≠ 0)
    (D : ℕ) (f : ℝ → ℝ) (fne : ∀ i, f (t i) ≠ 0) (c : ℝ) (s : Label m → Bool) :
    ∀ᶠ u in cofinite,
      (∑ i, (polarity (s i) - polarity (s none)) * poleWeight D (nodes t u) i *
        f (nodes t u i)) = c → ∀ i, s i = s none := by
  by_cases same : ∀ i, s i = s none
  · exact Eventually.of_forall fun _ _ => same
  let v (i) := (polarity (s (some i)) - polarity (s none)) * (1 + (t i)^2)^D * f (t i)
  have nonzero : ∃ i, v i ≠ 0 := by
    obtain ⟨_ | i,h⟩ := not_forall.mp same
    · exact (h rfl).elim
    exact ⟨i,mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (polarity_injective.ne h))
      (by positivity)) (fne i)⟩
  filter_upwards [eventually_avoid inj nz nonzero c] with u avoid eq
  exfalso
  apply avoid
  rw [Fintype.sum_option, sub_self, zero_mul, zero_mul, zero_add] at eq
  rw [← eq]
  refine sum_congr rfl fun i _ => ?_
  simp only [poleWeight, v, show nodes t u (some i) = t i from rfl]
  ring

private theorem pole_coordinate {v : Label m → ℝ} (inj : Function.Injective v)
    (size : 2*D ≤ m) (pos : 1 ≤ D) (j k : Fin 3) :
    ∑ i, poleWeight D v i * point 1 j (v i) k = EuclideanSpace.single 1 (1 : ℝ) k := by
  have a : (fun _ : Space => (1 : ℝ)) ∈ SpherePolynomial.affine Space :=
    ⟨1,0,by simp⟩
  have h : (fun x : Space => x k) ∈ SpherePolynomial.affine Space :=
    ⟨0,(EuclideanSpace.proj k).toLinearMap,by simp⟩
  simpa using pole_moment inj size j a h 1 pos

private theorem pole_mass {v : Label m → ℝ} (inj : Function.Injective v)
    (size : 2*D ≤ m) : ∑ i, poleWeight D v i = 1 := by
  have a : (fun _ : Space => (1 : ℝ)) ∈ SpherePolynomial.affine Space :=
    ⟨1,0,by simp⟩
  simpa using pole_moment inj size 0 a a 0 (Nat.zero_le D)

/-- A quadrature formula for the common north pole. -/
structure Arc (D m : ℕ) (j : Fin 3) (b : ℝ) where
  p : Label m → Space
  w : Label m → ℝ
  inj : Function.Injective p
  unit : ∀ i, ‖p i‖ = 1
  flat : ∀ i, OnPlane 1 j (p i)
  pos : ∀ i, 0 < p i j
  cap : ∀ i, b < p i 1
  rational : ∀ i, ∃ v : Fin 3 → ℚ, ∀ k, (v k : ℝ) = p i k
  nonzero : ∀ i, w i ≠ 0
  mass : ∑ i, w i = 1
  axis : ∑ i, w i * p i 1 = 1
  moment : ∀ f ∈ SpherePolynomial.affine Space, ∀ g ∈ SpherePolynomial.affine Space,
    ∀ k ≤ D, ∑ i, w i * (f (p i)^(D-k) * g (p i)^k) =
      f (EuclideanSpace.single 1 1)^(D-k) * g (EuclideanSpace.single 1 1)^k
  transverse : ∀ s : Label m → Bool, (∑ i, polarity (s i) * w i * p i j) = 0 →
    ∀ i, s i = s none

private def parameter (i : ℕ) : ℚ := 1 / ((i : ℚ) + 1)

private theorem parameter_injective : Function.Injective (fun n => (parameter n : ℝ)) := by
  intro i j e
  simpa [parameter, one_div] using e

private theorem high (cap : b < 1) :
    ∀ᶠ i in atTop, b < point 1 j (parameter i) 1 := by
  have lim : Tendsto (fun n => (parameter n : ℝ)) atTop (𝓝 0) := by
    simpa [parameter] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have cont : ContinuousAt (fun u => point 1 j u 1) 0 := by
    by_cases h : (1 : Fin 3) = j <;> simp [point, h] <;> fun_prop (disch := positivity)
  exact (cont.tendsto.comp lim).eventually
    (lt_mem_nhds (by simpa [point] using cap : b < point 1 j 0 1))

private theorem rational (j : Fin 3) (t : ℚ) :
    ∃ v : Fin 3 → ℚ, ∀ k, (v k : ℝ) = point 1 j t k := by
  refine ⟨fun k => (1+t^2)⁻¹ * ((if k = 1 then 1-t^2 else 0) +
    (if k = j then 2*t else 0)), fun k => ?_⟩
  simp only [point, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  split_ifs <;> simp_all

theorem arc (ne : (1 : Fin 3) ≠ j) (size : 2*D ≤ m) (pos : 1 ≤ D)
    (cap : b < 1) {A : Set ℝ} (fin : A.Finite) :
    ∃ L : Arc D m j b, ∀ s : Label m → Bool, amount L.w s ∈ A → ∀ i, s i = s none := by
  letI := fin.fintype
  obtain ⟨M,hM⟩ := eventually_atTop.mp (high (j := j) cap)
  let t (i : Fin m) := (parameter (M+i.val) : ℝ)
  have inj : Function.Injective t :=
    fun _ _ h => Fin.ext (Nat.add_left_cancel (parameter_injective h))
  have pt (n : ℕ) : 0 < (parameter n : ℝ) := by simp [parameter]; positivity
  have nz (i : Fin m) : t i ≠ 0 := (pt _).ne'
  have side (u : ℝ) (h : 0 < u) : 0 < point 1 j u j := by
    simp [point, ne.symm]
    positivity
  have good (s : Label m → Bool) : ∀ᶠ u in cofinite,
      ((∑ i, polarity (s i) * poleWeight D (nodes t u) i * point 1 j (nodes t u i) j) = 0 →
        ∀ i, s i = s none) ∧
      (amount (poleWeight D (nodes t u)) s ∈ A → ∀ i, s i = s none) := by
    have first := varies inj nz D (fun u => point 1 j u j)
      (fun _ => (side _ (pt _)).ne') 0 s
    have second := eventually_all.mpr fun a : A => varies inj nz D (fun _ => 1)
      (fun _ => one_ne_zero) (a.val - polarity (s none)) s
    filter_upwards [first, second, (Set.finite_range t).eventually_cofinite_notMem]
      with u x y fresh
    have iv := nodes_injective inj fresh
    constructor
    · intro h
      apply x
      have hz : ∑ i, poleWeight D (nodes t u) i * point 1 j (nodes t u i) j = 0 := by
        simpa [ne.symm] using pole_coordinate iv size pos j j
      simp only [sub_mul, sum_sub_distrib, mul_assoc (polarity _), ← mul_sum, hz, mul_zero,
        sub_zero] at h ⊢
      exact h
    · intro h
      apply y ⟨_,h⟩
      simp only [mul_one, sub_mul, sum_sub_distrib, ← mul_sum, pole_mass iv size, amount]
  have lim : Tendsto (fun n => (parameter n : ℝ)) atTop cofinite :=
    by simpa [Nat.cofinite_eq_atTop] using parameter_injective.tendsto_cofinite
  obtain ⟨n,cap',fresh,h⟩ := ((high (j := j) cap).and (lim.eventually
    ((Set.finite_range t).eventually_cofinite_notMem.and (eventually_all.mpr good)))).exists
  let v := nodes t (parameter n)
  have iv : Function.Injective v := nodes_injective inj fresh
  have pv (i) : 0 < v i := by cases i <;> exact pt _
  refine ⟨⟨point 1 j ∘ v, poleWeight D v, (point_injective ne).comp iv, fun _ => unit ne _,
    fun _ => flat _ _ _, fun i => side _ (pv i), ?_, ?_, ?_, pole_mass iv size, ?_,
    fun _ hf _ hg => pole_moment iv size j hf hg, fun s => (h s).1⟩, fun s => (h s).2⟩
  · rintro (_ | i)
    · exact cap'
    · exact hM (M+i.val) (Nat.le_add_right _ _)
  · rintro (_ | i) <;> exact rational _ _
  · exact fun i => mul_ne_zero (basis_ne iv (fun k => (pv k).ne') i) (by positivity)
  · simpa using pole_coordinate iv size pos j 1

end
end Max.Hypotheses.PolyMax.Sheet.Selective
