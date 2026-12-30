import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependExact

/-! # Integer scaling of a finite rational round pair

Scale positions and distances by a common positive integer D, strengths
by D³. This multiplies gradients by D and leaves every Hessian unchanged.
The angle condition is homogeneous. All signs of charges are preserved.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependScale

open Jet Exclusion ConverseSigned DependGrid DependExact Set

set_option autoImplicit false
noncomputable section

/-- Real numbers in the image of the integers. -/
def Z : Subring ℝ := (Int.castRingHom ℝ).range

theorem int_iff (r : ℝ) : r ∈ Z ↔ ∃ z : ℤ, (z : ℝ) = r := Iff.rfl

theorem nat_mem (m : ℕ) : (m : ℝ) ∈ Z := (int_iff _).mpr ⟨m,by simp⟩

theorem clears {x : ℝ} (h : x ∈ K) : ∃ m : ℕ, 0 < m ∧ (m : ℝ) * x ∈ Z := by
  obtain ⟨r, rfl⟩ := (DependGrid.mem_iff _).mp h
  refine ⟨r.den, r.den_pos, (int_iff _).mpr ⟨r.num, ?_⟩⟩
  have nz : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
  rw [Rat.cast_def, mul_div_cancel₀ _ nz]

/-- A single denominator works for all real numbers in a finite rational family. -/
theorem clear_family {s : Set ℝ} (fin : s.Finite) (h : ∀ z ∈ s, z ∈ K) :
    ∃ m : ℕ, 0 < m ∧ ∀ z ∈ s, (m : ℝ) * z ∈ Z := by
  induction s, fin using Set.Finite.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert x s _ _ ih =>
    obtain ⟨a, ha, ea⟩ := clears (h x (mem_insert _ _))
    obtain ⟨b, hb, eb⟩ := ih (fun z hz => h z (mem_insert_of_mem _ hz))
    refine ⟨a * b, mul_pos ha hb, fun z hz => ?_⟩
    rw [Nat.cast_mul]
    rcases hz with rfl | hz
    · rw [mul_comm (a : ℝ), mul_assoc]
      exact Z.mul_mem (nat_mem _) ea
    rw [mul_assoc]
    exact Z.mul_mem (nat_mem _) (eb _ hz)

variable {n : ℕ} {a b x y : V} {p : Fin n → V} {q : Fin n → ℝ} {d : ℝ}

def Integral (x : V) : Prop := x.1 ∈ Z ∧ x.2 ∈ Z

def GoodInt (x y z : V) : Prop := Integral z ∧ radius (z - x) ∈ Z ∧ radius (z - y) ∈ Z

/-- Include both coordinates of every point, all source strengths and both
source distances at each label. There is no condition on the distance |x−y|. -/
theorem common (hx : Grid x) (hy : Grid y) (h : ∀ i, Good x y (p i) ∧ q i ∈ K) :
    ∃ d : ℝ, 0 < d ∧ Integral (d • x) ∧ Integral (d • y) ∧
      ∀ i, GoodInt (d • x) (d • y) (d • p i) ∧ d ^ 3 * q i ∈ Z := by
  let t : (Fin 4 ⊕ (Fin n × Fin 5)) → ℝ :=
    Sum.elim ![x.1, x.2, y.1, y.2]
      (fun z => ![(p z.1).1, (p z.1).2, radius (p z.1 - x), radius (p z.1 - y), q z.1] z.2)
  have rat : ∀ z ∈ range t, z ∈ K := by
    rintro _ ⟨j, rfl⟩
    rcases j with i | ⟨i,j⟩
    · fin_cases i
      exacts [hx.1,hx.2,hy.1,hy.2]
    obtain ⟨⟨hz,fx,fy⟩,fq⟩ := h i
    fin_cases j
    exacts [hz.1,hz.2,fx,fy,fq]
  obtain ⟨m, pos, eq⟩ := clear_family (finite_range t) rat
  have c (i) := eq _ (mem_range_self (f := t) i)
  have hd : 0 < (m : ℝ) := by exact_mod_cast pos
  refine ⟨m,hd,⟨c (.inl 0),c (.inl 1)⟩,⟨c (.inl 2),c (.inl 3)⟩,fun i => ?_⟩
  refine ⟨⟨⟨c (.inr (i,0)),c (.inr (i,1))⟩,?_,?_⟩,?_⟩
  · rw [← smul_sub, radius_smul hd.le]
    exact c (.inr (i,2))
  · rw [← smul_sub, radius_smul hd.le]
    exact c (.inr (i,3))
  rw [pow_succ, mul_assoc]
  exact Z.mul_mem (Z.pow_mem (nat_mem _) 2) (c (.inr (i,4)))

/-- Gradient scaling, with the S coordinates fixed. -/
def stretch (d : ℝ) : Jet.One →ₗ[ℝ] Jet.One where
  toFun J := (d • J.1, J.2)
  map_add' x y := by simp [smul_add]
  map_smul' c x := by simp [smul_comm d c]

theorem atom_scale (hd : 0 < d) (z : V) (s : ℝ) :
    (d ^ 3 * s) • atom (d • z) = stretch d (s • atom z) := by
  simp only [stretch, LinearMap.coe_mk, AddHom.coe_mk, atom, radius_smul hd.le, outer_smul,
    Prod.smul_mk, smul_smul, mul_pow, div_mul_eq_mul_div]
  congr 2 <;> field_simp

theorem round_scale (hd : 0 < d) (h : load p x q = roundJet) :
    load (fun i => d • p i) (d • x) (fun i => d ^ 3 * q i) = roundJet := by
  have eq := congrArg (stretch d) h
  change stretch d (∑ i, q i • atom (p i - x)) = _ at eq
  change ∑ i, (d ^ 3 * q i) • atom (d • p i - d • x) = _
  simp only [← smul_sub, atom_scale hd]
  rw [← map_sum, eq]
  simp [stretch, roundJet]

theorem side_scale (hd : 0 < d) (h : Opposite a b x y) :
    Opposite (d • a) (d • b) (d • x) (d • y) := by
  obtain ⟨e,perp,up,dn⟩ := h
  have eq (z : V) : dot e (d • z - d • a) = d * dot e (z - a) := by
    simp [dot]
    ring
  exact ⟨e,by rw [eq,perp,mul_zero],by rw [eq]; exact mul_pos hd up,
    by rw [eq]; exact mul_neg_of_pos_of_neg hd dn⟩

theorem signed_scale (hd : 0 < d) (h : Signed a b x y p q) :
    Signed (d • a) (d • b) (d • x) (d • y) (fun i => d • p i)
      (fun i => d ^ 3 * q i) := by
  have inj := smul_right_injective V hd.ne'
  refine ⟨inj.comp h.inj,fun i => inj.ne (h.avoid₁ i),fun i => inj.ne (h.avoid₂ i),?_,?_⟩
  · intro i hi
    exact mul_neg_of_pos_of_neg (pow_pos hd _)
      (h.negative i (hi.imp (fun e => inj e) (fun e => inj e)))
  intro i ia ib
  exact mul_pos (pow_pos hd _) (h.positive i
    (fun h => ia (congrArg _ h)) (fun h => ib (congrArg _ h)))

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependScale
