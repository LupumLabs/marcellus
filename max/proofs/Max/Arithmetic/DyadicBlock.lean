import Max.Arithmetic.DyadicFrontierPolynomial
import Max.Arithmetic.DyadicLinearCoset
import Max.Arithmetic.DyadicProjective
import Max.Arithmetic.DyadicProjectiveCoset
import Max.Arithmetic.DyadicProjectiveRange
import Max.Arithmetic.DyadicThreeNodes

/-!. Move between evaluation domains one column at a time, keeping
the slope and perturbation fixed across the entire determinant. -/

namespace Max.Arithmetic.DyadicBlock

open DyadicExchange DyadicEvaluation DyadicFrontier Matrix

set_option autoImplicit false

abbrev Index (n : ℕ) := Fin n × Fin 3

def Bound (n : ℕ) (f : ℕ → ℕ → ℤ) (k : ℕ) : Prop :=
  ∀ x z : Index n → ℕ, (2 : ℤ) ^ k ∣
    (Matrix.of fun i j : Index n => (x j : ℤ) ^ i.1.val * (f (x j) (z j)) ^ i.2.val).det

def unit (g U : ℤ) (x z : ℕ) : ℤ := g ^ x * U ^ z

variable {n s R k V : ℕ} {g U : ℤ} {f w : ℕ → ℕ → ℤ}

private lemma change_ordinate {x y v : Index n → ℤ}
    (h : ∀ i, y i ≡ v i [ZMOD 2 ^ k]) :
    (2 : ℤ) ^ k ∣ (DyadicProjective.matrix x y).det ↔
    (2 : ℤ) ^ k ∣ (DyadicProjective.matrix x v).det := by
  apply Int.ModEq.dvd_iff
  apply DyadicProjective.det_congr
  intro i j
  exact (Int.ModEq.refl (x j ^ i.1.val)).mul ((h j).pow i.2.val)

private lemma transport
    (rep : ∀ x z, ∃ t, f x z ≡ w x t [ZMOD 2 ^ k]) (hw : Bound n w k) :
    Bound n f k := by
  intro x z
  choose t ht using fun i => rep (x i) (z i)
  exact (change_ordinate (x := fun i => x i) ht).mpr (hw x t)

/-- Only equality of the attainable residue sets at the requested depth is needed. -/
theorem congr (same : ∀ x q, (∃ z, q ≡ f x z [ZMOD 2 ^ k]) ↔
    ∃ z, q ≡ w x z [ZMOD 2 ^ k]) : Bound n f k ↔ Bound n w k :=
  ⟨transport (fun x z => (same x _).mpr ⟨z, .refl _⟩),
    transport (fun x z => (same x _).mp ⟨z, .refl _⟩)⟩

theorem linear (hs : 2 ≤ s) (hr : 1 ≤ R) (hl : R ≤ s)
    (hg : depth (g - 1) = s) (hu : depth (U - 1) = ((s + R : ℕ) : ℕ∞)) :
    Bound n (unit g U) k ↔
      Bound n (fun x z => 1 + (g - 1) * ((x : ℤ) + 2 ^ R * z)) k :=
  congr fun x => DyadicLinearCoset.coset hs hr hl hg hu x k

/-- At full absorption the shifted and unshifted natural progression
have the same residues. The shift lets both cases share one formula. -/
theorem absorbed (hv : 2 ≤ V) (hg : g ≡ 1 [ZMOD 2 ^ V]) (hu : depth (U - 1) = V) :
    Bound n (unit g U) k ↔
      Bound n (fun x z => 1 + 2 ^ V * ((x : ℤ) + 2 ^ 0 * z)) k := by
  apply congr
  intro x q
  unfold unit
  rw [DyadicLinearCoset.absorbed hv hg hu]
  simp only [pow_zero, one_mul]
  constructor
  · rintro ⟨z, hz⟩
    let t := z + x * 2 ^ k - x
    have h : x + t = z + x * 2 ^ k := by
      have : x ≤ x * 2 ^ k := Nat.le_mul_of_pos_right _ (by positivity)
      unfold t
      omega
    refine ⟨t, hz.trans ?_⟩
    rw [← Nat.cast_add, h, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Int.modEq_iff_dvd]
    exact ⟨2 ^ V * x, by ring⟩
  · rintro ⟨t, ht⟩
    exact ⟨x + t, by rwa [Nat.cast_add]⟩


private def order : Fin 3 ≃ Index 1 :=
  ⟨fun i => (0, i), Prod.snd, fun _ => rfl, fun _ => Prod.ext (Subsingleton.elim _ _) rfl⟩

private lemma one_iff :
    Bound 1 (unit g U) k ↔
      ∀ p : DyadicThreeNodes.Tuple, (k : ℕ∞) ≤ depth (sample g U DyadicThreeNodes.nodes p).det := by
  let M := fun x z : Index 1 → ℕ => Matrix.of fun i j : Index 1 =>
    (x j : ℤ) ^ i.1.val * unit g U (x j) (z j) ^ i.2.val
  have eq (x z : Index 1 → ℕ) (y : Fin 3 → ℕ) :
      (M x z).det = (sample g U DyadicThreeNodes.nodes fun i => (x (order i), y i, z (order i))).det := by
    rw [← det_submatrix_equiv_self order]
    rfl
  simp only [depth_eq, ← pow_dvd_iff_le_emultiplicity]
  constructor
  · intro h p
    let x := fun i : Index 1 => (p i.2).1
    let z := fun i : Index 1 => (p i.2).2.2
    have d : (2 : ℤ) ^ k ∣ (M x z).det := h x z
    rw [eq x z (fun i => (p i).2.1)] at d
    exact d
  · intro h x z
    change (2 : ℤ) ^ k ∣ (M x z).det
    rw [eq x z (fun _ => 0)]
    exact h _

theorem one (hs : 2 ≤ s) (hg : g ≡ 1 [ZMOD 2 ^ s]) (hu : U ≡ 1 [ZMOD 2 ^ s])
    (hit : depth (g - 1) = s ∨ depth (U - 1) = s) :
    Bound 1 (unit g U) k ↔ k ≤ 3 * s + 1 := by
  obtain ⟨low, p, _, he⟩ := DyadicThreeNodes.sharp hs hg hu hit
  rw [one_iff, ← ENat.coe_le_coe]
  exact ⟨fun h => (h p).trans_eq he, fun h t => h.trans (low t)⟩


private lemma principal {a : ℤ} (hd : depth (a - 1) = s) : a ≡ 1 [ZMOD 2 ^ s] := by
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd, pow_dvd_iff_le_emultiplicity, ← depth_eq, hd]

/-- A single projective substitution works for all polynomial degrees in the
block. Match both the ordinate class and the requested determinant precision. -/
theorem projective (hs : 2 ≤ s) (hr : 1 ≤ R) (hl : R < 2 * s)
    (hg : depth (g - 1) = s) (hu : depth (U - 1) = ((s + R : ℕ) : ℕ∞)) :
    Bound n (unit g U) k ↔
      Bound n (fun t z => 1 + (g - 1) * ((t : ℤ) + 2 ^ R * z)) k := by
  let d := (g - 1) / 2
  have h4 : (4 : ℤ) ∣ g - 1 :=
    (pow_dvd_pow (2 : ℤ) hs).trans (Int.modEq_iff_dvd.mp (principal hg).symm)
  have he : Even d := by rw [even_iff_two_dvd]; unfold d; omega
  have ha : Odd (1 - d) := odd_one.sub_even he
  have hb : Even (-d) := he.neg
  let w := fun (t z : ℕ) => 1 + (g - 1) * ((t : ℤ) + 2 ^ R * z)
  have pair (x t : Index n → ℕ)
      (rel : ∀ i, (1 + -d * x i) * t i ≡ (1 - d) * x i [ZMOD 2 ^ max R k]) :
      (∀ z : Index n → ℕ, (2 : ℤ) ^ k ∣ (DyadicProjective.matrix
        (fun i => x i) (fun i => unit g U (x i) (z i))).det) ↔
      (∀ z : Index n → ℕ, (2 : ℤ) ^ k ∣ (DyadicProjective.matrix
        (fun i => t i) (fun i => w (t i) (z i))).det) := by
    have key (i : Index n) (q : ℤ) :
        (∃ z, q ≡ unit g U (x i) z [ZMOD 2 ^ k]) ↔ ∃ z, q ≡ w (t i) z [ZMOD 2 ^ k] := by
      have e := (rel i).of_dvd (pow_dvd_pow (2 : ℤ) (le_max_left R k))
      simp only [neg_mul, ← sub_eq_add_neg] at e
      exact DyadicProjective.coset hs hr (by omega) hg hu _ _ k e q
    have inv (y : Index n → ℤ) := DyadicProjective.invariant ha hb
      (x := fun i => (x i : ℤ)) (t := fun i => (t i : ℤ)) (y := y) (k := k)
      (fun i => (rel i).of_dvd (pow_dvd_pow _ (le_max_right R k)))
    constructor
    · intro h z
      choose v hv using fun i => (key i (w (t i) (z i))).mpr ⟨z i, .refl _⟩
      exact (inv _).mp ((change_ordinate hv).mpr (h v))
    · intro h z
      choose v hv using fun i => (key i (unit g U (x i) (z i))).mp ⟨z i, .refl _⟩
      exact (inv _).mpr ((change_ordinate hv).mpr (h v))
  constructor
  · intro h t
    choose x ex using fun i => DyadicProjective.backward ha hb (t i) (max R k)
    exact (pair x t ex).mp (h x)
  · intro h x
    choose t et using fun i => DyadicProjective.forward hb (x i) (max R k) (1 - d)
    exact (pair x t et).mpr (h t)

/-- The gain applies to the whole ideal, including repeated columns.
Only the valuations of the two principal units enter the threshold. -/
theorem unabsorbed_iff (hn : 1 ≤ n) (hs : 2 ≤ s) (hr : 1 ≤ R) (hl : R < 2 * s)
    (hg : depth (g - 1) = s) (hu : depth (U - 1) = ((s + R : ℕ) : ℕ∞)) (k : ℕ) :
    Bound n (unit g U) k ↔ k + gain n R ≤ constantDepth n (s + R) := by
  rcases hn.eq_or_lt with rfl | more
  · rw [one hs (principal hg) ((principal hu).of_dvd (pow_dvd_pow _ (by omega))) (.inl hg)]
    simp [gain, show R ≠ 0 by omega, constantDepth, factorialSum]
    omega
  · rw [projective hs hr hl hg hu]
    exact affine_iff (R := R) more ((depth_eq _).symm.trans hg) k

theorem absorbed_iff (hn : 1 ≤ n) (hv : 2 ≤ V) (hg : g ≡ 1 [ZMOD 2 ^ V])
    (hu : depth (U - 1) = V) (k : ℕ) :
    Bound n (unit g U) k ↔ k ≤ constantDepth n V := by
  rcases hn.eq_or_lt with rfl | more
  · rw [one hv hg (principal hu) (.inr hu)]
    simp [constantDepth, factorialSum]
  · rw [absorbed hv hg hu]
    have hp : emultiplicity (2 : ℤ) (2 ^ V) = (V : ℕ∞) := by
      rw [← depth_eq]
      exact (depth_iff _ _).mpr ⟨1, odd_one, (mul_one _).symm⟩
    simpa only [gain, ↓reduceIte, Nat.add_zero, Bound] using affine_iff (R := 0) more hp k

/-- `s = V` denotes all absorbed slopes. -/
def Class (V s : ℕ) (g : ℤ) : Prop :=
  s ≤ V ∧ if s = V then g ≡ 1 [ZMOD 2 ^ V] else depth (g - 1) = s

theorem threshold (hn : 1 ≤ n) (hs : 2 ≤ s) (hl : V < 3 * s)
    (hg : Class V s g) (hu : depth (U - 1) = V) (k : ℕ) :
    Bound n (unit g U) k ↔ k + gain n (V - s) ≤ constantDepth n V := by
  obtain ⟨le, h⟩ := hg
  split at h
  · rename_i he
    subst V
    simpa only [Nat.sub_self, gain, ↓reduceIte, Nat.add_zero] using absorbed_iff hn hs h hu k
  · obtain ⟨R, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.add_sub_cancel_left]
    exact unabsorbed_iff hn hs (by omega) (by omega) h hu k

/-- All deeper classes inherit a universal bound from the shallowest one.
This comparison does not assert inclusion of their evaluation lattices. -/
theorem deeper {s' : ℕ} {g' U' : ℤ} (hn : 1 ≤ n) (hs : 2 ≤ s) (hl : V < 3 * s)
    (hle : s ≤ s') (hg : Class V s g) (hg' : Class V s' g')
    (hu : depth (U - 1) = V) (hu' : depth (U' - 1) = V)
    (h : Bound n (unit g U) k) : Bound n (unit g' U') k := by
  rw [threshold hn (hs.trans hle) (by omega) hg' hu']
  rw [threshold hn hs hl hg hu] at h
  exact (Nat.add_le_add_left (gain_mono n (Nat.sub_le_sub_left hle V)) _).trans h

end Max.Arithmetic.DyadicBlock
