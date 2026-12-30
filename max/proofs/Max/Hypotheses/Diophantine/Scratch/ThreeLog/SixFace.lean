import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixProjection

/-! # Projection along a line via two coordinate faces

If every face has a collision, first take a difference u on the face
with last coordinate zero. Choose i with uᵢ nonzero and take a second
difference v on the i-th face. The two projected differences are on the
same line. A minor then gives a relation of height at most q².
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixFace

open SixDegree SixProjection SixAdditive

set_option autoImplicit false
noncomputable section

variable {c u v : Quad} {q N d : ℕ} {i j : Fin 3}

theorem triple_eq {a b e : ℤ} (free : ¬ Short c N) (ne : i ≠ j)
    (ha : a.natAbs ≤ N) (hb : b.natAbs ≤ N) (he : e.natAbs ≤ N)
    (rel : a * c last + b * c i.castSucc + e * c j.castSucc = 0) :
    a = 0 ∧ e = 0 := by
  let p : Quad := Pi.single last a + Pi.single i.castSucc b + Pi.single j.castSucc e
  have h := Fin.castSucc_ne_last i
  have k := Fin.castSucc_ne_last j
  have l := (Fin.castSucc_injective _).ne ne
  have eq : p = 0 := by
    by_contra nz
    apply free
    refine ⟨p, nz, ?_, fun r => ?_⟩
    · simp only [Relation, p, Pi.add_apply, add_mul, Finset.sum_add_distrib, single_sum, rel]
    by_cases t : r = last
    · subst r
      simp only [p, Pi.add_apply, Pi.single_apply, if_true, if_neg h.symm, if_neg k.symm,
        add_zero, ha]
    by_cases z : r = i.castSucc
    · subst r
      simp only [p, Pi.add_apply, Pi.single_apply, if_neg t, if_true, if_neg l,
        zero_add, add_zero, hb]
    simp only [p, Pi.add_apply, Pi.single_apply, if_neg t, if_neg z, zero_add]
    split <;> simp [he]
  constructor
  · simpa only [p, Pi.add_apply, Pi.single_apply, if_true, if_neg h.symm, if_neg k.symm,
      add_zero, Pi.zero_apply] using congrFun eq last
  simpa only [p, Pi.add_apply, Pi.single_apply, if_true, if_neg k, if_neg l.symm,
    zero_add, Pi.zero_apply] using congrFun eq j.castSucc

theorem independent (pivot : c last ≠ 0) (free : ¬ Short c N) (le : q * q ≤ N)
    (hu : ∀ k, (u k).natAbs ≤ q) (hv : ∀ k, (v k).natAbs ≤ q)
    (uz : u last = 0) (un : u i.castSucc ≠ 0) (vz : v i.castSucc = 0)
    (dep : ∀ j, phi c (lift u) i * phi c (lift v) j = phi c (lift u) j * phi c (lift v) i) :
    v = 0 := by
  have both (j : Fin 3) (ne : i ≠ j) : v j.castSucc = 0 ∧ v last = 0 := by
    have rel : u i.castSucc * v j.castSucc * c last +
        u j.castSucc * v last * c i.castSucc +
        -(u i.castSucc * v last) * c j.castSucc = 0 := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      have e := dep j
      simp only [phi_apply, lift, uz, vz, Int.cast_zero, mul_zero, zero_div, sub_zero] at e
      have nz : (c last : ℚ) ≠ 0 := Int.cast_ne_zero.mpr pivot
      field_simp at e
      linear_combination e
    have small (a b) : (u a * v b).natAbs ≤ N := by
      rw [Int.natAbs_mul]
      exact (Nat.mul_le_mul (hu a) (hv b)).trans le
    obtain ⟨a, b⟩ := triple_eq free ne (small _ _) (small _ _) (by
      rw [Int.natAbs_neg]; exact small _ _) rel
    exact ⟨(mul_eq_zero.mp a).resolve_left un, (mul_eq_zero.mp (neg_eq_zero.mp b)).resolve_left un⟩
  obtain ⟨j, hj⟩ := exists_ne i
  apply funext
  refine Fin.lastCases (both j hj.symm).2 (fun k => ?_)
  rcases eq_or_ne i k with rfl | ne
  exacts [vz, (both k ne).1]

abbrev Face (q : ℕ) := Fin 3 → Fin q

def includeFace (hq : 0 < q) (k : Fin 4) (p : Face q) : Box q :=
  k.insertNth (α := fun _ => Fin q) ⟨0, hq⟩ p

theorem include_injective (hq : 0 < q) (k : Fin 4) :
    Function.Injective (includeFace hq k) := by
  intro a b eq
  funext i
  simpa only [includeFace, Fin.insertNth_apply_succAbove] using congrFun eq (k.succAbove i)

/-- Enough points in every quotient by one direction, with no need for
a lower bound on the area of a primitive two-dimensional lattice. -/
theorem spread (pivot : c last ≠ 0) (free : ¬ Short c N) (le : q * q ≤ N)
    (big : d < q ^ 3) : Spread (cube c q) d := by
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => by simp [h] at big
  have inj := injective pivot free ((Nat.le_mul_of_pos_right q hq).trans le)
  intro w
  by_contra bad
  have face (k : Fin 4) : ∃ u : Quad, u ≠ 0 ∧ (∀ j, (u j).natAbs ≤ q) ∧ u k = 0 ∧
      ∃ t : ℚ, phi c (lift u) = t • w := by
    let f (p : Face q) := phi c (cast (index (includeFace hq k p)))
    have fi : Function.Injective f := inj.comp (include_injective hq k)
    by_contra no
    apply bad
    refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    · rw [Finset.card_image_of_injective _ fi]
      simpa [Face] using big
    intro a ha b hb t eq
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
    by_contra ne
    apply no
    refine ⟨diff (includeFace hq k x) (includeFace hq k y), ?_, diff_small _ _, ?_, t, ?_⟩
    · exact fun h => ne (congrArg f (include_injective hq k (diff_eq h)))
    · simp only [diff, includeFace, Fin.insertNth_apply_same, sub_self]
    rw [diff_phi]
    exact eq
  obtain ⟨u, nz, hu, uz, t, h⟩ := face last
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, u i.castSucc ≠ 0 := by
    by_contra! z
    exact nz (funext (Fin.lastCases uz z))
  obtain ⟨v, nv, hv, vz, s, g⟩ := face i.castSucc
  apply nv
  apply independent pivot free le hu hv uz hi vz
  intro j
  rw [h, g]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixFace
