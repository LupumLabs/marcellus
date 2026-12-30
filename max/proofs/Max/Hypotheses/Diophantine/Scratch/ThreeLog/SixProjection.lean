import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixRows

/-! # Rational shear of a four-dimensional integer cube

The last coordinate is the pivot. A collision in the projected cube
gives an orthogonal integer relation with coefficients bounded by the
side of the cube. A later step will use the weaker cubic height cutoff
to handle both kinds of projection at the same time.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixProjection

open SixDegree

set_option autoImplicit false
noncomputable section

abbrev Quad := Fin 4 → ℤ
abbrev Vector := Fin 4 → ℚ
abbrev Input := Fin 4 → ℕ
abbrev Box (q : ℕ) := Fin 4 → Fin q
abbrev last := Fin.last 3

def Relation (c a : Quad) : Prop := ∑ i, a i * c i = 0

def Short (c : Quad) (N : ℕ) : Prop :=
  ∃ a : Quad, a ≠ 0 ∧ Relation c a ∧ ∀ i, (a i).natAbs ≤ N

def lift (c : Quad) : Vector := fun i => c i

def phi (c : Quad) : Vector →ₗ[ℚ] Point where
  toFun v i := v i.castSucc - c i.castSucc * v last / c last
  map_add' v w := by ext i; simp; ring
  map_smul' r v := by ext i; simp; ring

def cast (v : Input) : Vector := fun i => v i

def index {q : ℕ} (x : Box q) : Input := fun i => (x i).val

def cube (c : Quad) (q : ℕ) : Finset Point :=
  Finset.univ.image (fun x : Box q => phi c (cast (index x)))

variable {c a : Quad} {N q : ℕ} {i j : Fin 4}

theorem phi_apply (c : Quad) (v : Vector) (i : Fin 3) :
    phi c v i = v i.castSucc - c i.castSucc * v last / c last := rfl

theorem phi_surjective (c : Quad) : Function.Surjective (phi c) := by
  intro x
  refine ⟨Fin.snoc (α := fun _ => ℚ) x 0, funext fun i => ?_⟩
  simp only [phi_apply, last, Fin.snoc_last, Fin.snoc_castSucc, mul_zero, zero_div, sub_zero]

theorem phi_zero (pivot : c last ≠ 0) : phi c (lift c) = 0 := by
  ext i
  simp [phi_apply, lift, pivot]

theorem zero_mem (c : Quad) (hq : 0 < q) : 0 ∈ cube c q := by
  refine Finset.mem_image.mpr ⟨fun _ => ⟨0, hq⟩, Finset.mem_univ _, ?_⟩
  rw [show cast (index (fun _ => (⟨0, hq⟩ : Fin q))) = 0 by ext; simp [index, cast], map_zero]

theorem single_sum (c : Quad) (i : Fin 4) (a : ℤ) :
    (∑ k, (Pi.single i a : Quad) k * c k) = a * c i := by
  simp [Pi.single_apply, ite_mul]

theorem pair {u v : ℤ} (free : ¬ Short c N) (ne : i ≠ j)
    (hu : u.natAbs ≤ N) (hv : v.natAbs ≤ N) (rel : u * c i + v * c j = 0) :
    u = 0 ∧ v = 0 := by
  let a : Quad := Pi.single i u + Pi.single j v
  have eq : a = 0 := by
    by_contra nz
    apply free
    refine ⟨a, nz, ?_, fun k => ?_⟩
    · simp only [Relation, a, Pi.add_apply, add_mul, Finset.sum_add_distrib, single_sum, rel]
    simp only [a, Pi.add_apply, Pi.single_apply]
    split_ifs with h g
    · exact (ne (h.symm.trans g)).elim
    all_goals simp [hu, hv]
  exact ⟨by simpa [a, Pi.single_apply, ne] using congrFun eq i,
    by simpa [a, Pi.single_apply, ne.symm] using congrFun eq j⟩

def diff (x y : Box q) : Quad := fun i => ((x i).val : ℤ) - (y i).val

theorem diff_small (x y : Box q) (i : Fin 4) : (diff x y i).natAbs ≤ q := by
  unfold diff
  have := (x i).isLt
  have := (y i).isLt
  omega

theorem diff_eq {x y : Box q} (h : diff x y = 0) : x = y := by
  ext i
  have e := congrFun h i
  simp only [diff, Pi.zero_apply, sub_eq_zero, Int.natCast_inj] at e
  exact e

theorem diff_phi (x y : Box q) (c : Quad) :
    phi c (lift (diff x y)) = phi c (cast (index x)) - phi c (cast (index y)) := by
  rw [← map_sub]
  congr 1
  ext i
  simp [lift, diff, cast, index]

theorem kernel (pivot : c last ≠ 0) (free : ¬ Short c N)
    (small : ∀ i, (a i).natAbs ≤ N) (h : phi c (lift a) = 0) : a = 0 := by
  have part (i : Fin 3) : a last = 0 ∧ a i.castSucc = 0 := by
    have e := congrFun h i
    simp only [phi_apply, lift, Pi.zero_apply, sub_eq_zero] at e
    have rel : a i.castSucc * c last + (-a last) * c i.castSucc = 0 := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      rw [e]
      have ne : (c last : ℚ) ≠ 0 := Int.cast_ne_zero.mpr pivot
      field_simp
      ring
    obtain ⟨s, t⟩ := pair free (Fin.castSucc_ne_last i).symm (small _) (by
      rw [Int.natAbs_neg]; exact small _) rel
    exact ⟨neg_eq_zero.mp t, s⟩
  exact funext (Fin.lastCases (part 0).1 (fun i => (part i).2))

theorem injective (pivot : c last ≠ 0) (free : ¬ Short c N) (le : q ≤ N) :
    Function.Injective (fun x : Box q => phi c (cast (index x))) := by
  intro x y e
  apply diff_eq
  apply kernel pivot free (fun i => (diff_small x y i).trans le)
  rw [diff_phi, sub_eq_zero]
  exact e

theorem cardinal (pivot : c last ≠ 0) (free : ¬ Short c N) (le : q ≤ N) :
    (cube c q).card = q ^ 4 := by
  rw [cube, Finset.card_image_of_injective _ (injective pivot free le)]
  simp

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixProjection
