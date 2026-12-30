import Max.Hypotheses.PolyMax.Scratch.Diagonal.GramBalance
import Max.Hypotheses.PolyMax.Scratch.Diagonal.GramSign

/-! # One signed array with both strict blocks

Choose positive pairwise different speeds close to one for all
sheets simultaneously. Then choose one positive collision distance.
Both sign tests hold on this single array, and every pair satisfies
the mixed denominator guard before any transfer to physical samples.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.GramSheets

open Finset Signs Collision Filter Topology GramBalance
set_option autoImplicit false
noncomputable section

variable {I : Type*} [Fintype I] {p : I → Space}
  {q : I → ℝ} {j : I} {e : ℝ}

def speed (e : ℝ) (s : Finset I) :=
  1 + ((Fintype.equivFin (Finset I) s).val : ℝ) * e

theorem speed_pos (he : 0 < e) (s : Finset I) : 0 < speed e s := by
  unfold speed
  positivity

theorem distinct (he : 0 < e) : Function.Injective (speed (I := I) e) := by
  intro s u eq
  apply (Fintype.equivFin _).injective
  apply Fin.ext
  exact_mod_cast (mul_right_cancel₀ he.ne' (add_left_cancel eq))

theorem together (s : Finset I) : Tendsto (fun e => speed e s) approach (𝓝 1) := by
  simpa [speed] using (tends.const_mul
    ((Fintype.equivFin (Finset I) s).val : ℝ)).const_add 1

def loc (p : I → Space) (j : I) (e t : ℝ) (s : Finset I) :=
  atRay p j s (speed e s*t)

variable [DecidableEq I]

def test (p : I → Space) (q : I → ℝ) (j : I) (w : ℝ) (M : Finset I → Finset I → ℝ) :=
  GramSign.Strong (fun s u : Face p q j w => w * M s.val u.val)

def first (p : I → Space) (q : I → ℝ) (j : I) (e : ℝ) (s u : Finset I) :=
  GramLimit.main p q j s u (speed e s) (speed e u)

def actual (p : I → Space) (q : I → ℝ) (j : I) (e t : ℝ) (s u : Finset I) :=
  t^8 * SignedKernel.value p q (loc p j e t s) (loc p j e t u)

theorem choose_speed (p : I → Space) (q : I → ℝ) (j : I) (w : ℝ) :
    ∀ᶠ e in approach, test p q j w (first p q j e) := by
  let A (s u : Face p q j w) :=
    w * (if s.val = u.val then GramLimit.diag p q j s.val else 0)
  have pos (s : Face p q j w) : 0 < A s s := by
    simp only [A,if_true]
    exact s.property
  have off (s u : Face p q j w) (ne : s ≠ u) : A s u = 0 := by
    simp [A,show s.val ≠ u.val from fun h => ne (Subtype.ext h)]
  unfold test
  apply GramSign.stable (A := A) (L := approach) (J := Face p q j w)
    (M := fun e s u => w * first p q j e s.val u.val)
    (GramSign.diagonal (A := A) pos off)
  intro s u
  unfold A first
  exact (GramLimit.diagonal p q j s.val u.val (together s.val) (together u.val)).const_mul w

theorem choose_scale (inj : Function.Injective p) (he : 0 < e) {w : ℝ}
    (h : test p q j w (first p q j e)) :
    ∀ᶠ t in approach, test p q j w (actual p q j e t) := by
  unfold test at h ⊢
  apply GramSign.stable (J := Face p q j w) (L := approach)
    (A := fun s u => w * first p q j e s.val u.val)
    (M := fun t s u => w * actual p q j e t s.val u.val) h
  intro s u
  unfold actual first loc
  exact (GramLimit.first (s := s.val) (u := u.val) inj q j (speed_pos he s.val)
    (speed_pos he u.val) (fun eq => distinct he eq)).const_mul w

theorem signed (inj : Function.Injective p) (q : I → ℝ) (j : I) :
    ∃ z : Finset I → Point I, ∃ c > 0,
      (∀ s u, SignedKernel.regular p (z s) (z u)) ∧
      test p q j 1 (fun s u => c * SignedKernel.value p q (z s) (z u)) ∧
      test p q j (-1) (fun s u => c * SignedKernel.value p q (z s) (z u)) := by
  obtain ⟨e,he,a,b⟩ := (Collision.pos.and
    ((choose_speed p q j 1).and (choose_speed p q j (-1)))).exists
  have valid : ∀ᶠ t in approach, ∀ s u,
      SignedKernel.regular p (loc p j e t s) (loc p j e t u) :=
    eventually_all.mpr fun s => eventually_all.mpr fun u =>
      GramRays.safe inj j (speed_pos he s) (speed_pos he u) (fun eq => distinct he eq)
  obtain ⟨t,ht,ok,x,y⟩ := (Collision.pos.and
    (valid.and ((choose_scale inj he a).and (choose_scale inj he b)))).exists
  exact ⟨loc p j e t,t^8,by positivity,ok,x,y⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.GramSheets
