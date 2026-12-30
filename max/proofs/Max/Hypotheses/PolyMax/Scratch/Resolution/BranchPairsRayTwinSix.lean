import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinModel

/-! # Exactly six zeros in the inserted model

Four planar zeros come from the scalar crossings. At the pole
of the elimination, the remaining first-coordinate equation has
two nonzero solutions of opposite signs.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinSix

open BranchPairsRayTwinCurve BranchPairsRayTwinRadii BranchPairsRayTwinModel Finset
open scoped Classical

set_option autoImplicit false
noncomputable section


variable {h r : ℝ} {v : Space} (g : Radii h)

def height := Real.sqrt (1-score h g.pole) / g.pole

def flat (h r : ℝ) := lift h r 0

def upper := lift h g.pole (height g)

def lower := lift h g.pole (-height g)

def list : Finset Space :=
  insert (upper g) (insert (lower g) (g.S.image (flat h)))

theorem pp : 0 < g.pole := (by norm_num : (0:ℝ) < 5/4).trans g.high

theorem hp : 0 < height g := div_pos (Real.sqrt_pos.mpr (sub_pos.mpr g.space)) (pp g)

theorem equal {u : ℝ} :
    (g.pole*u)^2+score h g.pole = 1 ↔ u = height g ∨ u = -height g := by
  have nz := pp g
  have eq : (g.pole*height g)^2+score h g.pole = 1 := by
    rw [height,mul_div_cancel₀ _ nz.ne',Real.sq_sqrt (sub_nonneg.mpr g.space.le)]
    ring
  constructor
  · intro hit
    have same : u^2 = height g ^ 2 := by
      apply mul_left_cancel₀ (show g.pole^2 ≠ 0 by positivity)
      rw [← mul_pow,← mul_pow]
      linarith only [eq,hit]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp same
  rintro (rfl|rfl)
  · exact eq
  rwa [mul_neg,neg_sq]

theorem flat_eq (hr : r ∈ g.S) : Root h (flat h r) ∧ ‖flat h r‖⁻¹ = r := by
  obtain ⟨pos,eq⟩ := (g.complete _).mpr hr
  have hit : (r*0)^2+score h r = 1 := by simp [eq]
  exact ⟨create g.positive pos hit (mul_zero _),(length pos hit).2⟩

theorem card : (list g).card = 6 := by
  have mono : Set.InjOn (flat h) g.S := by
    intro r hr t ht eq
    rw [← (flat_eq g hr).2,← (flat_eq g ht).2,eq]
  have low (u : ℝ) (ne : u ≠ 0) : lift h g.pole u ∉ g.S.image (flat h) := by
    intro mem
    obtain ⟨_,_,hit⟩ := mem_image.mp mem
    exact ne (congrArg (fun y : Space => y 0) hit.symm)
  have sep : upper g ≠ lower g := by
    intro eq
    have neg : height g = -height g := congrArg (fun y : Space => y 0) eq
    linarith only [neg,hp g]
  rw [list,card_insert_of_notMem,card_insert_of_notMem,card_image_of_injOn mono,g.card]
  · exact low _ (neg_ne_zero.mpr (hp g).ne')
  rw [mem_insert,not_or]
  exact ⟨sep,low _ (hp g).ne'⟩

theorem pole_root (v : Space) (root : Root h v) (nz : v 0 ≠ 0) :
    ‖v‖⁻¹ = g.pole ∧ (v = upper g ∨ v = lower g) := by
  obtain ⟨_,id,len,eq⟩ := read g.positive root rfl
  have rad : ‖v‖⁻¹ = g.pole := (show Odd 3 by decide).pow_inj.mp
    ((sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right nz)).trans g.equation.symm)
  rw [rad] at id len
  exact ⟨rad,((equal g).mp len).imp (fun e => id.trans (congrArg _ e))
    (fun e => id.trans (congrArg _ e))⟩

theorem exact_list : Root h v ↔ v ∈ list g := by
  constructor
  · intro root
    rw [list,mem_insert,mem_insert]
    by_cases zero : v 0 = 0
    · obtain ⟨pos,id,len,_⟩ := read g.positive root rfl
      rw [zero] at id
      have eq := (g.complete _).mp ⟨pos,by simpa [zero] using len⟩
      exact Or.inr (Or.inr (mem_image.mpr ⟨_,eq,id.symm⟩))
    exact (pole_root g v root zero).2.imp_right Or.inl
  intro mem
  have eq : g.pole^3-axial h = 0 := sub_eq_zero.mpr g.equation
  simp only [list,mem_insert] at mem
  rcases mem with rfl|rfl|mem
  · exact create g.positive (pp g) ((equal g).mpr (.inl rfl)) (by rw [eq,zero_mul])
  · exact create g.positive (pp g) ((equal g).mpr (.inr rfl)) (by rw [eq,zero_mul])
  obtain ⟨r,hr,rfl⟩ := mem_image.mp mem
  exact (flat_eq g hr).1

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinSix
