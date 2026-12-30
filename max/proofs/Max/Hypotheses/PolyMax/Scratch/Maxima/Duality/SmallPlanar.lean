import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallCheck
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Exclusion

/-! # A counterexample in the real paired jet space with four positive charges

The explicit rational moments are the entries of the real symmetric moment
S. Both gradients vanish and both ordinary Hessians are negative definite.
No uniform fields, grouped sites or limiting jets occur in this example.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallPlanar

open Jet Exclusion SmallData SmallCheck

set_option autoImplicit false
noncomputable section

def p (i : Fin 6) : V := ((site i).1,(site i).2)
def q (i : Fin 6) : ℝ := strength i
def e : V := (1,0)
def normal : V := (-12863,42900)

theorem signs : q 0 < 0 ∧ q 1 < 0 ∧ ∀ i, i ≠ 0 → i ≠ 1 → 0 < q i := by
  obtain ⟨a,b,c⟩ := SmallCheck.signs
  unfold q
  exact ⟨by exact_mod_cast a,by exact_mod_cast b,fun i h k => by exact_mod_cast c i h k⟩

theorem injective : Function.Injective p := by
  intro i j h
  apply SmallCheck.injective
  apply Prod.ext
  · exact_mod_cast (show ((site i).1 : ℝ) = (site j).1 from congrArg Prod.fst h)
  exact_mod_cast (show ((site i).2 : ℝ) = (site j).2 from congrArg Prod.snd h)

private theorem weight (i : Fin 6) :
    dot normal (p i) = (score (site i).1 (site i).2 : ℝ) := by
  simp [dot,normal,p,score]

theorem orientation : dot normal (p 1 - p 0) = 0 ∧ 0 < dot normal (0 - p 0) ∧
    dot normal (e - p 0) < 0 := by
  obtain ⟨a,b,_,_⟩ := SmallCheck.orientation
  have m : dot normal (p 0) = -4095 := by rw [weight,a]; norm_num
  have n : dot normal (p 1) = -4095 := by rw [weight,b]; norm_num
  have g (z : V) : dot normal (z - p 0) = dot normal z - dot normal (p 0) := by
    simp [dot]
    ring
  rw [g,g,g,m,n]
  norm_num [normal,dot,e]

theorem straddling : Opposite (p 0) (p 1) 0 e := ⟨normal,orientation⟩

variable {t c : ℚ} {r : Fin 6 → ℚ}

theorem length (h : Pass t r c) (i : Fin 6) :
    radius (p i - ((t : ℝ),0)) = (r i : ℝ) := by
  have d : (0 : ℝ) < r i := by exact_mod_cast (h.1 i).1
  have nn : 0 ≤ radius (p i - ((t : ℝ),0)) := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ nn d.le).mp
  rw [radius_sq]
  simp only [p,Prod.fst_sub,Prod.snd_sub,sub_zero]
  have z := (h.1 i).2.symm
  unfold dx dy at z
  exact_mod_cast z

theorem away (h : Pass t r c) (i : Fin 6) : p i ≠ ((t : ℝ),0) := by
  intro he
  have d : (0 : ℝ) < r i := by exact_mod_cast (h.1 i).1
  rw [← length h i,he,sub_self] at d
  simp [radius] at d

theorem jet (h : Pass t r c) :
    load p ((t : ℝ),0) q =
      (((gradX t r : ℝ),(gradY r : ℝ)),(xx t r : ℝ),(xy t r : ℝ),(yy r : ℝ)) := by
  change (∑ i, q i • atom (p i - ((t : ℝ),0))) = _
  ext <;> simp only [Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,
    atom,length h,smul_eq_mul,outer,gradX,gradY,xx,xy,yy]
  all_goals
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [q,p,Prod.fst_sub,Prod.snd_sub,sub_zero,dx,dy]
    push_cast
    ring

theorem maximum (h : Pass t r c) : MaxJet (load p ((t : ℝ),0) q) := by
  rw [jet h]
  obtain ⟨_,a,b,_,d,f⟩ := h
  constructor
  · simp [a,b]
  rw [Cone.neg_iff]
  change 2 * (xx t r : ℝ) - (yy r : ℝ) < 0 ∧
    (3 * (xy t r : ℝ)) ^ 2 <
      (2 * (xx t r : ℝ) - (yy r : ℝ)) * (2 * (yy r : ℝ) - (xx t r : ℝ))
  exact ⟨by exact_mod_cast d,by exact_mod_cast f⟩

theorem at_zero : (∀ i, p i ≠ 0) ∧ MaxJet (load p 0 q) := by
  change (∀ i, p i ≠ (0,0)) ∧ MaxJet (load p (0,0) q)
  simpa using And.intro (away first) (maximum first)

theorem at_one : (∀ i, p i ≠ e) ∧ MaxJet (load p e q) := by
  simpa [e] using And.intro (away second) (maximum second)

theorem no_certificate : ¬∃ L, Cone.Certificate 0 e (p 0) (p 1) L := by
  rintro ⟨_,c⟩
  obtain ⟨a,h⟩ := at_zero
  obtain ⟨b,g⟩ := at_one
  exact no_dominant c (distinct straddling).1 (a _) (b _) (a _) (b _) a b
    (fun j u v => (signs.2.2 _ (fun i => u (congrArg p i)) (fun i => v (congrArg p i))).le)
    (dominant_of_max h) (dominant_of_max g)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallPlanar
