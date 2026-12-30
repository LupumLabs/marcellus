import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionResponse
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionPayment

/-! # A physical annular payment with arbitrary signed axial sources

One unshared nonzero axial term supplies the live pole. The other
sources may cancel on the real diameters alone. This checks the
projective height test at cost eight per retained term, independently
of the annulus aspect ratio or any lower bound on the field.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionAligned

open Electrostatics RayPruneSectionGraph RayPruneSectionTrace RayPruneSectionHoles
open RayPruneSectionAxis RayPruneSectionResponse RayPruneSectionTicket
open RayPruneSectionPoles RayPruneSectionRational Set

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {f : Frame p q}
  {r R : ℝ} {s : Finset (Fin n)} {a : Fin n → ℝ} {j : Fin n}

theorem scalar {t a : ℝ} (q k : ℝ) (ne : t ≠ a) :
    (((if t < a then -q else q)*k : ℝ) : ℂ)/((t : ℂ)-a)^2 =
      ((q/|t-a|^3*(t-a)*k : ℝ) : ℂ) := by
  rw [← Complex.ofReal_sub,← Complex.ofReal_pow,← Complex.ofReal_div]
  congr 1
  have live := sub_ne_zero.mpr ne
  rcases ne.lt_or_gt with less|more
  · rw [if_pos less,abs_of_neg (sub_neg.mpr less)]
    field_simp
  rw [if_neg more.not_gt,abs_of_pos (sub_pos.mpr more)]
  field_simp

theorem paid (full : Complete f r R) (h : Data f s a r R) (live : j ∈ s)
    (nz : q j ≠ 0) (hp : Function.Injective p) (budget : 8*s.card ≤ d) :
    Paid (height f) (patch f r R) d := by
  intro v hv
  let o := axial f f.c
  let b : Fin n → ℂ := fun i => ↑((if v < a i + o then -q i else q i) * f.e 0)
  have base : f.e 0 ≠ 0 := by
    intro eq
    have zero := h.aligned
    rw [eq,zero_smul] at zero
    have unit := f.test.weak.1
    rw [zero,norm_zero] at unit
    exact zero_ne_one unit
  have active : b j ≠ 0 := by
    dsimp only [b]
    split <;> simp [nz,base]
  have alone (i : Fin n) (mem : i ∈ s) (e : (a i : ℂ) = a j) : i = j := by
    apply hp
    rw [h.sites i mem,h.sites j live,Complex.ofReal_injective e]
  refine ⟨o,r,R,_,test h.separate live active alone budget,?_⟩
  intro t ht
  have ht' := connectedComponentIn_subset _ _ ht
  obtain ⟨eq,rad⟩ := chart full (straight h) ht'
  refine ⟨rad,?_⟩
  have hz : ((t-o : ℝ) : ℂ) ∈ ringSet r R := by
    rw [ringSet,mem_setOf_eq,Complex.norm_real,Real.norm_eq_abs]
    change |t-o| ∈ Icc r R at rad
    constructor <;> linarith [h.separate.pos,rad.1,rad.2]
  rw [value h.separate b hz,height,eq,RayPruneSectionResponse.exact h rad,
    PiLp.smul_apply,smul_eq_mul,lineSum,Finset.sum_mul,Complex.ofReal_sum,term]
  apply Finset.sum_congr rfl
  intro i mem
  have miss (w) (hw : w ∈ connectedComponentIn (patch f r R) v) : w ≠ a i + o := by
    have ne := clearance h mem (chart full (straight h) (connectedComponentIn_subset _ _ hw)).2
    exact fun ha => ne (sub_eq_iff_eq_add.mpr ha)
  have hv' := (RayPruneSectionTrace.compact full).isClosed.frontier_subset hv
  have same := side isPreconnected_connectedComponentIn miss (mem_connectedComponentIn hv') ht
  dsimp only [b]
  rw [if_congr (same.trans sub_lt_iff_lt_add.symm) rfl rfl]
  exact scalar _ _ (clearance h mem rad)

theorem comparison (full : Complete f r R) (h : Data f s a r R) (live : j ∈ s)
    (nz : q j ≠ 0) (hp : Function.Injective p) (budget : 8*s.card ≤ d) :
    RayPruneSectionPayment.Comparison f r R d :=
  ⟨full,Or.inl (paid full h live nz hp budget)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionAligned
