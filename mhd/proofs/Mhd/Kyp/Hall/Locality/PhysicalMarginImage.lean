import Mhd.Kyp.Hall.Locality.PhysicalAlternative
import Mhd.Kyp.Hall.Locality.PhysicalAdjointComplement

/-!
# Affine image for the normalized common margin

In displayed coordinates each block loses t times diag(1,y).
Keep the margin and all shifted entries together in a finite
dimensional affine subspace, even when the coefficients have a kernel.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Margin
noncomputable section

open Sampled Separation Filter Topology

abbrev Grid (m : ℕ) := Fin (m/2) × Bool
abbrev Image (m : ℕ) := Grid m → Row

def shift (y t : ℝ) (P : Block) : Row := ![P.a-t,P.b,P.c-y*t]

variable {m R : ℕ} {t : ℝ}

def sample (m : ℕ) (D : Design R) (t : ℝ) (j : Grid m) : Row :=
  let y := gap (m := m) j.1
  shift y t ((if j.2 then A else B) y (D.u.eval y) (D.p.eval y) (D.w.eval y) (D.v.eval y))

def Admits (m R : ℕ) (t : ℝ) : Prop :=
  ∃ D : Design R, ∀ j, (block (sample m D t j)).PSD

theorem admits_zero : Admits m R 0 ↔ ClosedFits m R := by
  have hz (y : ℝ) (P : Block) : block (shift y 0 P) = P := by simp [block,shift]
  constructor
  · rintro ⟨D,h⟩
    refine ⟨D,fun i => ?_⟩
    simpa only [sample,if_true,Bool.false_eq_true,if_false,hz,Holds,Closed] using
      And.intro (h (i,true)) (h (i,false))
  rintro ⟨D,h⟩
  refine ⟨D,?_⟩
  rintro ⟨i,_|_⟩
  · simpa [sample,hz] using (h i).2
  simpa [sample,hz] using (h i).1

def origin (R : ℕ) : Design R := ⟨0,0,0,0,.inl rfl,by simp,by simp,.inl rfl⟩

theorem baseline (m R : ℕ) : Admits m R (-1) := by
  refine ⟨origin R,?_⟩
  rintro ⟨i,_|_⟩ <;> simp [origin,sample,shift,A,B,block,Block.PSD] <;>
    linarith only [gap_pos (m := m) i]

private theorem affine_sample (m : ℕ) (a t u v : ℝ) (D E F : Design R) :
    sample m (Design.combine 1 1 (Design.combine a (-a) D E) F) (a*(t-u)+v) =
      a • (sample m D t - sample m E u) + sample m F v := by
  funext ⟨i,j⟩ k
  let y := gap (m := m) i
  obtain ⟨hu,hp,hw,hv⟩ := combine_eval 1 1 (Design.combine a (-a) D E) F y
  obtain ⟨hu',hp',hw',hv'⟩ := combine_eval a (-a) D E y
  simp only [sample,← show y = gap (m := m) i from rfl,hu,hp,hw,hv,hu',hp',hw',hv',
    Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  cases j <;> fin_cases k <;> simp [shift,A,B] <;> ring

def graph (m R : ℕ) : AffineSubspace ℝ (ℝ × Image m) where
  carrier := {p | ∃ D : Design R, sample m D p.1 = p.2}
  smul_vsub_vadd_mem := by
    rintro a ⟨t,X⟩ ⟨u,Y⟩ ⟨v,Z⟩ ⟨D,hd⟩ ⟨E,he⟩ ⟨F,hf⟩
    dsimp only at hd he hf
    subst X Y Z
    exact ⟨_,affine_sample m a t u v D E F⟩

theorem convex_slice (m R : ℕ) (t : ℝ) :
    Convex ℝ {X : Image m | (t,X) ∈ graph m R} := by
  intro X hx Y hy a b ha hb hab
  have h := (graph m R).convex (x := (t,X)) hx (y := (t,Y)) hy ha hb hab
  have he : a • (t,X) + b • (t,Y) = (t,a • X + b • Y) := by
    apply Prod.ext
    · change a*t+b*t = t
      rw [← add_mul,hab,one_mul]
    rfl
  rwa [he] at h

theorem no_strict_at_max (h : IsGreatest {r | Admits m R r} t) :
    Disjoint (cone _) {X : Image m | (t,X) ∈ graph m R} := by
  rw [Set.disjoint_left]
  rintro X hp ⟨D,hd⟩
  dsimp only at hd
  subst X
  have hc : Continuous (sample m D) := by
    apply continuous_pi
    rintro ⟨i,j⟩
    apply continuous_pi
    intro k
    fin_cases k <;> simp [sample,shift] <;> fun_prop
  have ho := cone_open.preimage hc
  have he : ∀ᶠ r in 𝓝[>] t, sample m D r ∈ cone _ :=
    nhdsWithin_le_nhds (ho.mem_nhds hp)
  obtain ⟨r,hr,hr'⟩ := (he.and self_mem_nhdsWithin).exists
  exact (show t < r from hr').not_ge (h.2 (show Admits m R r from ⟨D,fun j => (hr j).psd⟩))

end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Margin
