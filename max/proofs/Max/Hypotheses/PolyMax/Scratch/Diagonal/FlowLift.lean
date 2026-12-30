import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayScale
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayIntegral

/-! # Joint uniqueness for regular lifts on the same positive ray

Two regular routes from zero may use different final field strengths
and different normalized times. If they visit the same spatial point
in the same angular direction, the starting roots coincide. This uses
membership in the actual connected components, with no assertion at
a singular limiting point.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.FlowLift

open Electrostatics Level RayTube RayTrace RayChart RayAngle RaySurface Set

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a : Plane}
  {x y z c d : Space} {u v : unitInterval}

theorem signed (hx : (u,z) ∈ route p q x c) :
    field p q z = (u:ℝ) • c :=
  (show Regular p q (path c u) z from
    connectedComponentIn_subset (locus p q (path c)) _ hx).value

theorem on (hx : (u,z) ∈ route p q x c) (cp : 0 < c 0) (hp : 0 < field p q z 0) :
    RayIntegral.bearing p q z = angle c := by
  have eq : field p q z = ((u:ℝ) * c 0) • dir (angle c) := by
    rw [signed hx,mul_smul,← recover cp.ne']
  have pos : 0 < (u:ℝ) * c 0 := by simpa [eq,dir] using hp
  change angle (field p q z) = _
  simp [eq,angle,dir,pos.ne']

theorem aligned (hx : (u,z) ∈ route p q x c) (cp : 0 < c 0) (ec : angle c = a)
    {R : ℝ} (cover : c 0 ≤ R) :
    ∃ v, (v,z) ∈ route p q x (R • dir a) := by
  have rp := cp.trans_le cover
  let h := RayScale.intervalMap (c 0 / R)
  let f (w : Point) := (h w.1,w.2)
  have cont : Continuous f :=
    ((RayScale.continuous _).comp continuous_fst).prodMk continuous_snd
  have eq (t) : path (R • dir a) (h t) = path c t := by
    have one : ((1:unitInterval):ℝ)*(c 0/R) ≤ 1 := by
      rw [show ((1:unitInterval):ℝ) = 1 from rfl,one_mul]
      exact (div_le_one rp).mpr cover
    unfold h
    rw [path,RayScale.rescale _ (div_pos cp rp) one t (unitInterval.le_one t),
      smul_smul,mul_assoc,div_mul_cancel₀ _ rp.ne',mul_smul,← ec,← recover cp.ne']
    rfl
  have maps : f '' route p q x c ⊆ locus p q (path (R • dir a)) := by
    rintro _ ⟨⟨t,w⟩,hw,rfl⟩
    change Regular p q (path (R • dir a) (h t)) w
    rw [eq]
    exact connectedComponentIn_subset (locus p q (path c)) _ hw
  have first : ((0:unitInterval),x) ∈ f '' route p q x c :=
    ⟨_,mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨_,hx⟩),
      Prod.ext (RayScale.initial _) rfl⟩
  have conn : IsPreconnected (route p q x c) := isPreconnected_connectedComponentIn
  exact ⟨h u,(conn.image f cont.continuousOn).subset_connectedComponentIn first maps
    (mem_image_of_mem _ hx)⟩

theorem same (cp : 0 < c 0) (hx : (u,z) ∈ route p q x c)
    (hy : (v,z) ∈ route p q y c) : x = y := by
  have times : u = v := Subtype.ext (mul_right_cancel₀ cp.ne'
    (congrArg (fun w : Space => w 0) ((signed hx).symm.trans (signed hy))))
  subst v
  have startx := connectedComponentIn_nonempty_iff.mp (show (route p q x c).Nonempty from ⟨_,hx⟩)
  have starty := connectedComponentIn_nonempty_iff.mp (show (route p q y c).Nonempty from ⟨_,hy⟩)
  rw [route,connectedComponentIn_eq_image startx] at hx
  rw [route,connectedComponentIn_eq_image starty] at hy
  obtain ⟨b,hb,eb⟩ := hx
  obtain ⟨b',hb',eb'⟩ := hy
  have eq : b' = b := Subtype.ext (eb'.trans eb.symm)
  subst b'
  exact congrArg point (same_start (time_cont c) (a := ⟨(0,x),startx⟩)
    (b := ⟨(0,y),starty⟩) rfl hb hb')

theorem unique (cp : 0 < c 0) (dp : 0 < d 0) (ec : angle c = a) (ed : angle d = a)
    (hx : (u,z) ∈ route p q x c) (hy : (v,z) ∈ route p q y d) : x = y := by
  obtain ⟨_,hc⟩ := aligned hx cp ec (le_max_left _ (d 0))
  obtain ⟨_,hd⟩ := aligned hy dp ed (le_max_right (c 0) _)
  exact same (by simpa [dir] using cp.trans_le (le_max_left _ (d 0))) hc hd

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.FlowLift
