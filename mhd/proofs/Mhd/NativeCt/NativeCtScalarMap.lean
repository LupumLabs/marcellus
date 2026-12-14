import Mhd.NativeCt.NativeCt

/-!
# Transport of the integer native CT stencils

Each oriented difference, average and geometric weight in the native
numerators uses ring operations. A ring homomorphism can therefore be applied
before or after each stencil. In particular the integer fields of the replay
theorems embed into the complex fields used for the Fourier calculation.
-/

namespace Mhd.NativeCtScalarMap

open Mhd.NativeCt
open Mhd.HallAdjoint.Periodic (Wraps)

variable {R K : Type} [CommRing R] [CommRing K] {Site : Type*}

def mapTriple (f : R →+* K) (a : TripleOf R) : TripleOf K := (f a.1, f a.2.1, f a.2.2)

def mapField (f : R →+* K) (u : FieldOf R Site) : FieldOf K Site := fun s ↦ mapTriple f (u s)

theorem mapTriple_injective (f : R →+* K) (hf : Function.Injective f) :
    Function.Injective (mapTriple f) := by
  rintro ⟨x, y, z⟩ ⟨a, b, c⟩ h
  simp only [mapTriple, Prod.mk.injEq] at h ⊢
  exact ⟨hf h.1, hf h.2.1, hf h.2.2⟩

theorem mapField_injective (f : R →+* K) (hf : Function.Injective f) :
    Function.Injective (mapField (Site := Site) f) := by
  intro u v huv
  funext s
  exact mapTriple_injective f hf (congrFun huv s)

/-- A characteristic-zero scalar field distinguishes all integer native arrays. -/
theorem intCastField_injective (K : Type) [CommRing K] [CharZero K] :
    Function.Injective (mapField (Site := Site) (Int.castRingHom K)) :=
  mapField_injective _ Int.cast_injective

variable (f : R →+* K) (w : Wraps Site)

-- Each component at a site reduces to the homomorphism laws. The coordinates
-- and neighbor permutations are identical on the two sides.
local macro "map_points" : tactic => `(tactic|
  (funext s
   simp only [mapField, mapTriple, NativeCt.Field.ofComponents, NativeCt.Field.x,
     NativeCt.Field.y, NativeCt.Field.z, Function.comp_apply, Pi.sub_apply, Pi.add_apply,
     Pi.neg_apply, dT, NativeCt.d, scale, sumForward, sumBackward,
     map_sub, map_add, map_neg, map_mul, map_pow]))

theorem map_curl (e : FieldOf R Site) :
    mapField f (curl w e) = curl w (mapField f e) := by
  unfold curl
  map_points

theorem map_curlT (b : FieldOf R Site) :
    mapField f (curlT w b) = curlT w (mapField f b) := by
  unfold curlT
  map_points

theorem map_axisScale (a : TripleOf R) (u : FieldOf R Site) :
    mapField f (axisScale a u) = axisScale (mapTriple f a) (mapField f u) := by
  unfold axisScale
  map_points

theorem map_faceArea (h : TripleOf R) : mapTriple f (faceArea h) = faceArea (mapTriple f h) := by
  simp only [mapTriple, faceArea, map_mul]

theorem map_hodge (h : TripleOf R) (b : FieldOf R Site) :
    mapField f (hodge h b) = hodge (mapTriple f h) (mapField f b) := by
  simp only [hodge, map_axisScale, mapTriple, map_pow]

theorem map_current (h : TripleOf R) (b : FieldOf R Site) :
    mapField f (current w h b) = current w (mapTriple f h) (mapField f b) := by
  rw [current, map_curlT, map_hodge, current]

theorem map_motion (h g : TripleOf R) (u : FieldOf R Site) :
    mapField f (motion w h g u) = motion w (mapTriple f h) (mapTriple f g) (mapField f u) := by
  unfold motion motionComponent
  map_points

theorem map_motionalRate (h g : TripleOf R) (u : FieldOf R Site) :
    mapField f (motionalRate w h g u) =
      motionalRate w (mapTriple f h) (mapTriple f g) (mapField f u) := by
  rw [motionalRate, map_curl, map_motion, motionalRate]

private theorem mapField_neg (u : FieldOf R Site) : mapField f (-u) = -mapField f u := by
  funext s
  simp only [mapField, mapTriple, Pi.neg_apply, Prod.fst_neg, Prod.snd_neg, Prod.neg_mk, map_neg]

theorem map_resistiveRate (h : TripleOf R) (j : FieldOf R Site) :
    mapField f (resistiveRate w h j) = resistiveRate w (mapTriple f h) (mapField f j) := by
  rw [resistiveRate, mapField_neg, map_curl, map_hodge, resistiveRate]

theorem map_lorentz (h g : TripleOf R) (j : FieldOf R Site) :
    mapField f (lorentz w h g j) = lorentz w (mapTriple f h) (mapTriple f g) (mapField f j) := by
  unfold lorentz lorentzComponent
  map_points

theorem map_velocityDivergence (h : TripleOf R) (u : FieldOf R Site) :
    f ∘ velocityDivergence w h u = velocityDivergence w (mapTriple f h) (mapField f u) := by
  unfold velocityDivergence NativeCt.div axisScale faceArea
  map_points

theorem map_pressureForce (h : TripleOf R) (p : Site → R) :
    mapField f (pressureForce w h p) = pressureForce w (mapTriple f h) (f ∘ p) := by
  simp only [pressureForce, map_axisScale, map_faceArea]
  congr 1
  map_points

theorem map_viscousForce (h : TripleOf R) (u : FieldOf R Site) :
    mapField f (viscousForce w h u) = viscousForce w (mapTriple f h) (mapField f u) := by
  unfold viscousForce viscousComponent faceArea
  map_points

/-- Both current-dependent replay outputs use the current computed from the
mapped flux with the mapped spacing. -/
theorem map_current_outputs (h g : TripleOf R) (b : FieldOf R Site) :
    let j := current w h b
    let h' := mapTriple f h
    let j' := current w h' (mapField f b)
    mapField f (resistiveRate w h j) = resistiveRate w h' j' ∧
      mapField f (lorentz w h g j) = lorentz w h' (mapTriple f g) j' := by
  dsimp only
  rw [map_resistiveRate, map_lorentz, map_current]
  exact ⟨rfl, rfl⟩

end Mhd.NativeCtScalarMap
