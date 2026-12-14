import Navier.Analysis.ShearJetScalarDefs
import Navier.Analysis.ShearFourierSpace

/-!
# Exact vector operations for the shear jet

The linear paths are real in Fourier coordinates. Both quadratic paths
carry a common factor of i. Keep that factor outside the scalar algebra.
-/

namespace Navier.Shear.Nonlinear.Fourier.Jet

set_option autoImplicit false

structure Symbol where
  rate : ℤ
  yy : ℤ
  yz : ℤ
  zz : ℤ
  deriving DecidableEq

def symbol (k : K) : Symbol :=
  ⟨k.2*k.2 + k.1*k.1, k.2*k.2, -k.1*k.2, k.1*k.1⟩

structure V where
  x : Poly
  y : Poly
  z : Poly

instance : Zero V := ⟨⟨[], [], []⟩⟩
instance : Add V := ⟨fun a b => ⟨a.x ++ b.x, a.y ++ b.y, a.z ++ b.z⟩⟩

def V.map (a : V) (f : Poly → Poly) : V := ⟨f a.x, f a.y, f a.z⟩

def V.same (a b : V) : Bool :=
  zero (a.x ++ scale (-1) b.x) && zero (a.y ++ scale (-1) b.y) &&
    zero (a.z ++ scale (-1) b.z)

def V.dot (a b : V) : Poly := mul a.x b.x ++ mul a.y b.y ++ mul a.z b.z

def divide (n : ℕ) (p : Poly) : Poly := p.map fun m => { m with den := m.den * n }

def project (s : Symbol) (a : V) : V :=
  if s.rate == 0 then 0 else
    ⟨a.x, divide s.rate.toNat (scale s.yy a.y ++ scale s.yz a.z),
      divide s.rate.toNat (scale s.yz a.y ++ scale s.zz a.z)⟩

def shear (s : Symbol) (b : Bool) (a : V) : V :=
  project s (if b then ⟨[], [], scale (-6) a.x⟩ else ⟨scale (-6) a.z, [], []⟩)

def triad (b : Bool) (l m : K) (u v : V) : V :=
  let r := scale m.1 u.y ++ scale m.2 u.z
  if b then
    let c := u.dot v
    v.map (mul r) + ⟨[], scale (-l.1) c, scale (-l.2) c⟩
  else v.map (fun p => scale (-1) (mul r p))

end Navier.Shear.Nonlinear.Fourier.Jet
