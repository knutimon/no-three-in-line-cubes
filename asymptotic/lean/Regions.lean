import CubeDensity

/- The two parts of the improvement to 00sodj's count. -/
namespace Cube
open Finset

def Mask.hot (s : Mask) : Bool :=
  s.a && s.b && s.c && (s.d || s.e || s.f) && !(s.d && s.e && s.f)

def Mask.special (s : Mask) : Bool :=
  s.hot || s.r₁.hot || s.r₂.hot || s.r₃.hot

variable {p : ℕ} [Fact p.Prime]

def quarter (p r : ℕ) [Fact p.Prime] : Finset (Pt (ZMod p)) :=
  univ.filter fun P =>
    ((p ≤ 4*P.x.val + r ∧ 4*P.x.val ≤ p+r) ∧
     (p ≤ 4*P.y.val + r ∧ 4*P.y.val ≤ p+r) ∧
     (3*p ≤ 4*P.z.val + r ∧ 4*P.z.val ≤ 3*p+r)) ∨
    ((3*p ≤ 4*P.x.val + r ∧ 4*P.x.val ≤ 3*p+r) ∧
     (3*p ≤ 4*P.y.val + r ∧ 4*P.y.val ≤ 3*p+r) ∧
     (p ≤ 4*P.z.val + r ∧ 4*P.z.val ≤ p+r))

def hotSet (p r : ℕ) [Fact p.Prime] : Finset (Pt (ZMod p)) :=
  univ.filter fun P => (mask r P).hot = true

end Cube
