import CubeDensity

namespace Cube
namespace Tiles
abbrev V := Pt ℤ

@[ext] structure Tile where
  a : V
  e : ℕ
  deriving DecidableEq

def add (a b : V) : V := ⟨a.x+b.x, a.y+b.y, a.z+b.z⟩
def sub (a b : V) : V := ⟨a.x-b.x, a.y-b.y, a.z-b.z⟩
def sm (n : ℤ) (a : V) : V := ⟨n*a.x,n*a.y,n*a.z⟩
def step (a d : V) (n : ℤ) : V := add a (sm n d)
def ok (L : ℕ) (a : V) : Prop :=
  0 ≤ a.x ∧ a.x < L ∧ 0 ≤ a.y ∧ a.y < L ∧ 0 ≤ a.z ∧ a.z < L
def order (e : ℕ) (u : V) : Prop :=
  match e with
  | 0 => u.x < u.y ∧ u.y < u.z
  | 1 => u.x < u.z ∧ u.z < u.y
  | 2 => u.y < u.x ∧ u.x < u.z
  | 3 => u.z < u.x ∧ u.x < u.y
  | 4 => u.y < u.z ∧ u.z < u.x
  | 5 => u.z < u.y ∧ u.y < u.x
  | _ => False

def inner (p : ℤ) (e : ℕ) (u : V) : Prop :=
  0 < u.x ∧ u.x < p ∧ 0 < u.y ∧ u.y < p ∧ 0 < u.z ∧ u.z < p ∧ order e u

def inside (M p : ℕ) (C : V) (t : Tile) (X : V) : Prop :=
  inner p t.e (sub (sm M X) (sm p (sub t.a C)))

def dirs : List V :=
  [⟨0,1,1⟩, ⟨1,0,1⟩, ⟨1,1,0⟩, ⟨1,-1,0⟩, ⟨1,0,-1⟩, ⟨0,1,-1⟩]

def lin (d X : V) : ℤ :=
  if d.x = 0 then
    if d.z = 1 then X.x-X.y-X.z else -3*X.x-X.y+X.z
  else if d.y = 0 then
    if d.z = 1 then -X.x+X.y-X.z else -X.x-3*X.y+X.z
  else if d.y = 1 then -X.x-X.y+X.z else -X.x+X.y

def reflected (d u : V) : V := step u d (lin d u)

end Tiles
end Cube
