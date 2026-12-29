import TileBase

namespace Cube.Tiles

def idx (L : ℕ) (t : Tile) : ℕ :=
  ((t.a.x.toNat * L + t.a.y.toNat) * L + t.a.z.toNat) * 6 + t.e

def bit (B i : ℕ) : Bool := (B >>> i) % 2 == 1

def chosen (L B : ℕ) (t : Tile) : Prop :=
  ok L t.a ∧ t.e < 6 ∧ bit B (idx L t) = true

end Cube.Tiles
