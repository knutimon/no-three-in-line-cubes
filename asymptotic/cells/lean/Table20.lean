import TileSafe
import TileCount
import Check20

namespace Cube.Tiles

theorem table20 : (selected 24 bits20).card = 74661 ∧ Clear 20 24 bits20 ⟨2,12,12⟩ :=
  ⟨count20, passes_clear (by decide) passes20⟩

#print axioms table20
end Cube.Tiles
