import Data36
import TileCount
import TileSafe

namespace Cube.Tiles
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000

theorem count36 : (selected 44 bits36).card = 452140 := by
  rw [selected_card 44 bits36 19 (by decide) (by decide +kernel)]
  decide +kernel

/- One kernel computation per direction to bound peak memory. -/
private theorem dir36_0 : survey 36 44 bits36 ⟨4,22,22⟩ ⟨0,1,1⟩ true = true := by
  decide +kernel

private theorem dir36_1 : survey 36 44 bits36 ⟨4,22,22⟩ ⟨1,0,1⟩ true = true := by
  decide +kernel

private theorem dir36_2 : survey 36 44 bits36 ⟨4,22,22⟩ ⟨1,1,0⟩ true = true := by
  decide +kernel

private theorem dir36_3 : survey 36 44 bits36 ⟨4,22,22⟩ ⟨1,-1,0⟩ true = true := by
  decide +kernel

private theorem dir36_4 : survey 36 44 bits36 ⟨4,22,22⟩ ⟨1,0,-1⟩ true = true := by
  decide +kernel

private theorem dir36_5 : survey 36 44 bits36 ⟨4,22,22⟩ ⟨0,1,-1⟩ true = true := by
  decide +kernel

private theorem dir36_6 : survey 36 44 bits36 ⟨4,22,22⟩ ⟨1,-1,-1⟩ false = true := by
  decide +kernel

private theorem dir36_7 : survey 36 44 bits36 ⟨4,22,22⟩ ⟨1,-1,1⟩ false = true := by
  decide +kernel

private theorem dir36_8 : survey 36 44 bits36 ⟨4,22,22⟩ ⟨1,1,-1⟩ false = true := by
  decide +kernel

theorem passes36 : passes 36 44 bits36 ⟨4,22,22⟩ = true := by
  simp [passes, dirs, banned, dir36_0, dir36_1, dir36_2, dir36_3, dir36_4,
    dir36_5, dir36_6, dir36_7, dir36_8]

theorem table36 : (selected 44 bits36).card = 452140 ∧ Clear 36 44 bits36 ⟨4,22,22⟩ :=
  ⟨count36, passes_clear (by decide) passes36⟩

#print axioms count36
#print axioms passes36
#print axioms table36
end Cube.Tiles
