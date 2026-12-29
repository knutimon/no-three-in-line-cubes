import TileCheck
import Data20
namespace Cube.Tiles
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
theorem passes20 : passes 20 24 bits20 ⟨2,12,12⟩ = true := by decide +kernel
theorem wrongCenter : passes 20 24 bits20 ⟨2,2,2⟩ = false := by decide +kernel
#print axioms passes20
#print axioms wrongCenter
end Cube.Tiles
