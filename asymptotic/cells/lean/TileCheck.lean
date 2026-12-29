import TileBits
import TileOffsets

namespace Cube.Tiles

def scan (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec true (fun i prev => f i && prev) n

def baseCoord (M : ℕ) (d : ℤ) : ℤ := if d < 0 then M else 0
def width (M L : ℕ) (d : ℤ) : ℕ := if d = 0 then L else L-M

def look (L B : ℕ) (a : V) (e : ℕ) : Bool :=
  decide (0 ≤ a.x) && decide (a.x < L) &&
  decide (0 ≤ a.y) && decide (a.y < L) &&
  decide (0 ≤ a.z) && decide (a.z < L) &&
  bit B (idx L ⟨a,e⟩)

def targets (M L B : ℕ) (d y : V) (f : ℕ) : Bool :=
  let r := if d.x = 0 then y.y else y.x
  let t := r % (M:ℤ) - r
  !(look L B (step y d t) f || look L B (step y d (t+M)) f)

def noHit (M L B : ℕ) (C d a : V) (e : ℕ) : Bool :=
  let base := step a d (lin d (sub a C))
  (offsets d e).all (fun s => targets M L B d (add base s.a) s.e)

def survey (M L B : ℕ) (C d : V) (legal : Bool) : Bool :=
  scan (width M L d.x) (fun i =>
  scan (width M L d.y) (fun j =>
  scan (width M L d.z) (fun k =>
    let a : V := ⟨baseCoord M d.x + i, baseCoord M d.y + j, baseCoord M d.z + k⟩
    let b := step a d M
    let t := idx L ⟨a,0⟩
    let v := idx L ⟨b,0⟩
    scan 6 (fun e =>
      if bit B (t+e) && bit B (v+e) then legal && noHit M L B C d a e else true))))

def banned : List V := [⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨1,1,-1⟩]
def passes (M L B : ℕ) (C : V) : Bool :=
  dirs.all (fun d => survey M L B C d true) &&
  banned.all (fun d => survey M L B C d false)

end Cube.Tiles
