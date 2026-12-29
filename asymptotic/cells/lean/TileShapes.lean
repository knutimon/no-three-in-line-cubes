import TileOffsets

/- For each of six directions and six source ranks, the reflected interior
   only meets tiles in the given list. Each cut below is an integer linear
   projection. Multiplying by the positive size p reduces its proof to
   linear inequalities in the source and target coordinates. The candidate
   cuts and lists are computed separately and are checked here in Lean. -/
namespace Cube.Tiles

set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

private theorem scaleCut {p a x b : ℤ} (hp : 0 < p)
    (h : p*a < p*x ∧ p*x < p*b) : a < x ∧ x < b :=
  ⟨(mul_lt_mul_iff_right₀ hp).mp h.1, (mul_lt_mul_iff_right₀ hp).mp h.2⟩

private theorem rankCase {e : ℕ} (he : e < 6) :
    e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 := by omega

private theorem piece00 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 0 u) (hw : inner p f w)
    (h : reflected ⟨0,1,1⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets0 0 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -2 < s.y ∧ s.y < 0 := by
    apply scaleCut hp
    omega
  have c2 : -2 < s.z ∧ s.z < 0 := by
    apply scaleCut hp
    omega
  have se : s = (⟨0,-1,-1⟩ : V) := by ext <;> dsimp <;> omega
  subst s
  simp only [mul_zero, mul_one, mul_neg] at hx hy hz
  simp [offsets0]
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [order] at hw ⊢ <;> omega

private theorem piece01 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 1 u) (hw : inner p f w)
    (h : reflected ⟨0,1,1⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets0 1 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -2 < s.y ∧ s.y < 0 := by
    apply scaleCut hp
    omega
  have c2 : -2 < s.z ∧ s.z < 0 := by
    apply scaleCut hp
    omega
  have se : s = (⟨0,-1,-1⟩ : V) := by ext <;> dsimp <;> omega
  subst s
  simp only [mul_zero, mul_one, mul_neg] at hx hy hz
  simp [offsets0]
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [order] at hw ⊢ <;> omega

private theorem piece02 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 2 u) (hw : inner p f w)
    (h : reflected ⟨0,1,1⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets0 2 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -2 < s.y ∧ s.y < 0 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 1 := by
    apply scaleCut hp
    omega
  have se : s = (⟨0,-1,0⟩ : V) := by ext <;> dsimp <;> omega
  subst s
  simp only [mul_zero, mul_one, mul_neg] at hx hy hz
  simp [offsets0]
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [order] at hw ⊢ <;> omega

private theorem piece03 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 3 u) (hw : inner p f w)
    (h : reflected ⟨0,1,1⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets0 3 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -2 < s.z ∧ s.z < 0 := by
    apply scaleCut hp
    omega
  have se : s = (⟨0,0,-1⟩ : V) := by ext <;> dsimp <;> omega
  subst s
  simp only [mul_zero, mul_one, mul_neg] at hx hy hz
  simp [offsets0]
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [order] at hw ⊢ <;> omega

private theorem piece04 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 4 u) (hw : inner p f w)
    (h : reflected ⟨0,1,1⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets0 4 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 1 := by
    apply scaleCut hp
    omega
  have se : s = (⟨0,0,0⟩ : V) := by ext <;> dsimp <;> omega
  subst s
  simp only [mul_zero, mul_one, mul_neg] at hx hy hz
  simp [offsets0]
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [order] at hw ⊢ <;> omega

private theorem piece05 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 5 u) (hw : inner p f w)
    (h : reflected ⟨0,1,1⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets0 5 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 1 := by
    apply scaleCut hp
    omega
  have se : s = (⟨0,0,0⟩ : V) := by ext <;> dsimp <;> omega
  subst s
  simp only [mul_zero, mul_one, mul_neg] at hx hy hz
  simp [offsets0]
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [order] at hw ⊢ <;> omega

private theorem piece10 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 0 u) (hw : inner p f w)
    (h : reflected ⟨1,0,1⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets1 0 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -2 < s.x ∧ s.x < 0 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 1 := by
    apply scaleCut hp
    omega
  have se : s = (⟨-1,0,0⟩ : V) := by ext <;> dsimp <;> omega
  subst s
  simp only [mul_zero, mul_one, mul_neg] at hx hy hz
  simp [offsets1]
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [order] at hw ⊢ <;> omega

private theorem piece11 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 1 u) (hw : inner p f w)
    (h : reflected ⟨1,0,1⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets1 1 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 1 := by
    apply scaleCut hp
    omega
  have se : s = (⟨0,0,0⟩ : V) := by ext <;> dsimp <;> omega
  subst s
  simp only [mul_zero, mul_one, mul_neg] at hx hy hz
  simp [offsets1]
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [order] at hw ⊢ <;> omega

private theorem piece12 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 2 u) (hw : inner p f w)
    (h : reflected ⟨1,0,1⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets1 2 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -2 < s.x ∧ s.x < 0 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -2 < s.z ∧ s.z < 0 := by
    apply scaleCut hp
    omega
  have se : s = (⟨-1,0,-1⟩ : V) := by ext <;> dsimp <;> omega
  subst s
  simp only [mul_zero, mul_one, mul_neg] at hx hy hz
  simp [offsets1]
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [order] at hw ⊢ <;> omega

private theorem piece13 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 3 u) (hw : inner p f w)
    (h : reflected ⟨1,0,1⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets1 3 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 1 := by
    apply scaleCut hp
    omega
  have se : s = (⟨0,0,0⟩ : V) := by ext <;> dsimp <;> omega
  subst s
  simp only [mul_zero, mul_one, mul_neg] at hx hy hz
  simp [offsets1]
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [order] at hw ⊢ <;> omega

private theorem piece14 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 4 u) (hw : inner p f w)
    (h : reflected ⟨1,0,1⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets1 4 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -2 < s.x ∧ s.x < 0 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -2 < s.z ∧ s.z < 0 := by
    apply scaleCut hp
    omega
  have se : s = (⟨-1,0,-1⟩ : V) := by ext <;> dsimp <;> omega
  subst s
  simp only [mul_zero, mul_one, mul_neg] at hx hy hz
  simp [offsets1]
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [order] at hw ⊢ <;> omega

private theorem piece15 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 5 u) (hw : inner p f w)
    (h : reflected ⟨1,0,1⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets1 5 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -2 < s.z ∧ s.z < 0 := by
    apply scaleCut hp
    omega
  have se : s = (⟨0,0,-1⟩ : V) := by ext <;> dsimp <;> omega
  subst s
  simp only [mul_zero, mul_one, mul_neg] at hx hy hz
  simp [offsets1]
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [order] at hw ⊢ <;> omega

private theorem piece20 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 0 u) (hw : inner p f w)
    (h : reflected ⟨1,1,0⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets2 0 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 1 := by
    apply scaleCut hp
    omega
  have se : s = (⟨0,0,0⟩ : V) := by ext <;> dsimp <;> omega
  subst s
  simp only [mul_zero, mul_one, mul_neg] at hx hy hz
  simp [offsets2]
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [order] at hw ⊢ <;> omega

private theorem piece21 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 1 u) (hw : inner p f w)
    (h : reflected ⟨1,1,0⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets2 1 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -2 < s.x ∧ s.x < 0 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 1 := by
    apply scaleCut hp
    omega
  have se : s = (⟨-1,0,0⟩ : V) := by ext <;> dsimp <;> omega
  subst s
  simp only [mul_zero, mul_one, mul_neg] at hx hy hz
  simp [offsets2]
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [order] at hw ⊢ <;> omega

private theorem piece22 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 2 u) (hw : inner p f w)
    (h : reflected ⟨1,1,0⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets2 2 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 1 := by
    apply scaleCut hp
    omega
  have se : s = (⟨0,0,0⟩ : V) := by ext <;> dsimp <;> omega
  subst s
  simp only [mul_zero, mul_one, mul_neg] at hx hy hz
  simp [offsets2]
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [order] at hw ⊢ <;> omega

private theorem piece23 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 3 u) (hw : inner p f w)
    (h : reflected ⟨1,1,0⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets2 3 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -2 < s.x ∧ s.x < 0 := by
    apply scaleCut hp
    omega
  have c1 : -2 < s.y ∧ s.y < 0 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 1 := by
    apply scaleCut hp
    omega
  have se : s = (⟨-1,-1,0⟩ : V) := by ext <;> dsimp <;> omega
  subst s
  simp only [mul_zero, mul_one, mul_neg] at hx hy hz
  simp [offsets2]
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [order] at hw ⊢ <;> omega

private theorem piece24 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 4 u) (hw : inner p f w)
    (h : reflected ⟨1,1,0⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets2 4 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -2 < s.y ∧ s.y < 0 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 1 := by
    apply scaleCut hp
    omega
  have se : s = (⟨0,-1,0⟩ : V) := by ext <;> dsimp <;> omega
  subst s
  simp only [mul_zero, mul_one, mul_neg] at hx hy hz
  simp [offsets2]
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [order] at hw ⊢ <;> omega

private theorem piece25 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 5 u) (hw : inner p f w)
    (h : reflected ⟨1,1,0⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets2 5 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -2 < s.x ∧ s.x < 0 := by
    apply scaleCut hp
    omega
  have c1 : -2 < s.y ∧ s.y < 0 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 1 := by
    apply scaleCut hp
    omega
  have se : s = (⟨-1,-1,0⟩ : V) := by ext <;> dsimp <;> omega
  subst s
  simp only [mul_zero, mul_one, mul_neg] at hx hy hz
  simp [offsets2]
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [order] at hw ⊢ <;> omega

private theorem piece30 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 0 u) (hw : inner p f w)
    (h : reflected ⟨1,-1,0⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets3 0 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 1 := by
    apply scaleCut hp
    omega
  have se : s = (⟨0,0,0⟩ : V) := by ext <;> dsimp <;> omega
  subst s
  simp only [mul_zero, mul_one, mul_neg] at hx hy hz
  simp [offsets3]
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [order] at hw ⊢ <;> omega

private theorem piece31 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 1 u) (hw : inner p f w)
    (h : reflected ⟨1,-1,0⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets3 1 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 1 := by
    apply scaleCut hp
    omega
  have se : s = (⟨0,0,0⟩ : V) := by ext <;> dsimp <;> omega
  subst s
  simp only [mul_zero, mul_one, mul_neg] at hx hy hz
  simp [offsets3]
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [order] at hw ⊢ <;> omega

private theorem piece32 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 2 u) (hw : inner p f w)
    (h : reflected ⟨1,-1,0⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets3 2 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 1 := by
    apply scaleCut hp
    omega
  have se : s = (⟨0,0,0⟩ : V) := by ext <;> dsimp <;> omega
  subst s
  simp only [mul_zero, mul_one, mul_neg] at hx hy hz
  simp [offsets3]
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [order] at hw ⊢ <;> omega

private theorem piece33 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 3 u) (hw : inner p f w)
    (h : reflected ⟨1,-1,0⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets3 3 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 1 := by
    apply scaleCut hp
    omega
  have se : s = (⟨0,0,0⟩ : V) := by ext <;> dsimp <;> omega
  subst s
  simp only [mul_zero, mul_one, mul_neg] at hx hy hz
  simp [offsets3]
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [order] at hw ⊢ <;> omega

private theorem piece34 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 4 u) (hw : inner p f w)
    (h : reflected ⟨1,-1,0⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets3 4 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 1 := by
    apply scaleCut hp
    omega
  have se : s = (⟨0,0,0⟩ : V) := by ext <;> dsimp <;> omega
  subst s
  simp only [mul_zero, mul_one, mul_neg] at hx hy hz
  simp [offsets3]
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [order] at hw ⊢ <;> omega

private theorem piece35 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 5 u) (hw : inner p f w)
    (h : reflected ⟨1,-1,0⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets3 5 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 1 := by
    apply scaleCut hp
    omega
  have se : s = (⟨0,0,0⟩ : V) := by ext <;> dsimp <;> omega
  subst s
  simp only [mul_zero, mul_one, mul_neg] at hx hy hz
  simp [offsets3]
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [order] at hw ⊢ <;> omega

private theorem piece400 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 0 u) (hw : inner p 0 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,0⟩ : Tile) ∈ offsets4 0 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -3 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -1 < s.x-s.y+s.z ∧ s.x-s.y+s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece401 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 0 u) (hw : inner p 1 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,1⟩ : Tile) ∈ offsets4 0 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -3 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -1 < s.x-s.y+s.z ∧ s.x-s.y+s.z < 2 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -4 < s.y-s.z ∧ s.y-s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece402 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 0 u) (hw : inner p 2 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,2⟩ : Tile) ∈ offsets4 0 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -3 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -2 < s.x-s.y+s.z ∧ s.x-s.y+s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece403 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 0 u) (hw : inner p 3 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,3⟩ : Tile) ∈ offsets4 0 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -3 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -1 < s.x-s.y+s.z ∧ s.x-s.y+s.z < 2 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -4 < s.y-s.z ∧ s.y-s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece404 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 0 u) (hw : inner p 4 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,4⟩ : Tile) ∈ offsets4 0 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -3 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -2 < s.x-s.y+s.z ∧ s.x-s.y+s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece405 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 0 u) (hw : inner p 5 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,5⟩ : Tile) ∈ offsets4 0 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -3 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -1 < s.x-s.y+s.z ∧ s.x-s.y+s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -4 < s.y-s.z ∧ s.y-s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece40 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 0 u) (hw : inner p f w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets4 0 := by
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl
  · exact piece400 hp hu hw h
  · exact piece401 hp hu hw h
  · exact piece402 hp hu hw h
  · exact piece403 hp hu hw h
  · exact piece404 hp hu hw h
  · exact piece405 hp hu hw h

private theorem piece410 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 1 u) (hw : inner p 0 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,0⟩ : Tile) ∈ offsets4 1 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -4 < s.x ∧ s.x < 0 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -2 < s.x-s.y+s.z ∧ s.x-s.y+s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -3 < s.y-s.z ∧ s.y-s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece411 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 1 u) (hw : inner p 1 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,1⟩ : Tile) ∈ offsets4 1 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -4 < s.x ∧ s.x < 0 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : 0 < s.x-s.y-s.y-s.y+s.z+s.z ∧ s.x-s.y-s.y-s.y+s.z+s.z < 6 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -6 < s.x+s.x+s.z ∧ s.x+s.x+s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c5 : -6 < s.x-s.z ∧ s.x-s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece412 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 1 u) (hw : inner p 2 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,2⟩ : Tile) ∈ offsets4 1 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -4 < s.x ∧ s.x < 0 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -4 < s.x-s.y-s.y+s.z ∧ s.x-s.y-s.y+s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -2 < s.x+s.z ∧ s.x+s.z < 2 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece413 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 1 u) (hw : inner p 3 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,3⟩ : Tile) ∈ offsets4 1 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -4 < s.x ∧ s.x < 0 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : 0 < s.x-s.y-s.y-s.y+s.z+s.z ∧ s.x-s.y-s.y-s.y+s.z+s.z < 6 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -6 < s.x+s.x+s.z ∧ s.x+s.x+s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece414 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 1 u) (hw : inner p 4 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,4⟩ : Tile) ∈ offsets4 1 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -4 < s.x ∧ s.x < 0 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -4 < s.x-s.y-s.y+s.z ∧ s.x-s.y-s.y+s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -2 < s.x+s.z ∧ s.x+s.z < 2 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece415 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 1 u) (hw : inner p 5 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,5⟩ : Tile) ∈ offsets4 1 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -4 < s.x ∧ s.x < 0 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -2 < s.x-s.y+s.z ∧ s.x-s.y+s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -4 < s.y-s.z ∧ s.y-s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece41 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 1 u) (hw : inner p f w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets4 1 := by
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl
  · exact piece410 hp hu hw h
  · exact piece411 hp hu hw h
  · exact piece412 hp hu hw h
  · exact piece413 hp hu hw h
  · exact piece414 hp hu hw h
  · exact piece415 hp hu hw h

private theorem piece420 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 2 u) (hw : inner p 0 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,0⟩ : Tile) ∈ offsets4 2 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -3 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -1 < s.x-s.y+s.z ∧ s.x-s.y+s.z < 2 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -3 < s.y-s.z ∧ s.y-s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece421 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 2 u) (hw : inner p 1 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,1⟩ : Tile) ∈ offsets4 2 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -3 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : 0 < s.x-s.y-s.y+s.z ∧ s.x-s.y-s.y+s.z < 4 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -2 < s.x+s.z ∧ s.x+s.z < 2 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece422 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 2 u) (hw : inner p 2 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,2⟩ : Tile) ∈ offsets4 2 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -3 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -3 < s.x-s.y-s.y-s.y+s.z+s.z ∧ s.x-s.y-s.y-s.y+s.z+s.z < 3 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -3 < s.x+s.x+s.z ∧ s.x+s.x+s.z < 3 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece423 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 2 u) (hw : inner p 3 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,3⟩ : Tile) ∈ offsets4 2 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -3 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : 0 < s.x-s.y-s.y+s.z ∧ s.x-s.y-s.y+s.z < 4 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -2 < s.x+s.z ∧ s.x+s.z < 2 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece424 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 2 u) (hw : inner p 4 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,4⟩ : Tile) ∈ offsets4 2 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -3 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -3 < s.x-s.y-s.y-s.y+s.z+s.z ∧ s.x-s.y-s.y-s.y+s.z+s.z < 3 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -3 < s.x+s.x+s.z ∧ s.x+s.x+s.z < 3 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece425 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 2 u) (hw : inner p 5 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,5⟩ : Tile) ∈ offsets4 2 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -3 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -1 < s.x-s.y+s.z ∧ s.x-s.y+s.z < 2 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -4 < s.y-s.z ∧ s.y-s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece42 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 2 u) (hw : inner p f w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets4 2 := by
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl
  · exact piece420 hp hu hw h
  · exact piece421 hp hu hw h
  · exact piece422 hp hu hw h
  · exact piece423 hp hu hw h
  · exact piece424 hp hu hw h
  · exact piece425 hp hu hw h

private theorem piece430 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 3 u) (hw : inner p 0 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,0⟩ : Tile) ∈ offsets4 3 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -4 < s.x ∧ s.x < 0 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -2 < s.x-s.y+s.z ∧ s.x-s.y+s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -3 < s.y-s.z ∧ s.y-s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece431 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 3 u) (hw : inner p 1 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,1⟩ : Tile) ∈ offsets4 3 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -4 < s.x ∧ s.x < 0 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : 0 < s.x-s.y-s.y-s.y+s.z+s.z ∧ s.x-s.y-s.y-s.y+s.z+s.z < 6 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -6 < s.x+s.x+s.z ∧ s.x+s.x+s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece432 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 3 u) (hw : inner p 2 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,2⟩ : Tile) ∈ offsets4 3 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -4 < s.x ∧ s.x < 0 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -4 < s.x-s.y-s.y+s.z ∧ s.x-s.y-s.y+s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -2 < s.x+s.z ∧ s.x+s.z < 2 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece433 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 3 u) (hw : inner p 3 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,3⟩ : Tile) ∈ offsets4 3 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -4 < s.x ∧ s.x < 0 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : 0 < s.x-s.y-s.y-s.y+s.z+s.z ∧ s.x-s.y-s.y-s.y+s.z+s.z < 6 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -6 < s.x+s.x+s.z ∧ s.x+s.x+s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece434 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 3 u) (hw : inner p 4 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,4⟩ : Tile) ∈ offsets4 3 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -4 < s.x ∧ s.x < 0 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -4 < s.x-s.y-s.y+s.z ∧ s.x-s.y-s.y+s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -2 < s.x+s.z ∧ s.x+s.z < 2 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece435 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 3 u) (hw : inner p 5 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,5⟩ : Tile) ∈ offsets4 3 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -4 < s.x ∧ s.x < 0 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -2 < s.x-s.y+s.z ∧ s.x-s.y+s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -4 < s.y-s.z ∧ s.y-s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece43 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 3 u) (hw : inner p f w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets4 3 := by
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl
  · exact piece430 hp hu hw h
  · exact piece431 hp hu hw h
  · exact piece432 hp hu hw h
  · exact piece433 hp hu hw h
  · exact piece434 hp hu hw h
  · exact piece435 hp hu hw h

private theorem piece440 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 4 u) (hw : inner p 0 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,0⟩ : Tile) ∈ offsets4 4 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -3 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -1 < s.x-s.y+s.z ∧ s.x-s.y+s.z < 2 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -3 < s.y-s.z ∧ s.y-s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece441 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 4 u) (hw : inner p 1 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,1⟩ : Tile) ∈ offsets4 4 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -3 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : 0 < s.x-s.y-s.y+s.z ∧ s.x-s.y-s.y+s.z < 4 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -2 < s.x+s.z ∧ s.x+s.z < 2 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece442 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 4 u) (hw : inner p 2 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,2⟩ : Tile) ∈ offsets4 4 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -3 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -3 < s.x-s.y-s.y-s.y+s.z+s.z ∧ s.x-s.y-s.y-s.y+s.z+s.z < 3 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -3 < s.x+s.x+s.z ∧ s.x+s.x+s.z < 3 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece443 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 4 u) (hw : inner p 3 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,3⟩ : Tile) ∈ offsets4 4 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -3 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : 0 < s.x-s.y-s.y+s.z ∧ s.x-s.y-s.y+s.z < 4 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -2 < s.x+s.z ∧ s.x+s.z < 2 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece444 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 4 u) (hw : inner p 4 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,4⟩ : Tile) ∈ offsets4 4 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -3 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -3 < s.x-s.y-s.y-s.y+s.z+s.z ∧ s.x-s.y-s.y-s.y+s.z+s.z < 3 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -3 < s.x+s.x+s.z ∧ s.x+s.x+s.z < 3 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c5 : -7 < s.x-s.z ∧ s.x-s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece445 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 4 u) (hw : inner p 5 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,5⟩ : Tile) ∈ offsets4 4 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -3 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -1 < s.x-s.y+s.z ∧ s.x-s.y+s.z < 2 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -4 < s.y-s.z ∧ s.y-s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece44 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 4 u) (hw : inner p f w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets4 4 := by
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl
  · exact piece440 hp hu hw h
  · exact piece441 hp hu hw h
  · exact piece442 hp hu hw h
  · exact piece443 hp hu hw h
  · exact piece444 hp hu hw h
  · exact piece445 hp hu hw h

private theorem piece450 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 5 u) (hw : inner p 0 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,0⟩ : Tile) ∈ offsets4 5 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -4 < s.x ∧ s.x < 0 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -1 < s.x-s.y+s.z ∧ s.x-s.y+s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -3 < s.y-s.z ∧ s.y-s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece451 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 5 u) (hw : inner p 1 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,1⟩ : Tile) ∈ offsets4 5 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -4 < s.x ∧ s.x < 0 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -1 < s.x-s.y+s.z ∧ s.x-s.y+s.z < 2 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece452 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 5 u) (hw : inner p 2 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,2⟩ : Tile) ∈ offsets4 5 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -4 < s.x ∧ s.x < 0 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -2 < s.x-s.y+s.z ∧ s.x-s.y+s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -3 < s.y-s.z ∧ s.y-s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece453 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 5 u) (hw : inner p 3 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,3⟩ : Tile) ∈ offsets4 5 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -4 < s.x ∧ s.x < 0 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -1 < s.x-s.y+s.z ∧ s.x-s.y+s.z < 2 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece454 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 5 u) (hw : inner p 4 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,4⟩ : Tile) ∈ offsets4 5 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -4 < s.x ∧ s.x < 0 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -2 < s.x-s.y+s.z ∧ s.x-s.y+s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -3 < s.y-s.z ∧ s.y-s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece455 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 5 u) (hw : inner p 5 w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,5⟩ : Tile) ∈ offsets4 5 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -4 < s.x ∧ s.x < 0 := by
    apply scaleCut hp
    omega
  have c1 : -1 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -1 < s.x-s.y+s.z ∧ s.x-s.y+s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets4] at *
  omega

private theorem piece45 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 5 u) (hw : inner p f w)
    (h : reflected ⟨1,0,-1⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets4 5 := by
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl
  · exact piece450 hp hu hw h
  · exact piece451 hp hu hw h
  · exact piece452 hp hu hw h
  · exact piece453 hp hu hw h
  · exact piece454 hp hu hw h
  · exact piece455 hp hu hw h

private theorem piece500 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 0 u) (hw : inner p 0 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,0⟩ : Tile) ∈ offsets5 0 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -3 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -3 < s.x+s.x+s.x-s.y-s.z-s.z ∧ s.x+s.x+s.x-s.y-s.z-s.z < 3 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -3 < s.y+s.y+s.z ∧ s.y+s.y+s.z < 3 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece501 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 0 u) (hw : inner p 1 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,1⟩ : Tile) ∈ offsets5 0 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -3 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -3 < s.x+s.x+s.x-s.y-s.z-s.z ∧ s.x+s.x+s.x-s.y-s.z-s.z < 3 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -3 < s.y+s.y+s.z ∧ s.y+s.y+s.z < 3 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece502 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 0 u) (hw : inner p 2 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,2⟩ : Tile) ∈ offsets5 0 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -3 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -2 < s.x-s.y-s.z ∧ s.x-s.y-s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -3 < s.x-s.z ∧ s.x-s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece503 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 0 u) (hw : inner p 3 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,3⟩ : Tile) ∈ offsets5 0 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -3 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -2 < s.x-s.y-s.z ∧ s.x-s.y-s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -4 < s.x-s.z ∧ s.x-s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece504 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 0 u) (hw : inner p 4 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,4⟩ : Tile) ∈ offsets5 0 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -3 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -4 < s.x+s.x-s.y-s.z ∧ s.x+s.x-s.y-s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -2 < s.y+s.z ∧ s.y+s.z < 2 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece505 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 0 u) (hw : inner p 5 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,5⟩ : Tile) ∈ offsets5 0 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -3 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -4 < s.x+s.x-s.y-s.z ∧ s.x+s.x-s.y-s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -2 < s.y+s.z ∧ s.y+s.z < 2 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece50 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 0 u) (hw : inner p f w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets5 0 := by
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl
  · exact piece500 hp hu hw h
  · exact piece501 hp hu hw h
  · exact piece502 hp hu hw h
  · exact piece503 hp hu hw h
  · exact piece504 hp hu hw h
  · exact piece505 hp hu hw h

private theorem piece510 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 1 u) (hw : inner p 0 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,0⟩ : Tile) ∈ offsets5 1 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -3 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -3 < s.x+s.x+s.x-s.y-s.z-s.z ∧ s.x+s.x+s.x-s.y-s.z-s.z < 3 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -3 < s.y+s.y+s.z ∧ s.y+s.y+s.z < 3 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece511 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 1 u) (hw : inner p 1 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,1⟩ : Tile) ∈ offsets5 1 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -3 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -3 < s.x+s.x+s.x-s.y-s.z-s.z ∧ s.x+s.x+s.x-s.y-s.z-s.z < 3 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -3 < s.y+s.y+s.z ∧ s.y+s.y+s.z < 3 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c5 : -7 < s.y-s.z ∧ s.y-s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece512 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 1 u) (hw : inner p 2 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,2⟩ : Tile) ∈ offsets5 1 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -3 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -2 < s.x-s.y-s.z ∧ s.x-s.y-s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -3 < s.x-s.z ∧ s.x-s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece513 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 1 u) (hw : inner p 3 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,3⟩ : Tile) ∈ offsets5 1 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -3 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -2 < s.x-s.y-s.z ∧ s.x-s.y-s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -7 < s.y-s.z ∧ s.y-s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece514 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 1 u) (hw : inner p 4 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,4⟩ : Tile) ∈ offsets5 1 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -3 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -4 < s.x+s.x-s.y-s.z ∧ s.x+s.x-s.y-s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -2 < s.y+s.z ∧ s.y+s.z < 2 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece515 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 1 u) (hw : inner p 5 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,5⟩ : Tile) ∈ offsets5 1 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -3 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -4 < s.x+s.x-s.y-s.z ∧ s.x+s.x-s.y-s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -2 < s.y+s.z ∧ s.y+s.z < 2 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece51 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 1 u) (hw : inner p f w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets5 1 := by
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl
  · exact piece510 hp hu hw h
  · exact piece511 hp hu hw h
  · exact piece512 hp hu hw h
  · exact piece513 hp hu hw h
  · exact piece514 hp hu hw h
  · exact piece515 hp hu hw h

private theorem piece520 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 2 u) (hw : inner p 0 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,0⟩ : Tile) ∈ offsets5 2 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -3 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -1 < s.x-s.y-s.z ∧ s.x-s.y-s.z < 2 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece521 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 2 u) (hw : inner p 1 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,1⟩ : Tile) ∈ offsets5 2 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -3 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -1 < s.x-s.y-s.z ∧ s.x-s.y-s.z < 2 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece522 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 2 u) (hw : inner p 2 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,2⟩ : Tile) ∈ offsets5 2 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -3 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -1 < s.x-s.y-s.z ∧ s.x-s.y-s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece523 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 2 u) (hw : inner p 3 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,3⟩ : Tile) ∈ offsets5 2 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -3 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -1 < s.x-s.y-s.z ∧ s.x-s.y-s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -4 < s.x-s.z ∧ s.x-s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece524 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 2 u) (hw : inner p 4 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,4⟩ : Tile) ∈ offsets5 2 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -3 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -2 < s.x-s.y-s.z ∧ s.x-s.y-s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -4 < s.x-s.z ∧ s.x-s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece525 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 2 u) (hw : inner p 5 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,5⟩ : Tile) ∈ offsets5 2 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -3 < s.y ∧ s.y < 1 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -2 < s.x-s.y-s.z ∧ s.x-s.y-s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -4 < s.x-s.z ∧ s.x-s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece52 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 2 u) (hw : inner p f w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets5 2 := by
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl
  · exact piece520 hp hu hw h
  · exact piece521 hp hu hw h
  · exact piece522 hp hu hw h
  · exact piece523 hp hu hw h
  · exact piece524 hp hu hw h
  · exact piece525 hp hu hw h

private theorem piece530 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 3 u) (hw : inner p 0 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,0⟩ : Tile) ∈ offsets5 3 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -4 < s.y ∧ s.y < 0 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -1 < s.x-s.y-s.z ∧ s.x-s.y-s.z < 2 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -3 < s.x-s.z ∧ s.x-s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece531 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 3 u) (hw : inner p 1 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,1⟩ : Tile) ∈ offsets5 3 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -4 < s.y ∧ s.y < 0 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -1 < s.x-s.y-s.z ∧ s.x-s.y-s.z < 2 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -3 < s.x-s.z ∧ s.x-s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece532 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 3 u) (hw : inner p 2 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,2⟩ : Tile) ∈ offsets5 3 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -4 < s.y ∧ s.y < 0 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -1 < s.x-s.y-s.z ∧ s.x-s.y-s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -3 < s.x-s.z ∧ s.x-s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece533 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 3 u) (hw : inner p 3 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,3⟩ : Tile) ∈ offsets5 3 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -4 < s.y ∧ s.y < 0 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -1 < s.x-s.y-s.z ∧ s.x-s.y-s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece534 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 3 u) (hw : inner p 4 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,4⟩ : Tile) ∈ offsets5 3 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -4 < s.y ∧ s.y < 0 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -2 < s.x-s.y-s.z ∧ s.x-s.y-s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece535 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 3 u) (hw : inner p 5 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,5⟩ : Tile) ∈ offsets5 3 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -4 < s.y ∧ s.y < 0 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -2 < s.x-s.y-s.z ∧ s.x-s.y-s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece53 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 3 u) (hw : inner p f w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets5 3 := by
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl
  · exact piece530 hp hu hw h
  · exact piece531 hp hu hw h
  · exact piece532 hp hu hw h
  · exact piece533 hp hu hw h
  · exact piece534 hp hu hw h
  · exact piece535 hp hu hw h

private theorem piece540 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 4 u) (hw : inner p 0 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,0⟩ : Tile) ∈ offsets5 4 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -4 < s.y ∧ s.y < 0 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : 0 < s.x+s.x-s.y-s.z ∧ s.x+s.x-s.y-s.z < 4 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -2 < s.y+s.z ∧ s.y+s.z < 2 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece541 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 4 u) (hw : inner p 1 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,1⟩ : Tile) ∈ offsets5 4 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -4 < s.y ∧ s.y < 0 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : 0 < s.x+s.x-s.y-s.z ∧ s.x+s.x-s.y-s.z < 4 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -2 < s.y+s.z ∧ s.y+s.z < 2 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece542 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 4 u) (hw : inner p 2 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,2⟩ : Tile) ∈ offsets5 4 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -4 < s.y ∧ s.y < 0 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -1 < s.x-s.y-s.z ∧ s.x-s.y-s.z < 2 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -6 < s.y-s.z ∧ s.y-s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece543 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 4 u) (hw : inner p 3 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,3⟩ : Tile) ∈ offsets5 4 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -4 < s.y ∧ s.y < 0 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -1 < s.x-s.y-s.z ∧ s.x-s.y-s.z < 2 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -4 < s.x-s.z ∧ s.x-s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece544 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 4 u) (hw : inner p 4 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,4⟩ : Tile) ∈ offsets5 4 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -4 < s.y ∧ s.y < 0 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -6 < s.x+s.x+s.x-s.y-s.z-s.z ∧ s.x+s.x+s.x-s.y-s.z-s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -6 < s.y+s.y+s.z ∧ s.y+s.y+s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c5 : -6 < s.y-s.z ∧ s.y-s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece545 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 4 u) (hw : inner p 5 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,5⟩ : Tile) ∈ offsets5 4 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -4 < s.y ∧ s.y < 0 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -6 < s.x+s.x+s.x-s.y-s.z-s.z ∧ s.x+s.x+s.x-s.y-s.z-s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -6 < s.y+s.y+s.z ∧ s.y+s.y+s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece54 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 4 u) (hw : inner p f w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets5 4 := by
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl
  · exact piece540 hp hu hw h
  · exact piece541 hp hu hw h
  · exact piece542 hp hu hw h
  · exact piece543 hp hu hw h
  · exact piece544 hp hu hw h
  · exact piece545 hp hu hw h

private theorem piece550 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 5 u) (hw : inner p 0 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,0⟩ : Tile) ∈ offsets5 5 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -4 < s.y ∧ s.y < 0 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : 0 < s.x+s.x-s.y-s.z ∧ s.x+s.x-s.y-s.z < 4 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -2 < s.y+s.z ∧ s.y+s.z < 2 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece551 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 5 u) (hw : inner p 1 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,1⟩ : Tile) ∈ offsets5 5 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -4 < s.y ∧ s.y < 0 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : 0 < s.x+s.x-s.y-s.z ∧ s.x+s.x-s.y-s.z < 4 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -2 < s.y+s.z ∧ s.y+s.z < 2 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece552 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 5 u) (hw : inner p 2 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,2⟩ : Tile) ∈ offsets5 5 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -4 < s.y ∧ s.y < 0 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -1 < s.x-s.y-s.z ∧ s.x-s.y-s.z < 2 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -3 < s.x-s.z ∧ s.x-s.z < 1 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece553 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 5 u) (hw : inner p 3 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,3⟩ : Tile) ∈ offsets5 5 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -4 < s.y ∧ s.y < 0 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -1 < s.x-s.y-s.z ∧ s.x-s.y-s.z < 2 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -4 < s.x-s.z ∧ s.x-s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece554 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 5 u) (hw : inner p 4 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,4⟩ : Tile) ∈ offsets5 5 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -4 < s.y ∧ s.y < 0 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -6 < s.x+s.x+s.x-s.y-s.z-s.z ∧ s.x+s.x+s.x-s.y-s.z-s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -6 < s.y+s.y+s.z ∧ s.y+s.y+s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece555 {p : ℤ} {u w s : V} (hp : 0 < p)
    (hu : inner p 5 u) (hw : inner p 5 w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,5⟩ : Tile) ∈ offsets5 5 := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
  have c0 : -1 < s.x ∧ s.x < 1 := by
    apply scaleCut hp
    omega
  have c1 : -4 < s.y ∧ s.y < 0 := by
    apply scaleCut hp
    omega
  have c2 : -1 < s.z ∧ s.z < 4 := by
    apply scaleCut hp
    omega
  have c3 : -6 < s.x+s.x+s.x-s.y-s.z-s.z ∧ s.x+s.x+s.x-s.y-s.z-s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  have c4 : -6 < s.y+s.y+s.z ∧ s.y+s.y+s.z < 0 := by
    apply scaleCut hp
    simp only [mul_add, mul_sub]
    omega
  clear hu hw hx hy hz h
  cases s
  simp [offsets5] at *
  omega

private theorem piece55 {p : ℤ} {u w s : V} {f : ℕ} (hf : f < 6) (hp : 0 < p)
    (hu : inner p 5 u) (hw : inner p f w)
    (h : reflected ⟨0,1,-1⟩ u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets5 5 := by
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl
  · exact piece550 hp hu hw h
  · exact piece551 hp hu hw h
  · exact piece552 hp hu hw h
  · exact piece553 hp hu hw h
  · exact piece554 hp hu hw h
  · exact piece555 hp hu hw h

theorem shapes {p : ℤ} {d u w s : V} {e f : ℕ} (hp : 0 < p) (hd : d ∈ dirs)
    (he : e < 6) (hf : f < 6) (hu : inner p e u) (hw : inner p f w)
    (h : reflected d u = add (sm p s) w) : (⟨s,f⟩ : Tile) ∈ offsets d e := by
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases rankCase he with rfl|rfl|rfl|rfl|rfl|rfl
  · exact piece00 hf hp hu hw h
  · exact piece01 hf hp hu hw h
  · exact piece02 hf hp hu hw h
  · exact piece03 hf hp hu hw h
  · exact piece04 hf hp hu hw h
  · exact piece05 hf hp hu hw h
  · exact piece10 hf hp hu hw h
  · exact piece11 hf hp hu hw h
  · exact piece12 hf hp hu hw h
  · exact piece13 hf hp hu hw h
  · exact piece14 hf hp hu hw h
  · exact piece15 hf hp hu hw h
  · exact piece20 hf hp hu hw h
  · exact piece21 hf hp hu hw h
  · exact piece22 hf hp hu hw h
  · exact piece23 hf hp hu hw h
  · exact piece24 hf hp hu hw h
  · exact piece25 hf hp hu hw h
  · exact piece30 hf hp hu hw h
  · exact piece31 hf hp hu hw h
  · exact piece32 hf hp hu hw h
  · exact piece33 hf hp hu hw h
  · exact piece34 hf hp hu hw h
  · exact piece35 hf hp hu hw h
  · exact piece40 hf hp hu hw h
  · exact piece41 hf hp hu hw h
  · exact piece42 hf hp hu hw h
  · exact piece43 hf hp hu hw h
  · exact piece44 hf hp hu hw h
  · exact piece45 hf hp hu hw h
  · exact piece50 hf hp hu hw h
  · exact piece51 hf hp hu hw h
  · exact piece52 hf hp hu hw h
  · exact piece53 hf hp hu hw h
  · exact piece54 hf hp hu hw h
  · exact piece55 hf hp hu hw h

#print axioms shapes

end Cube.Tiles
