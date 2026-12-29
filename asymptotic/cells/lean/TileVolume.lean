import TileBase

/-!
One tetrahedral cell. Start with weakly ordered triples and leave space
between coordinates for independent shifts, then apply 00sodj's spread.
-/

namespace Cube.Tiles
open Finset

namespace Cell

abbrev Key := ℕ × ℕ × ℕ

def grid (s : ℕ) : Finset Key := range s ×ˢ (range s ×ˢ range s)

def keys (s : ℕ) : Finset Key :=
  (grid s).filter fun i => i.1 ≤ i.2.1 ∧ i.2.1 ≤ i.2.2

def perm (e : ℕ) (v : Key) : Key :=
  match e with
  | 0 => v
  | 1 => (v.1, v.2.2, v.2.1)
  | 2 => (v.2.1, v.1, v.2.2)
  | 3 => (v.2.1, v.2.2, v.1)
  | 4 => (v.2.2, v.1, v.2.1)
  | _ => (v.2.2, v.2.1, v.1)

theorem size (s : ℕ) : s^3 ≤ 6 * (keys s).card := by
  let f : ℕ × Key → Key := fun q => perm q.1 q.2
  have cover : grid s ⊆ (range 6 ×ˢ keys s).image f := by
    have put {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z) (hz : z < s)
        (e : ℕ) (he : e < 6) : perm e (x,y,z) ∈ (range 6 ×ˢ keys s).image f := by
      refine mem_image.mpr ⟨(e,x,y,z), ?_, rfl⟩
      simp only [keys, grid, mem_product, mem_range, mem_filter]
      exact ⟨he, ⟨⟨by omega, by omega, hz⟩, hxy, hyz⟩⟩
    rintro ⟨x,y,z⟩ hv
    simp only [grid, mem_product, mem_range] at hv
    obtain ⟨hx,hy,hz⟩ := hv
    rcases le_total x y with hxy|hyx
    · rcases le_total y z with hyz|hzy
      · exact put hxy hyz hz 0 (by decide)
      rcases le_total x z with hxz|hzx
      · exact put hxz hzy hy 1 (by decide)
      · exact put hzx hxy hy 3 (by decide)
    · rcases le_total x z with hxz|hzx
      · exact put hyx hxz hz 2 (by decide)
      rcases le_total y z with hyz|hzy
      · exact put hyz hzx hx 4 (by decide)
      · exact put hzy hyx hx 5 (by decide)
  have bound := (card_le_card cover).trans card_image_le
  simp only [grid, card_product, card_range] at bound
  rwa [show s^3 = s*(s*s) by ring]

def co (v : Key) : V := ⟨v.1, v.2.1, v.2.2⟩

/-- Leave two shift widths between successive ranks. -/
def base (e h : ℕ) (i : Key) : V :=
  co (perm e (i.1+h+1, i.2.1+3*h+1, i.2.2+5*h+1))

theorem base_inj (h : ℕ) {e : ℕ} (he : e < 6) : Function.Injective (base e h) := by
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩ hxy
  interval_cases e <;>
    simp [base,perm,co] at hxy ⊢ <;> omega

theorem base_inner {e s h : ℕ} (he : e < 6)
    {i j : Key} (hi : i ∈ keys s) (hj : j ∈ grid h) :
    inner (↑(s+10*h : ℕ)) e (add (base e h i) (co j)) := by
  simp only [keys, grid, mem_filter, mem_product, mem_range] at hi hj
  interval_cases e <;>
    simp only [inner, add, base, co, perm, order] <;> omega

/-- Fractional location within a cell, scaled by p. -/
def rem (M : ℕ) (a i : ℤ) : ℤ := M * (a / M + i) - a

theorem rem_bounds {M : ℕ} (hm : 0 < M) (a i : ℤ) :
    (M : ℤ) * (i-1) < rem M a i ∧ rem M a i ≤ (M : ℤ) * i := by
  have h : 0 < (M : ℤ) := by omega
  have h₁ := Int.emod_nonneg a h.ne'
  have h₂ := Int.emod_lt_of_pos a h
  have h₃ := Int.emod_add_mul_ediv a M
  unfold rem
  constructor <;> linarith only [h₁, h₂, h₃]

theorem rem_order {M : ℕ} (hm : 0 < M) (a b : ℤ) {i j : ℤ} (hij : i < j) :
    rem M a i < rem M b j := by
  have h := Int.mul_le_mul_of_nonneg_left (by omega : i ≤ j-1) (Int.natCast_nonneg M)
  exact lt_of_le_of_lt ((rem_bounds hm a i).2.trans h) (rem_bounds hm b j).1

theorem rem_inside {M s p : ℕ} (hm : 0 < M) (hs : M*s ≤ p)
    (a : ℤ) {i : ℤ} (hi : 0 < i) (hi' : i < s) :
    0 < rem M a i ∧ rem M a i < p := by
  have hiM := Int.mul_nonneg (Int.natCast_nonneg M) (by omega : 0 ≤ i-1)
  have hsM := Int.mul_lt_mul_of_pos_left hi' (show 0 < (M : ℤ) by omega)
  exact ⟨lt_of_le_of_lt hiM (rem_bounds hm a i).1,
    lt_of_le_of_lt (rem_bounds hm a i).2 (lt_of_lt_of_le hsM (by exact_mod_cast hs))⟩

def corner (M p : ℕ) (C : V) (t : Tile) : V :=
  let a := sm p (sub t.a C)
  ⟨a.x / M, a.y / M, a.z / M⟩

theorem placed {M s p : ℕ} (hm : 0 < M) (hs : M*s ≤ p)
    (C : V) (t : Tile) (he : t.e < 6) (u : V) (hu : inner s t.e u) :
    inside M p C t (add (corner M p C t) u) := by
  let a := sm p (sub t.a C)
  obtain ⟨x₀,x₁,y₀,y₁,z₀,z₁,o⟩ := hu
  obtain ⟨hx,hx'⟩ := rem_inside hm hs a.x x₀ x₁
  obtain ⟨hy,hy'⟩ := rem_inside hm hs a.y y₀ y₁
  obtain ⟨hz,hz'⟩ := rem_inside hm hs a.z z₀ z₁
  change inner p t.e ⟨rem M a.x u.x, rem M a.y u.y, rem M a.z u.z⟩
  refine ⟨hx,hx',hy,hy',hz,hz',?_⟩
  generalize t.e = e at he o ⊢
  interval_cases e <;> simp only [order] at o ⊢ <;>
    exact ⟨rem_order hm _ _ o.1, rem_order hm _ _ o.2⟩

variable {p : ℕ} [Fact p.Prime]

theorem anchor_inj {e s h : ℕ} (he : e < 6) (hh : 0 < h) (hs : s+10*h ≤ p)
    (A : V) :
    Set.InjOn (fun i => reduce p (add A (base e h i))) ↑(keys s) := by
  intro a ha b hb hab
  have cancel (i : Key) :
      reduce p (add A (base e h i)) = shift (reduce p (base e h i)) (reduce p A) := by
    apply Pt.ext <;> simp [reduce, add, shift, add_comm]
  simp only [cancel] at hab
  have eq := move_inj (reduce p A) hab
  have h0 : ((0,0,0) : Key) ∈ grid h := by simp [grid,hh]
  have small (i : Key) (hi : i ∈ keys s) : inner (↑(s+10*h : ℕ)) e (base e h i) := by
    simpa [add, co] using base_inner he hi h0
  obtain ⟨x₀,x₁,y₀,y₁,z₀,z₁,_⟩ := small a ha
  obtain ⟨u₀,u₁,v₀,v₁,w₀,w₁,_⟩ := small b hb
  apply base_inj h he
  exact Pt.ext (int_eq _ _ x₀.le (by omega) u₀.le (by omega) (congrArg Pt.x eq))
    (int_eq _ _ y₀.le (by omega) v₀.le (by omega) (congrArg Pt.y eq))
    (int_eq _ _ z₀.le (by omega) w₀.le (by omega) (congrArg Pt.z eq))

end Cell
open Cell

/-- Finite lower estimate in a single oriented cell, uniformly in its position. -/
theorem one_cell {M p h H s : ℕ} [Fact p.Prime] (C : V) (t : Tile) (k : ZMod p)
    (hM : 0 < M) (he : t.e < 6) (ht : (2 : ZMod p) ≠ 0) (hk : ¬IsSquare k)
    (hh : 0 < h) (hw : p^2 ≤ h^3) (hH : 5*H^2 ≤ p) (hs : M*(s+10*h) ≤ p) :
    ∃ S : Finset V, (∀ X ∈ S, inside M p C t X ∧ Q (reduce p X) = k) ∧
      H*s^3 ≤ 6*H*p*S.card + 6*p^3 := by
  let A := corner M p C t
  let f := fun i => reduce p (add A (Cell.base t.e h i))
  let D := (keys s).image f
  let g : Cell.Key × Cell.Key → V :=
    fun z => add A (add (Cell.base t.e h z.1) (co z.2))
  let Y := (keys s ×ˢ Cell.grid h).image g
  let T := Y.image (reduce p)
  let S := Y.filter fun X => Q (reduce p X) = k
  have hs' : s+10*h ≤ p := (Nat.le_mul_of_pos_left _ hM).trans hs
  have hsize : s^3 ≤ 6*D.card := by
    unfold D f
    rw [card_image_iff.mpr (anchor_inj he hh hs' A)]
    exact Cell.size s
  have hW : p^2 ≤ (shifts p h).card := by
    rw [shifts_card (show h ≤ p by omega)]
    exact hw
  have hshift : ∀ P ∈ D, ∀ U ∈ shifts p h, shift P U ∈ T := by
    intro P hP U hU
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hP
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hU
    refine mem_image.mpr ⟨g (i,j), mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩, ?_⟩
    apply Pt.ext <;> simp [f,g,reduce,add,co,shift,add_assoc]
  have hT : (surface k ∩ T).card ≤ S.card := by
    refine le_trans (card_le_card (t := S.image (reduce p)) ?_) card_image_le
    intro P hP
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hP
    obtain ⟨X,hX,rfl⟩ := mem_image.mp h₂
    exact mem_image.mpr ⟨X, mem_filter.mpr ⟨hX,(mem_surface k).mp h₁⟩, rfl⟩
  refine ⟨S, ?_, ?_⟩
  · intro X hX
    obtain ⟨hy,hk'⟩ := mem_filter.mp hX
    obtain ⟨⟨i,j⟩,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨hi,hj⟩ := mem_product.mp hz
    exact ⟨placed hM hs C t he _ (base_inner he hi hj),hk'⟩
  · have hspread := spread k D (shifts p h) T ht hk hW hH hshift
    have hb := Nat.mul_le_mul_left H hsize
    have hc := Nat.mul_le_mul_left (H*p) hT
    linarith only [hb,hc,hspread]

end Cube.Tiles

#print axioms Cube.Tiles.one_cell
