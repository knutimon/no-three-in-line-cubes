import Normal

/-!
The gain from the quarter boxes, before paying for the deleted points.
We extend 00sodj's extra-corner count on Umit Kaan Usta's surface.
-/

namespace Cube
open Finset

/-- The two types of eligible sources are mutually exclusive. A reflected
quarter point always has the required type and did not previously give a tip. -/
private theorem split_tip :
    ∀ a b c d x y : Bool,
    (a = true → b = false) →
    (x = true → a = true ∧ c = false) →
    (y = true → b = true ∧ d = false) →
    ((a && (c || x)) || (b && (d || y))).toNat =
      ((a && c) || (b && d)).toNat + (x.toNat + y.toNat) := by decide +kernel

variable {p : ℕ} [Fact p.Prime] (r : ℕ)

private theorem bonus_split (hr : 11*r ≤ p) (P : Pt (ZMod p)) :
    (bonusBit r P).toNat = (extra r P).toNat +
      ((decide (N₁ P ∈ quarter p r)).toNat + (decide (N₂ P ∈ quarter p r)).toNat) := by
  unfold bonusBit emptyHere extra
  apply split_tip
  · intro hx
    simp only [Mask.xok, Bool.and_eq_true, Bool.not_eq_true'] at hx
    simp [Mask.yok,hx.1.1]
  · intro hx
    obtain ⟨hm,ha,_⟩ := quarterFacts r hr (of_decide_eq_true hx)
    rw [N₁_twice] at ha
    exact ⟨ha, by rw [hm]; rfl⟩
  · intro hy
    obtain ⟨hm,_,hb,_⟩ := quarterFacts r hr (of_decide_eq_true hy)
    rw [N₂_twice] at hb
    exact ⟨hb, by rw [hm]; rfl⟩

private theorem quarter_sum (k : ZMod p) (N : Pt (ZMod p) → Pt (ZMod p))
    (hN : Function.Involutive N) (hQ : ∀ P, Q (N P) = Q P) :
    (∑ P ∈ surface k, (decide (N P ∈ quarter p r)).toNat) =
      (surface k ∩ quarter p r).card := by
  calc
    _ = ∑ P ∈ surface k, (decide (P ∈ quarter p r)).toNat := by
      refine sum_bijective N hN.bijective ?_ (fun _ _ => rfl)
      intro P
      simp [hQ]
    _ = _ := by
      rw [sum_bool]
      apply congrArg Finset.card
      ext P
      simp

/-- Each quarter point creates two extra tips, one at each reflection. -/
theorem bonus_gain (k : ZMod p) (hr : 11*r ≤ p) :
    (∑ P ∈ surface k, (bonusBit r P).toNat) ≥
      (∑ P ∈ surface k, (extra r P).toNat) + 2 * (surface k ∩ quarter p r).card := by
  simp only [bonus_split r hr, sum_add_distrib]
  rw [quarter_sum r k N₁ N₁_twice Q_N₁, quarter_sum r k N₂ N₂_twice Q_N₂, two_mul]

end Cube

#check Cube.bonus_gain
#print axioms Cube.bonus_gain
