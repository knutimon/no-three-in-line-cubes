import Combine
import Limit
import Patch
import QuarterGain
import Volumes

/-!
# A bound for the integer cube with no three collinear points

This proof uses Umit Kaan Usta's finite-field surface and 00sodj's
CubeDensity project at f182762. The changes are the chains for two
contact graphs and the simultaneous deletion of two quarter boxes.
The final theorem uses the original maximum over subsets of the
integer cube, with real collinearity as in Cube.Good.
-/

namespace Cube
open Finset Filter

def chainRule (p r : ℕ) [Fact p.Prime] : OrbitRule p r where
  pick := patch r
  count := patch_card r
  inside := patch_inside r
  safe := fun ht hr hk ha hc hs => patch_repeat r ht hr hk ha hc hs

/-- Compare with 00sodj's complete construction before passing to a limit. -/
theorem net_gain {p r : ℕ} [Fact p.Prime] (k : ZMod p) (hr : 11*r ≤ p) :
    (larger r k).card + ((surface k ∩ hotSet p r).card +
      (surface k ∩ quarter p r).card) ≤ (selected (chainRule p r) k).card := by
  have a := selected_card (chainRule p r) k hr
  have b := bonus_gain r k hr
  rw [larger_count, ← sum_bool (surface k) (extra r)]
  omega

theorem improved_construction : Improved := by
  intro p r s h H inst k ht hk ho hr hs hh hw hp
  refine ⟨selected (chainRule p r) k, selected_valid _ _ ht hr hk, ?_⟩
  have b := bonus_count k ht hk ho (by omega : 10*r ≤ p) hs hw hp
  have v := volume_count k ht hk hr hs hh hw hp
  have a := Nat.mul_le_mul_left (3*H*p) (net_gain k hr)
  linarith only [a, b, v, Nat.zero_le (p^3)]

theorem cube_eventual (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset (Pt ℕ), Good n S ∧
      (23983/22308 - ε) * (n : ℝ)^2 ≤ (S.card : ℝ) :=
  improved_eventual_bound improved_construction ε hε

theorem cube_bound :
    (23983 : ℝ) / 22308 ≤
      Filter.liminf (fun n : ℕ => (maxPoints n : ℝ) / (n:ℝ)^2) Filter.atTop :=
  improved_limit improved_construction

theorem above_goal :
    (43 : ℝ) / 40 <
      Filter.liminf (fun n : ℕ => (maxPoints n : ℝ) / (n:ℝ)^2) Filter.atTop :=
  lt_of_lt_of_le improved_threshold cube_bound
end Cube

#print Cube.xyz
#print Cube.Good
#print Cube.maxPoints
#check Cube.eligible_iff
#check Cube.attained
#check Cube.cube_eventual
#check Cube.cube_bound
#check Cube.above_goal
#print axioms Cube.volume_count
#print axioms Cube.patch_repeat
#print axioms Cube.improved_construction
#print axioms Cube.cube_eventual
#print axioms Cube.cube_bound
#print axioms Cube.above_goal
