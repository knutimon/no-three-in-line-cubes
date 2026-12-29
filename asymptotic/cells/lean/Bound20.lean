import Table20
import TileTheorem

namespace Cube
open Tiles Filter Finset

theorem bound20 :
    (24887 : ℝ)/23040 ≤
      liminf (fun n : ℕ => (maxPoints n : ℝ)/(n : ℝ)^2) atTop := by
  have h := table_bound (by decide) (by decide) (by decide) table20.1 table20.2
  norm_num at h ⊢
  exact h

theorem above108 :
    (27 : ℝ)/25 < liminf (fun n : ℕ => (maxPoints n : ℝ)/(n : ℝ)^2) atTop :=
  lt_of_lt_of_le (by norm_num : (27 : ℝ)/25 < 24887/23040) bound20

theorem eventual108 :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset (Pt ℕ), Good n S ∧
      (27 : ℝ)/25*(n : ℝ)^2 ≤ (S.card : ℝ) := by
  have he : Estimate 20 24 (selected 24 bits20).card := table_estimate (by decide) (by decide) table20.2
  apply estimate_eventual (by decide) (by decide) he
  rw [table20.1]
  norm_num

#print Good
#print xyz
#print maxPoints
#check eligible_iff
#check attained
#check bound20
#check above108
#check eventual108
#print axioms bound20
#print axioms above108
#print axioms eventual108
end Cube
