import TileTheorem
import Table36

namespace Cube
open Filter Finset Tiles

theorem bound36 :
    (113035 : ℝ)/104544 ≤
      liminf (fun n : ℕ => (maxPoints n : ℝ)/(n : ℝ)^2) atTop := by
  have h := table_bound (by decide) (by decide) (by decide) table36.1 table36.2
  norm_num at h ⊢
  exact h

theorem eventual36 (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset (Pt ℕ), Good n S ∧
      (113035/104544 - ε)*(n : ℝ)^2 ≤ (S.card : ℝ) := by
  have he : Estimate 36 44 (selected 44 bits36).card :=
    table_estimate (by decide) (by decide) table36.2
  apply estimate_eventual (by decide) (by decide) he
  rw [table36.1]
  norm_num
  linarith

#check bound36
#check eventual36
#print axioms bound36
#print axioms eventual36

end Cube
