import TileLine
import TileMove
import TileSum
import TileLimit

/- Umit Kaan Usta's surface in 00sodj's coordinates. The cell tables
   and shifted centre are due to Claude. This development uses
   00sodj's CubeDensity for the field cap, spread, and the original
   real-collinearity definition of the extremal function. -/
namespace Cube.Tiles
open Finset Filter

/-- The finite estimate holds for any table certified by the cell check. -/
theorem table_estimate {M L B : ℕ} {C : V} (hM : 0 < M) (hL : L < 2*M)
    (hc : Clear M L B C) : Estimate M L (selected L B).card := by
  intro p h H s hp hp2 hh hw hH hs
  let _ : Fact p.Prime := ⟨hp⟩
  have ht := two_ne hp2
  obtain ⟨k,hk⟩ := exists_nonsquare hp2
  obtain ⟨S, hselected, hon, hcard⟩ :=
    all_cells (L:=L) (B:=B) C k hM ht hk hh hw hH hs
  obtain ⟨hwidth,hmove⟩ := move_set C hM hL hp.pos S hselected
  have hsafe : ∀ A ∈ S, ∀ D ∈ S, ∀ E ∈ S, A ≠ D → A ≠ E → D ≠ E → ¬Col A D E := by
    intro A ha D hd E he had hae hde hcol
    obtain ⟨X,hx,d,dir,hy,m,hz,hcongr⟩ := bad_pair k ht hk S hon hwidth ha hd he had hae hde hcol
    exact forbidden hp.pos hc hselected hx dir hy hz hcongr
  obtain ⟨T,good,e⟩ := hmove hsafe
  exact ⟨T,good,by rw [e]; exact hcard⟩

/-- M is the subdivision count, L the enlarged side in cell units,
    B the bits in x,y,z,rank order, C the centre in cell units. -/
theorem table_bound {M L B N : ℕ} {C : V} (hM : 0 < M) (hML : M ≤ L) (hL : L < 2*M)
    (count : (selected L B).card = N) (clear : Clear M L B C) :
    (N : ℝ)/(6*M*L^2) ≤
      liminf (fun n : ℕ => (maxPoints n : ℝ)/(n : ℝ)^2) atTop := by
  subst N
  exact estimate_limit hM (hM.trans_le hML) (table_estimate hM hL clear)

/-- Direct application to a bit table using the executable finite test. -/
theorem checked_bound {M L B N : ℕ} {C : V} (hM : 0 < M) (hML : M ≤ L) (hL : L < 2*M)
    (count : (selected L B).card = N) (check : passes M L B C = true) :
    (N : ℝ)/(6*M*L^2) ≤
      liminf (fun n : ℕ => (maxPoints n : ℝ)/(n : ℝ)^2) atTop :=
  table_bound hM hML hL count (passes_clear hL check)

#print axioms checked_bound
end Cube.Tiles
