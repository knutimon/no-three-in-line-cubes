import TileVolume
import TileBridge
import TileCount

/-! Summing the uniform lower estimate over pairwise disjoint open cells. -/
namespace Cube.Tiles
open Finset

private theorem sum_cells {M p h H s : ℕ} [Fact p.Prime] (C : V) (k : ZMod p)
    (hM : 0 < M) (ht : (2 : ZMod p) ≠ 0) (hk : ¬IsSquare k)
    (hh : 0 < h) (hw : p^2 ≤ h^3) (hH : 5*H^2 ≤ p) (hs : M*(s+10*h) ≤ p)
    (U : Finset Tile) (he : ∀ t ∈ U, t.e < 6) :
    ∃ S : Finset V, (∀ X ∈ S, ∃ t ∈ U, inside M p C t X) ∧
      (∀ X ∈ S, Q (reduce p X) = k) ∧
      U.card*H*s^3 ≤ 6*H*p*S.card + 6*U.card*p^3 := by
  have hp := (Fact.out : p.Prime).pos
  induction U using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert t U hn ih =>
    have het := he t (mem_insert_self _ _)
    have heu : ∀ q ∈ U, q.e < 6 := fun q hq => he q (mem_insert_of_mem hq)
    obtain ⟨T,hT,hb⟩ := one_cell C t k hM het ht hk hh hw hH hs
    obtain ⟨S,hS,hQ,hc⟩ := ih heu
    have hd : Disjoint T S := by
      refine disjoint_left.mpr ?_
      intro X hx hy
      obtain ⟨q,hq,hi⟩ := hS X hy
      have eq := unique_tile hp het (heu q hq) (hT X hx).1 hi
      exact hn (eq.symm ▸ hq)
    refine ⟨T ∪ S, ?_, ?_, ?_⟩
    · intro X hx
      rcases mem_union.mp hx with hx|hx
      · exact ⟨t,mem_insert_self _ _,(hT X hx).1⟩
      · obtain ⟨q,hq,hqi⟩ := hS X hx
        exact ⟨q,mem_insert_of_mem hq,hqi⟩
    · intro X hx
      rcases mem_union.mp hx with hx|hx
      · exact (hT X hx).2
      · exact hQ X hx
    · rw [card_union_of_disjoint hd,card_insert_of_notMem hn]
      linarith only [hb,hc]

theorem all_cells {M L B p h H s : ℕ} [Fact p.Prime] (C : V) (k : ZMod p)
    (hM : 0 < M) (ht : (2 : ZMod p) ≠ 0) (hk : ¬IsSquare k)
    (hh : 0 < h) (hw : p^2 ≤ h^3) (hH : 5*H^2 ≤ p) (hs : M*(s+10*h) ≤ p) :
    ∃ S : Finset V, (∀ X ∈ S, ∃ t, chosen L B t ∧ inside M p C t X) ∧
      (∀ X ∈ S, Q (reduce p X) = k) ∧
      (selected L B).card*H*s^3 ≤ 6*H*p*S.card + 6*(selected L B).card*p^3 := by
  have he : ∀ t ∈ selected L B, t.e < 6 := fun _ h => (mem_selected.mp h).2.1
  simpa only [mem_selected] using sum_cells C k hM ht hk hh hw hH hs (selected L B) he

end Cube.Tiles

#print axioms Cube.Tiles.all_cells
