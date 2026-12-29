import Data20

/-!
## Exact number of selected cells

The integer B is the bit table in spatial order. Unpacking a bit address
and computing idx give mutually inverse maps on the relevant ranges.
The kernel can then count bits by halving the word recursively.
-/

namespace Cube.Tiles
open Finset

def unidx (L i : ℕ) : Tile :=
  ⟨⟨↑(i / 6 / L / L), ↑(i / 6 / L % L), ↑(i / 6 % L)⟩, i % 6⟩

private theorem idx_unidx (L i : ℕ) : idx L (unidx L i) = i := by
  have join (a m : ℕ) : a / m * m + a % m = a := by
    rw [Nat.add_comm, Nat.mod_add_div']
  simp only [idx, unidx, Int.toNat_natCast, join]

private theorem unidx_ok {L i : ℕ} (hi : i < L * L * L * 6) :
    ok L (unidx L i).a ∧ (unidx L i).e < 6 := by
  have hl : 0 < L := Nat.pos_of_ne_zero fun e => by simp [e] at hi
  have hz := (Nat.div_lt_iff_lt_mul (by decide : 0 < 6)).mpr hi
  have hy := (Nat.div_lt_iff_lt_mul hl).mpr hz
  have hx := (Nat.div_lt_iff_lt_mul hl).mpr hy
  simp only [ok, unidx, Int.natCast_nonneg, Int.ofNat_lt, true_and]
  exact ⟨⟨hx, Nat.mod_lt _ hl, Nat.mod_lt _ hl⟩, Nat.mod_lt _ (by decide)⟩

private theorem unidx_idx {L : ℕ} {t : Tile} (ha : ok L t.a) (he : t.e < 6) :
    idx L t < L * L * L * 6 ∧ unidx L (idx L t) = t := by
  obtain ⟨x₀,x₁,y₀,y₁,z₀,z₁⟩ := ha
  have hx : t.a.x.toNat < L := by omega
  have hy : t.a.y.toNat < L := by omega
  have hz : t.a.z.toNat < L := by omega
  have bound {a A b m : ℕ} (h : a < A) (k : b < m) : a*m + b < A*m := by
    have h' := Nat.mul_le_mul_right m (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at h'
    omega
  have parts (a : ℕ) {b m : ℕ} (k : b < m) :
      (a*m + b) / m = a ∧ (a*m + b) % m = b :=
    (Nat.div_mod_unique (Nat.zero_lt_of_lt k)).mpr ⟨by rw [Nat.add_comm, Nat.mul_comm m], k⟩
  refine ⟨bound (bound (bound hx hy) hz) he, ?_⟩
  simp only [unidx, idx, (parts _ he).1, (parts _ he).2, (parts _ hz).1, (parts _ hz).2,
    (parts _ hy).1, (parts _ hy).2, Int.toNat_of_nonneg x₀, Int.toNat_of_nonneg y₀,
    Int.toNat_of_nonneg z₀]

def selected (L B : ℕ) : Finset Tile :=
  ((range (L*L*L*6)).filter (fun i => bit B i = true)).image (unidx L)

@[simp] theorem mem_selected {L B : ℕ} {t : Tile} : t ∈ selected L B ↔ chosen L B t := by
  simp only [selected, mem_image, mem_filter, mem_range]
  constructor
  · rintro ⟨i, ⟨hi,hb⟩, rfl⟩
    exact ⟨(unidx_ok hi).1, (unidx_ok hi).2, by rwa [idx_unidx]⟩
  · rintro ⟨ha,he,hb⟩
    have h := unidx_idx ha he
    exact ⟨idx L t, ⟨h.1,hb⟩, h.2⟩

/-- Count the low 2^k bits of b, splitting into two smaller words each time. -/
def weight : ℕ → ℕ → ℕ
  | 0, b => b % 2
  | k+1, b => let s := 1 <<< k; weight k (b % (1 <<< s)) + weight k (b >>> s)

private theorem bit_test (b i : ℕ) : bit b i = b.testBit i := by
  apply Bool.eq_iff_iff.mpr
  simp [bit, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]

private theorem weight_count (k b : ℕ) :
    weight k b = ∑ i ∈ range (2 ^ k), if bit b i = true then 1 else 0 := by
  induction k generalizing b with
  | zero =>
    rw [weight, pow_zero, range_one, sum_singleton]
    simp only [bit, Nat.shiftRight_zero, beq_iff_eq]
    split <;> omega
  | succ k ih =>
    rw [weight, pow_succ, Nat.mul_two, sum_range_add]
    simp only [Nat.one_shiftLeft, ih, bit_test, Nat.testBit_shiftRight]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    simp [Nat.testBit_mod_two_pow, mem_range.mp hi]

/-- Padding the bit table on the left with zero bits leaves its cardinality unchanged. -/
theorem selected_card (L B k : ℕ) (hsize : L*L*L*6 ≤ 2^k)
    (hpad : B >>> (L*L*L*6) = 0) :
    (selected L B).card = weight k B := by
  unfold selected
  rw [card_image_iff.mpr (by
    intro i _ j _ hij
    simpa only [idx_unidx] using congrArg (idx L) hij), weight_count, sum_boole, Nat.cast_id]
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  refine ⟨fun ⟨hi, hb⟩ => ⟨hi.trans_le hsize, hb⟩, fun ⟨_, hb⟩ => ⟨?_, hb⟩⟩
  by_contra! h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  simp [bit, Nat.shiftRight_add, hpad] at hb

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1000000 in
theorem count20 : (selected 24 bits20).card = 74661 := by
  rw [selected_card 24 bits20 17 (by decide) (by decide +kernel)]
  decide +kernel

end Cube.Tiles

#print axioms Cube.Tiles.count20
