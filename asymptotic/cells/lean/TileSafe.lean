import TileCheck
namespace Cube.Tiles

def Clear (M L B : ℕ) (C : V) : Prop :=
  ∀ {a d : V} {e : ℕ}, d ∈ dirs ++ banned →
    chosen L B ⟨a,e⟩ → chosen L B ⟨step a d M,e⟩ →
    d ∈ dirs ∧ ∀ s ∈ offsets d e, ∀ j : ℤ,
      ¬chosen L B ⟨step (add (step a d (lin d (sub a C))) s.a) d (j*M),s.e⟩

private theorem scanner {n : ℕ} {f : ℕ → Bool} (h : scan n f = true)
    (i : ℕ) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (f n && scan n f) = true at h
    rw [Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (by omega : i ≤ n) with rfl|lt
    · exact h.1
    · exact ih h.2 lt

private theorem interval {M L : ℕ} {x d : ℤ} (hd : d = 0 ∨ d = 1 ∨ d = -1)
    (hx : 0 ≤ x) (hx' : x < L) (hy : 0 ≤ x + M*d) (hy' : x + M*d < L) :
    ∃ i : ℕ, i < width M L d ∧ baseCoord M d + i = x := by
  refine ⟨(x - baseCoord M d).toNat, ?_⟩
  rcases hd with rfl|rfl|rfl <;> simp [baseCoord,width] at * <;> omega

private theorem gridDir {d : V} (hd : d ∈ dirs ++ banned) :
    (d.x = 0 ∨ d.x = 1 ∨ d.x = -1) ∧ (d.y = 0 ∨ d.y = 1 ∨ d.y = -1) ∧
    (d.z = 0 ∨ d.z = 1 ∨ d.z = -1) ∧ (if d.x = 0 then d.y = 1 else d.x = 1) := by
  simp [dirs,banned] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem readTrue {L B : ℕ} {y : V} {e : ℕ} (h : chosen L B ⟨y,e⟩) :
    look L B y e = true := by
  simp only [look, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨h.1.1,h.1.2.1⟩,h.1.2.2.1⟩,h.1.2.2.2.1⟩,h.1.2.2.2.2.1⟩,h.1.2.2.2.2.2⟩,h.2.2⟩

private theorem two_places {M L r j : ℤ} (hL : L < 2*M)
    (ha : 0 ≤ r+j*M) (hb : r+j*M < L) :
    j*M = r%M-r ∨ j*M = r%M-r+M := by
  have he : (r+j*M)%M = r%M := by simp
  by_cases h : r+j*M < M
  · rw [Int.emod_eq_of_lt ha h] at he
    omega
  · have h' : (r+j*M-M)%M = r%M := by rw [Int.sub_emod]; simp [he]
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at h'
    omega

private theorem targetFree {M L B : ℕ} {y d : V} {f : ℕ}
    (hL : L < 2*M) (hd : d ∈ dirs ++ banned) (h : targets M L B d y f = true)
    (j : ℤ) : ¬chosen L B ⟨step y d (j*M),f⟩ := by
  intro hm
  have hy := hm.1
  simp only [ok,step,add,sm] at hy
  let r := if d.x = 0 then y.y else y.x
  have hh : 0 ≤ r + j*M ∧ r+j*M < L := by
    have he := (gridDir hd).2.2.2
    unfold r
    by_cases hz : d.x = 0
    · rw [ite_eq_left hz] at he ⊢
      rw [he, mul_one] at hy
      omega
    · rw [ite_eq_right hz] at he ⊢
      rw [he, mul_one] at hy
      omega
  have E := two_places (M:=M) (L:=L) (by omega) hh.1 hh.2
  have H := readTrue hm
  change (!(look L B (step y d (r%M-r)) f || look L B (step y d (r%M-r+M)) f)) = true at h
  rcases E with h'|h' <;> rw [h'] at H <;> simp [H] at h

theorem passes_clear {M L B : ℕ} {C : V} (hL : L < 2*M)
    (h : passes M L B C = true) : Clear M L B C := by
  intro a d e hd ha hb
  have hh := gridDir hd
  obtain ⟨hx,hx',hy,hy',hz,hz'⟩ := ha.1
  obtain ⟨hx₂,hx₂',hy₂,hy₂',hz₂,hz₂'⟩ := hb.1
  obtain ⟨i,hi,ei⟩ := interval hh.1 hx hx' hx₂ hx₂'
  obtain ⟨j,hj,ej⟩ := interval hh.2.1 hy hy' hy₂ hy₂'
  obtain ⟨k,hk,ek⟩ := interval hh.2.2.1 hz hz' hz₂ hz₂'
  simp only [passes,Bool.and_eq_true,List.all_eq_true] at h
  have H (g : Bool) (hg : survey M L B C d g = true) : g = true ∧ noHit M L B C d a e = true := by
    have hf := scanner (scanner (scanner (scanner hg i hi) j hj) k hk) e ha.2.1
    have he : (⟨baseCoord M d.x+i,baseCoord M d.y+j,baseCoord M d.z+k⟩ : V) = a :=
      Pt.ext ei ej ek
    rw [he] at hf
    have ha' : bit B (idx L ⟨a,0⟩+e) = true := ha.2.2
    have hb' : bit B (idx L ⟨step a d M,0⟩+e) = true := hb.2.2
    simpa only [ha',hb',Bool.and_self, ite_true, Bool.and_eq_true] using hf
  have hd' : d ∈ dirs := by
    rcases List.mem_append.mp hd with h'|h'
    · exact h'
    · have := (H false (h.2 _ h')).1
      contradiction
  refine ⟨hd', ?_⟩
  intro s hs t
  have hv := (H true (h.1 _ hd')).2
  simp only [noHit, List.all_eq_true] at hv
  exact targetFree hL hd (hv s hs) t

end Cube.Tiles
