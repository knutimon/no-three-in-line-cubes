import TileSafe
import TileShapes

namespace Cube.Tiles

private theorem origin {a b c w p : ℤ} (hp : 0 < p)
    (ha : 0 < w - p*(a-c)) (ha' : w - p*(a-c) < p)
    (hb : 0 < w - p*(b-c)) (hb' : w - p*(b-c) < p) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · have hh := mul_le_mul_of_nonneg_left (show a-c+1 ≤ b-c by omega) hp.le
    rw [mul_add, mul_one] at hh
    omega
  · exact h
  · have hh := mul_le_mul_of_nonneg_left (show b-c+1 ≤ a-c by omega) hp.le
    rw [mul_add, mul_one] at hh
    omega

private theorem rank_unique {e f : ℕ} {u : V} (he : e < 6) (hf : f < 6)
    (hu : order e u) (hv : order f u) : e = f := by
  interval_cases e <;> interval_cases f <;> simp [order] at hu hv ⊢ <;> omega

theorem unique_tile {M p : ℕ} {C X : V} {t q : Tile}
    (hp : 0 < p) (he : t.e < 6) (hf : q.e < 6)
    (h : inside M p C t X) (g : inside M p C q X) : t = q := by
  obtain ⟨a,e⟩ := t
  obtain ⟨b,f⟩ := q
  obtain ⟨hx,hx',hy,hy',hz,hz',hu⟩ := h
  obtain ⟨gx,gx',gy,gy',gz,gz',gv⟩ := g
  have hp' : 0 < (p:ℤ) := by omega
  have eq : a = b := by
    apply Pt.ext
    · exact origin (c:=C.x) (w:=M*X.x) hp' hx hx' gx gx'
    · exact origin (c:=C.y) (w:=M*X.y) hp' hy hy' gy gy'
    · exact origin (c:=C.z) (w:=M*X.z) hp' hz hz' gz gz'
  subst b
  exact Tile.ext rfl (rank_unique he hf hu gv)

theorem inside_step {M p : ℕ} {C X d a : V} {e : ℕ} (h : inside M p C ⟨a,e⟩ X) :
    inside M p C ⟨step a d M,e⟩ (step X d p) := by
  have he : sub (sm M (step X d p)) (sm p (sub (step a d M) C)) =
      sub (sm M X) (sm p (sub a C)) := by
    apply Pt.ext <;> simp only [step, add, sub, sm] <;> ring
  unfold inside
  exact he.symm ▸ (show inner p e (sub (sm M X) (sm p (sub a C))) from h)

private theorem scaled_lin (d X a C : V) (p M : ℤ) :
    lin d (sub (sm M X) (sm p (sub a C))) = M * lin d X - p * lin d (sub a C) := by
  unfold lin
  split_ifs <;> simp only [sm, sub] <;> ring

theorem clear_blocks {M L B p : ℕ} {C : V} (hp : 0 < p)
    (hc : Clear M L B C) {a d X b : V} {e f : ℕ} {m j : ℤ}
    (hd : d ∈ dirs ++ banned)
    (ha : chosen L B ⟨a,e⟩) (ha' : chosen L B ⟨step a d M,e⟩)
    (hb : chosen L B ⟨b,f⟩)
    (hu : inside M p C ⟨a,e⟩ X)
    (hw : inside M p C ⟨b,f⟩ (step X d m))
    (hm : m = lin d X + j*p) : False := by
  obtain ⟨hd',hno⟩ := hc hd ha ha'
  let u := sub (sm M X) (sm p (sub a C))
  let w := sub (sm M (step X d m)) (sm p (sub b C))
  let base := step a d (lin d (sub a C))
  let s := sub b (step base d (j*M))
  have he : reflected d u = add (sm p s) w := by
    unfold reflected u
    rw [scaled_lin]
    unfold w s base
    rw [hm]
    apply Pt.ext <;> simp only [step,add,sub,sm] <;> ring
  have hh := shapes (p:=p) (u:=u) (w:=w) (by omega) hd' ha.2.1 hb.2.1 hu hw he
  have ht : step (add base s) d (j*M) = b := by
    unfold s
    apply Pt.ext <;> simp only [step,add,sub,sm] <;> ring
  apply hno _ hh j
  change chosen L B ⟨step (add base s) d (j*M), f⟩
  rw [ht]
  exact hb

theorem forbidden {M L B p : ℕ} {C : V} {S : Finset V}
    (hp : 0 < p) (hc : Clear M L B C)
    (hs : ∀ X ∈ S, ∃ t, chosen L B t ∧ inside M p C t X)
    {X d : V} {m : ℤ} (hx : X ∈ S) (hd : d ∈ dirs ++ banned)
    (hy : step X d p ∈ S) (hw : step X d m ∈ S)
    (hm : d ∈ dirs → ∃ j : ℤ, m = lin d X + j*p) : False := by
  obtain ⟨⟨a,e⟩,ha,hu⟩ := hs _ hx
  obtain ⟨t,ht,hi⟩ := hs _ hy
  obtain ⟨⟨b,f⟩,hb,hv⟩ := hs _ hw
  have he : t = ⟨step a d M,e⟩ := unique_tile hp ht.2.1 ha.2.1 hi (inside_step hu)
  subst t
  obtain ⟨j,hj⟩ := hm (hc hd ha ht).1
  exact clear_blocks hp hc hd ha ht hb hu hv hj

end Cube.Tiles
