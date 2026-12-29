import TileBits

/- Translate a set of centred representatives to a set in a natural cube.
   The same integral translation works for every point, so the integer
   determinant witnesses the real line condition via Cube.real_col. -/
namespace Cube.Tiles

private def Window (M L p : ℕ) (c x : ℤ) : Prop :=
  0 < (p : ℤ)*c + M*x ∧ (p : ℤ)*c + M*x < (L : ℤ)*p

private theorem in_window {M L p : ℕ} {a c x : ℤ} (hp : 0 < p)
    (ha : 0 ≤ a) (hb : a < L)
    (lo : 0 < (M : ℤ)*x - (p : ℤ)*(a-c))
    (hi : (M : ℤ)*x - (p : ℤ)*(a-c) < p) : Window M L p c x := by
  have hp' : (0 : ℤ) < p := by omega
  have bot := mul_nonneg hp'.le ha
  have top := mul_le_mul_of_nonneg_left (show a+1 ≤ (L : ℤ) by omega) hp'.le
  exact ⟨by linarith only [lo,bot],by linarith only [hi,top]⟩

private theorem width {M L p : ℕ} {c x y : ℤ}
    (hM : 0 < M) (hL : L < 2*M) (hp : 0 < p)
    (hx : Window M L p c x) (hy : Window M L p c y) :
    x - y < 2*(p:ℤ) := by
  have h₁ : (0 : ℤ) < M := by omega
  have h₂ := mul_lt_mul_of_pos_right (show (L:ℤ) < 2*M by omega) (show (0:ℤ) < p by omega)
  apply (mul_lt_mul_iff_right₀ h₁).mp
  linarith only [hx.2,hy.1,h₂]

private theorem shifted_coord {M L p : ℕ} {c x : ℤ} (hM : 0 < M) (h : Window M L p c x) :
    0 ≤ x + ((p:ℤ)*c / M) ∧ x + ((p:ℤ)*c / M) ≤ ((L*p/M : ℕ) : ℤ) := by
  have h₁ : (0 : ℤ) < M := by omega
  have h₂ := Int.ediv_nonneg h.1.le h₁.le
  have h₃ := Int.ediv_le_ediv h₁ h.2.le
  rw [Int.add_mul_ediv_left _ _ h₁.ne'] at h₂ h₃
  rw [Int.natCast_ediv, Nat.cast_mul, add_comm x]
  exact ⟨h₂,h₃⟩

theorem move_set {M L B p : ℕ} (C : V) (hM : 0 < M) (hL : L < 2*M) (hp : 0 < p)
    (S : Finset V) (hs : ∀ X ∈ S, ∃ t, chosen L B t ∧ inside M p C t X) :
    (∀ X ∈ S, ∀ Y ∈ S, X.x - Y.x < 2*(p:ℤ) ∧ X.y - Y.y < 2*(p:ℤ) ∧ X.z - Y.z < 2*(p:ℤ)) ∧
    ((∀ A ∈ S, ∀ D ∈ S, ∀ E ∈ S, A ≠ D → A ≠ E → D ≠ E → ¬Col A D E) →
      ∃ T : Finset (Pt ℕ), Good (L*p/M+2) T ∧ T.card = S.card) := by
  have wind : ∀ X ∈ S, Window M L p C.x X.x ∧ Window M L p C.y X.y ∧ Window M L p C.z X.z := by
    intro X hX
    obtain ⟨t,⟨⟨ax,bx,ay',by',az,bz⟩,_⟩,hx,ix,hy,iy,hz,iz,_⟩ := hs X hX
    exact ⟨in_window hp ax bx hx ix, in_window hp ay' by' hy iy, in_window hp az bz hz iz⟩
  constructor
  · intro X hX Y hY
    obtain ⟨ux,uy,uz⟩ := wind X hX
    obtain ⟨vx,vy,vz⟩ := wind Y hY
    exact ⟨width hM hL hp ux vx,width hM hL hp uy vy,width hM hL hp uz vz⟩
  intro hline
  let r : V := ⟨p*C.x/M,p*C.y/M,p*C.z/M⟩
  let k : ℕ := L*p/M
  let tr : V → Pt ℕ := fun X =>
    ⟨(X.x+r.x).toNat,(X.y+r.y).toNat,(X.z+r.z).toNat⟩
  have coord : ∀ X ∈ S, Z (tr X) = add X r ∧
      ((tr X).x < k+2 ∧ (tr X).y < k+2 ∧ (tr X).z < k+2) := by
    intro X hX
    obtain ⟨ux,uy,uz⟩ := wind X hX
    obtain ⟨lx,hx⟩ := shifted_coord hM ux
    obtain ⟨ly,hy⟩ := shifted_coord hM uy
    obtain ⟨lz,hz⟩ := shifted_coord hM uz
    unfold k tr r
    constructor
    · exact Pt.ext (Int.toNat_of_nonneg lx) (Int.toNat_of_nonneg ly) (Int.toNat_of_nonneg lz)
    · exact ⟨(Int.toNat_lt lx).mpr (by omega), (Int.toNat_lt ly).mpr (by omega),
        (Int.toNat_lt lz).mpr (by omega)⟩
  refine ⟨S.image tr, ⟨?_,?_⟩, Finset.card_image_iff.mpr ?_⟩
  · intro P hP
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hP
    exact (coord X hX).2
  · intro A hA D hD E hE hAD hAE hDE h
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨Y,hY,rfl⟩ := Finset.mem_image.mp hD
    obtain ⟨W,hW,rfl⟩ := Finset.mem_image.mp hE
    apply hline X hX Y hY W hW (fun e => hAD (congrArg tr e))
      (fun e => hAE (congrArg tr e)) (fun e => hDE (congrArg tr e))
    have hh := real_col h
    rw [(coord X hX).1, (coord Y hY).1, (coord W hW).1] at hh
    simpa only [Col,add,add_sub_add_right_eq_sub] using hh
  · intro X hX Y hY e
    have ee := congrArg Z e
    rw [(coord X hX).1, (coord Y hY).1] at ee
    exact Pt.ext (add_right_cancel (congrArg Pt.x ee))
      (add_right_cancel (congrArg Pt.y ee)) (add_right_cancel (congrArg Pt.z ee))

#print axioms move_set
end Cube.Tiles

