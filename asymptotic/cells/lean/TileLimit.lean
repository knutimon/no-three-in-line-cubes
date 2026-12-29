import CubeDensity

/- The input is a finite estimate. H controls smoothing and s is the
   number of integer steps left in one coordinate of a shrunken cell.
   The prime interval and the use of the original maximum follow 00sodj. -/
namespace Cube.Tiles
open Filter Finset

def Estimate (M L N : ℕ) : Prop :=
  ∀ {p h H s : ℕ}, p.Prime → 2 < p → 0 < h → p^2 ≤ h^3 → 5*H^2 ≤ p →
  M*(s+10*h) ≤ p → ∃ T : Finset (Pt ℕ), Good (L*p/M+2) T ∧
    N*H*s^3 ≤ 6*H*p*T.card + 6*N*p^3

private theorem side_bound {M L H n p h s : ℝ} (hm : 0 < M) (hl : 0 < L)
    (hq : 0 < H)
    (ha : (1-1/H)*(M/L*(n-2)) < p) (hb : p ≤ M/L*(n-2))
    (hh : H*h ≤ p+H) (hs : p ≤ M*(s+10*h+1)) (hbig : H*(2+11*L) ≤ n) :
    L*p ≤ M*(n-2) ∧ H*(n-L*s) ≤ (2+10*M)*n := by
  have b : L*p ≤ M*(n-2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl] at hb
    rwa [mul_comm L]
  have a := mul_le_mul_of_nonneg_left ha.le (mul_nonneg hq.le hl.le)
  have a' : (H-1)*M*(n-2) ≤ H*L*p := by
    convert a using 1
    field_simp
  have c := mul_le_mul_of_nonneg_left hh hl.le
  have d := mul_le_mul_of_nonneg_left hs (mul_nonneg hq.le hl.le)
  refine ⟨b, ?_⟩
  apply le_of_mul_le_mul_left _ hm
  linarith only [a',d, mul_le_mul_of_nonneg_left hbig hm.le,
    mul_le_mul_of_nonneg_left b hm.le, mul_le_mul_of_nonneg_left c hm.le, hm,
    sq_nonneg M]

private theorem cube_loss {M L N H n p s D : ℝ} (hm : 0 < M) (hl : 0 < L)
    (hN : 0 ≤ N) (hq : 0 < H) (hn : 0 < n) (hp : 0 ≤ p) (hs : 0 ≤ s) (hD : 0 ≤ D)
    (h1 : L*p ≤ M*(n-2)) (h2 : H*(n-L*s) ≤ (2+10*M)*n)
    (hc : N*H*s^3 ≤ 6*H*p*D + 6*N*p^3) :
    (N*H - N*(3*(2+10*M)+6*M^3))*n^2 ≤ 6*H*M*L^2*D := by
  have h3 : L*p ≤ M*n := by linarith only [h1,hm]
  have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ L*p) h3 3) hN
  have h5 := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ L^3)
  have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ H*L^2*D)
  have h7 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ N*n^2)
  have h8 : 0 ≤ N*H*(L*s-n)^2*(L*s+2*n) := by positivity
  apply le_of_mul_le_mul_left _ hn
  linarith only [h4,h5,h6,h7,h8]

private theorem choose_steps {M H p : ℕ} (hm : 0 < M) (h0 : 40*(M+1) ≤ H)
    (hp : H^3 ≤ p) :
    ∃ h s : ℕ, 0 < h ∧ p^2 ≤ h^3 ∧ 5*H^2 ≤ p ∧ M*(s+10*h) ≤ p ∧
      H*h ≤ p+H ∧ p ≤ M*(s+10*h+1) := by
  let h := p/H+1
  have hH : H ≤ p := le_trans
    (by simpa using Nat.pow_le_pow_right (by omega : 0 < H) (show 1 ≤ 3 by decide)) hp
  have hi : p ≤ H*h := (Nat.lt_mul_div_succ p (by omega : 0 < H)).le
  have hh : H*h ≤ p+H := by
    unfold h
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have hw : p^2 ≤ h^3 := by
    have e : p^3 ≤ p*h^3 := by
      have := Nat.pow_le_pow_left hi 3
      rw [mul_pow] at this
      exact this.trans (Nat.mul_le_mul_right _ hp)
    rw [show p^3 = p*p^2 by ring] at e
    exact Nat.le_of_mul_le_mul_left e (by omega)
  have h5 : 5*H^2 ≤ p := by
    have e := Nat.mul_le_mul_right (H^2) (show 5 ≤ H by omega)
    rw [show H*H^2 = H^3 by ring] at e
    exact e.trans hp
  have he : 10*h ≤ p/M := by
    apply (Nat.le_div_iff_mul_le hm).mpr
    have e := Nat.mul_le_mul_right h (show 40*M ≤ H by omega)
    nlinarith only [e,hh,hH]
  refine ⟨h,p/M-10*h,Nat.succ_pos _,hw,h5,?_,hh,?_⟩
  · rw [Nat.sub_add_cancel he]
    exact Nat.mul_div_le _ _
  · rw [Nat.sub_add_cancel he]
    exact (Nat.lt_mul_div_succ p hm).le


private theorem choose_prime {M L H : ℕ} (hM : 0 < M) (hL : 0 < L) (hH : 2 ≤ H) :
    ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ H^3 ≤ p ∧
       (1 - 1/(H:ℝ))*((M:ℝ)/L*((n:ℝ)-2)) < (p:ℝ) ∧
       (p:ℝ) ≤ (M:ℝ)/L*((n:ℝ)-2) := by
  have ht : Tendsto (fun n : ℕ => ((M:ℝ)/L)*((n:ℝ)-2)) atTop atTop := by
    apply Tendsto.const_mul_atTop (by positivity)
    apply tendsto_atTop.2
    intro x
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (x+2))]
      with n hn
    linarith
  have h2 : 2 ≤ (H:ℝ) := by exact_mod_cast hH
  have hp0 : 0 < (H:ℝ) := by linarith
  filter_upwards [ht.eventually (Nat.eventually_exists_prime_mem_Ioc_sub
      (show 0 < 1/(H:ℝ) by positivity)),
      ht.eventually (eventually_ge_atTop (2*(H:ℝ)^3))] with n h hn
  obtain ⟨p, hp, ha, hb⟩ := h
  refine ⟨p,hp,?_,ha,hb⟩
  have hi : 1/(H:ℝ) ≤ 1/2 := (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2)
  have hx := mul_le_mul_of_nonneg_right hi
    (le_trans (by positivity : (0:ℝ) ≤ 2*(H:ℝ)^3) hn)
  have : (H:ℝ)^3 ≤ (p:ℝ) := by linarith only [hx,hn,ha]
  exact_mod_cast this

theorem estimate_eventual {M L N : ℕ} (hm : 0 < M) (hl : 0 < L)
    (e : Estimate M L N) {b : ℝ} (hb : b < (N:ℝ)/(6*M*L^2)) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset (Pt ℕ), Good n S ∧ b*(n:ℝ)^2 ≤ (S.card:ℝ) := by
  rw [lt_div_iff₀ (by positivity)] at hb
  let loss : ℝ := N * (3*(2+10*(M:ℝ))+6*(M:ℝ)^3)
  let gap : ℝ := N-b*(6*(M:ℝ)*L^2)
  have hg : 0 < gap := sub_pos.mpr hb
  obtain ⟨H,hH⟩ := exists_nat_gt (max (loss/gap) ((40:ℝ)*(M+1)))
  have hc : 40*(M+1) ≤ H := by
    have hi := (lt_of_le_of_lt (le_max_right _ _) hH).le
    exact_mod_cast hi
  have hG : loss ≤ H*gap := (div_le_iff₀ hg).mp (le_trans (le_max_left _ _) hH.le)
  have hHp : 0 < H := by omega
  filter_upwards [choose_prime hm hl (by omega : 2 ≤ H), eventually_ge_atTop (H*(2+11*L)),
    eventually_gt_atTop 2] with n hprim hn hn2
  obtain ⟨p,hp,ph,ha,hb'⟩ := hprim
  obtain ⟨h,s,hh,hw,h5,hs,hhi,hs'⟩ := choose_steps hm hc ph
  have hge : H ≤ p := le_trans
    (by simpa using Nat.pow_le_pow_right hHp (show 1 ≤ 3 by decide)) ph
  obtain ⟨S, hS, hcard⟩ := e hp (by omega) hh hw h5 hs
  obtain ⟨h1,h2⟩ := side_bound (M:=M) (L:=L) (n:=n) (p:=p) (H:=H) (h:=h) (s:=s)
    (by positivity) (by positivity) (by positivity) ha hb' (by exact_mod_cast hhi)
      (by exact_mod_cast hs') (by exact_mod_cast hn)
  have hfit : L*p ≤ M*(n-2) := by
    have hnn : 2 ≤ n := by omega
    have ht : (L:ℝ)*p ≤ (M:ℝ)*((n-2:ℕ):ℝ) := by
      rw [Nat.cast_sub hnn]; norm_num; exact h1
    exact_mod_cast ht
  refine ⟨S, hS.mono (by have := Nat.div_le_of_le_mul hfit; omega), ?_⟩
  have Hloss := cube_loss (M:=M) (L:=L) (N:=N) (H:=H) (n:=n) (p:=p) (s:=s) (D:=S.card)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) h1 h2 (by exact_mod_cast hcard)
  have hm' : 0 < 6*(H:ℝ)*M*L^2 := by positivity
  apply le_of_mul_le_mul_left _ hm'
  unfold loss gap at hG
  linarith only [Hloss,mul_le_mul_of_nonneg_right hG (sq_nonneg (n:ℝ))]

theorem estimate_limit {M L N : ℕ} (hm : 0 < M) (hl : 0 < L) (e : Estimate M L N) :
    (N:ℝ)/(6*M*L^2) ≤ liminf (fun n : ℕ => (maxPoints n:ℝ)/(n:ℝ)^2) atTop := by
  change _ ≤ liminf density atTop
  have hf : IsBoundedUnder (· ≥ ·) atTop density := by
    refine ⟨0, ?_⟩
    change ∀ᶠ n : ℕ in atTop, 0 ≤ density n
    exact Eventually.of_forall (fun n => by unfold density; positivity)
  apply (le_liminf_iff' (isCoboundedUnder_ge_of_le atTop density_le) hf).mpr
  intro b hb
  filter_upwards [estimate_eventual hm hl e hb, eventually_gt_atTop 0] with n h hn
  obtain ⟨S,hS,hs⟩ := h
  rw [density, le_div_iff₀ (by positivity : 0 < (n:ℝ)^2)]
  exact hs.trans (by exact_mod_cast hS.le_max)

#print axioms estimate_limit
end Cube.Tiles
