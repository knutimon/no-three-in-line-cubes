import Regions

/-! Counts for the two additional regions. The shifts, reduction lemmas and
variance estimate are those of 00sodj in CubeDensity. -/
namespace Cube
open Finset
namespace Volume

abbrev Triple := ℕ × ℕ × ℕ
abbrev Signs := Bool × Bool × Bool

def box (n : ℕ) : Finset Triple := range n ×ˢ (range n ×ˢ range n)

theorem box_card (n : ℕ) : (box n).card = n^3 := by
  simp only [box, card_product, card_range]
  ring

/-- A positive coordinate whose index is at least that of a negative
coordinate ensures a large difference even after the shifts. -/
def cross (a : Triple) (v : Signs) : Prop :=
  (v.1 = true ∧ v.2.1 = false ∧ a.2.1 ≤ a.1) ∨
  (v.1 = true ∧ v.2.2 = false ∧ a.2.2 ≤ a.1) ∨
  (v.2.1 = true ∧ v.1 = false ∧ a.1 ≤ a.2.1) ∨
  (v.2.1 = true ∧ v.2.2 = false ∧ a.2.2 ≤ a.2.1) ∨
  (v.2.2 = true ∧ v.1 = false ∧ a.1 ≤ a.2.2) ∨
  (v.2.2 = true ∧ v.2.1 = false ∧ a.2.1 ≤ a.2.2)

instance (a : Triple) (v : Signs) : Decidable (cross a v) := by
  unfold cross
  infer_instance

def signs (a : Triple) : Finset Signs := univ.filter (cross a)

/-- For a sorted triple, use either the first negative and the second
positive, or the second negative and the third positive. -/
theorem four_signs (a : Triple) : 4 ≤ (signs a).card := by
  rcases a with ⟨x,y,z⟩
  have go (S : Finset Signs) (hc : S.card = 4) (hs : ∀ v ∈ S, cross (x,y,z) v) :
      4 ≤ (signs (x,y,z)).card := by
    rw [← hc]
    exact card_le_card fun v hv => mem_filter.mpr ⟨mem_univ _,hs v hv⟩
  rcases le_total x y with a|a
  · rcases le_total y z with b|b
    · apply go {(false,true,false),(false,true,true),(false,false,true),(true,false,true)}
        (by decide +kernel)
      simp [cross,a,b]
    · rcases le_total x z with c|c
      · apply go {(false,false,true),(false,true,true),(false,true,false),(true,true,false)}
          (by decide +kernel)
        simp [cross,a,b,c]
      · apply go {(true,false,false),(true,true,false),(false,true,false),(false,true,true)}
          (by decide +kernel)
        simp [cross,a,b,c]
  · rcases le_total x z with b|b
    · apply go {(true,false,false),(true,false,true),(false,false,true),(false,true,true)}
        (by decide +kernel)
      simp [cross,a,b]
    · rcases le_total y z with c|c
      · apply go {(false,false,true),(true,false,true),(true,false,false),(true,true,false)}
          (by decide +kernel)
        simp [cross,a,b,c]
      · apply go {(false,true,false),(true,true,false),(true,false,false),(true,false,true)}
          (by decide +kernel)
        simp [cross,a,b,c]

abbrev Row := Σ _ : Triple, Signs

def rows (s : ℕ) : Finset Row := (box (2*s)).sigma signs

theorem rows_card (s : ℕ) : 32*s^3 ≤ (rows s).card := by
  rw [rows,card_sigma]
  calc
    _ = ∑ _ ∈ box (2*s), 4 := by
      rw [sum_const,smul_eq_mul,box_card]
      ring
    _ ≤ _ := sum_le_sum fun i _ => four_signs i

def w (r s h a : ℕ) (b : Bool) : ℤ :=
  if b then (a : ℤ) + r - h - 2*s else (a : ℤ) - r + h

variable {p r s h : ℕ}

theorem w_range (hs : 2*s+4*h ≤ r) {a i : ℕ} (ha : a < 2*s)
    (hi : i < h) (b : Bool) :
    -(r:ℤ) ≤ w r s h a b + i ∧ w r s h a b + i ≤ (r:ℤ) := by
  unfold w
  split <;> omega

variable [Fact p.Prime]

theorem w_inj (hr : 11*r ≤ p) (hs : 2*s+4*h ≤ r)
    {a i : ℕ} {u v : Bool} (ha : a < 2*s) (hi : i < 2*s)
    (e : (w r s h a u : ZMod p) = (w r s h i v : ZMod p)) : a = i ∧ u = v := by
  have eq : w r s h a u + r = w r s h i v + r := by
    apply int_eq (p := p)
    · unfold w; split <;> omega
    · unfold w; split <;> omega
    · unfold w; split <;> omega
    · unfold w; split <;> omega
    · rw [Int.cast_add,Int.cast_add,e]
  cases u <;> cases v <;> simp [w] at eq ⊢ <;> omega

def hotPoint (p r s h : ℕ) (t : Row) : Pt (ZMod p) :=
  ⟨(w r s h t.1.1 t.2.1 : ZMod p), (w r s h t.1.2.1 t.2.2.1 : ZMod p),
   (w r s h t.1.2.2 t.2.2.2 : ZMod p)⟩

def hotBox (p r s h : ℕ) := (rows s).image (hotPoint p r s h)

theorem hotBox_card (hr : 11*r ≤ p) (hs : 2*s+4*h ≤ r) :
    32*s^3 ≤ (hotBox p r s h).card := by
  unfold hotBox
  rw [card_image_iff.mpr ?_]
  · exact rows_card s
  rintro ⟨⟨a,b,c⟩,u,v,w'⟩ ht ⟨⟨i,j,l⟩,x,y,z⟩ hq e
  simp only [Finset.mem_coe, rows, mem_sigma, box, mem_product, mem_range] at ht hq
  obtain ⟨rfl,rfl⟩ := w_inj hr hs ht.1.1 hq.1.1 (u := u) (v := x) (congrArg Pt.x e)
  obtain ⟨rfl,rfl⟩ := w_inj hr hs ht.1.2.1 hq.1.2.1 (u := v) (v := y) (congrArg Pt.y e)
  obtain ⟨rfl,rfl⟩ := w_inj hr hs ht.1.2.2 hq.1.2.2 (u := w') (v := z) (congrArg Pt.z e)
  rfl


theorem hot_int {x y z : ℤ} (hr : 11*r ≤ p)
    (hx : -(r:ℤ) ≤ x ∧ x ≤ r) (hy : -(r:ℤ) ≤ y ∧ y ≤ r) (hz : -(r:ℤ) ≤ z ∧ z ≤ r)
    (hgap : (r:ℤ) < x-y ∨ (r:ℤ) < x-z ∨ (r:ℤ) < y-x ∨
            (r:ℤ) < y-z ∨ (r:ℤ) < z-x ∨ (r:ℤ) < z-y) :
    (⟨(x : ZMod p),y,z⟩ : Pt (ZMod p)) ∈ hotSet p r := by
  have hp := (Fact.out : p.Prime).pos
  have hr' : 2*r < p := by omega
  have near : small r ((y : ZMod p) - (z : ZMod p)) = true ∨ small r ((x : ZMod p) - (z : ZMod p)) = true ∨
      small r ((x : ZMod p) - (y : ZMod p)) = true := by
    have h : (-(r:ℤ) ≤ y-z ∧ y-z ≤ r) ∨ (-(r:ℤ) ≤ x-z ∧ x-z ≤ r) ∨
        (-(r:ℤ) ≤ x-y ∧ x-y ≤ r) := by omega
    rcases h with h|h|h
    · exact Or.inl (by rw [← Int.cast_sub]; exact int_small hr' _ h.1 h.2)
    · exact Or.inr (Or.inl (by rw [← Int.cast_sub]; exact int_small hr' _ h.1 h.2))
    · exact Or.inr (Or.inr (by rw [← Int.cast_sub]; exact int_small hr' _ h.1 h.2))
  have far (a b : ℤ) (ha : a ≤ r) (hb : -(r:ℤ) ≤ b) (h : (r:ℤ) < a-b) :
      small r ((a : ZMod p) - (b : ZMod p)) = false := by
    rw [← Int.cast_sub]
    exact int_away _ h (by omega)
  have notall : ¬ (small r ((y : ZMod p) - (z : ZMod p)) = true ∧
      small r ((x : ZMod p) - (z : ZMod p)) = true ∧ small r ((x : ZMod p) - (y : ZMod p)) = true) := by
    rintro ⟨yz,xz,xy⟩
    rcases hgap with h|h|h|h|h|h
    · rw [far x y hx.2 hy.1 h] at xy; contradiction
    · rw [far x z hx.2 hz.1 h] at xz; contradiction
    · rw [small_rev r hr',far y x hy.2 hx.1 h] at xy; contradiction
    · rw [far y z hy.2 hz.1 h] at yz; contradiction
    · rw [small_rev r hr',far z x hz.2 hx.1 h] at xz; contradiction
    · rw [small_rev r hr',far z y hz.2 hy.1 h] at yz; contradiction
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  simp only [mask,Mask.hot,int_small hr' _ hx.1 hx.2,int_small hr' _ hy.1 hy.2,
    int_small hr' _ hz.1 hz.2,Bool.true_and,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff,ne_eq,and_assoc,or_assoc]
  exact ⟨near,notall⟩

omit [Fact p.Prime] in
theorem gap (hs : 2*s+4*h ≤ r) {a b i j : ℕ} {u v : Bool}
    (hj : j < h) (hc : u = true ∧ v = false ∧ b ≤ a) :
    (r:ℤ) < w r s h a u + i - (w r s h b v + j) := by
  rcases hc with ⟨rfl,rfl,hba⟩
  simp only [w, ite_true, Bool.false_eq_true, ite_false]
  omega

theorem hot_shifts (hr : 11*r ≤ p) (hs : 2*s+4*h ≤ r) :
    ∀ P ∈ hotBox p r s h, ∀ U ∈ shifts p h, shift P U ∈ hotSet p r := by
  intro P hP U hU
  obtain ⟨⟨⟨a,b,c⟩,u,v,d⟩,ht,rfl⟩ := mem_image.mp hP
  obtain ⟨⟨i,j,l⟩,hu,rfl⟩ := mem_image.mp hU
  simp only [rows,mem_sigma,box,mem_product,mem_range,signs,mem_filter,cross] at ht
  simp only [mem_product,mem_range] at hu
  obtain ⟨⟨ha,hb,hc⟩,_,hcross⟩ := ht
  obtain ⟨hi,hj,hl⟩ := hu
  have e := hot_int hr (w_range hs ha hi u) (w_range hs hb hj v) (w_range hs hc hl d)
  push_cast at e
  apply e
  rcases hcross with g|g|g|g|g|g
  · exact Or.inl (gap hs hj g)
  · exact Or.inr (Or.inl (gap hs hl g))
  · exact Or.inr (Or.inr (Or.inl (gap hs hi g)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (gap hs hl g))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (gap hs hi g)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap hs hj g)))))


/-- Two separated intervals of s consecutive integers, padded for the shifts. -/
def q (p s a : ℕ) (b : Bool) := ((if b then 3*p else p) + 3 - 2*s)/4 + a

omit [Fact p.Prime] in
theorem q_bounds (hr : 11*r ≤ p) (hs : 2*s+4*h ≤ r)
    {a i : ℕ} (ha : a < s) (hi : i < h) (b : Bool) :
    q p s a b + i < p ∧
    (if b then 3*p else p) ≤ 4*(q p s a b + i)+r ∧
    4*(q p s a b + i) ≤ (if b then 3*p else p)+r := by
  unfold q
  split <;> omega

theorem q_inj (hr : 11*r ≤ p) (hs : 2*s+4*h ≤ r) (hh : 0 < h)
    {a i : ℕ} {u v : Bool} (ha : a < s) (hi : i < s)
    (e : (q p s a u : ZMod p) = (q p s i v : ZMod p)) : a = i ∧ u = v := by
  have h₁ := (q_bounds hr hs ha hh u)
  have h₂ := (q_bounds hr hs hi hh v)
  simp only [Nat.add_zero] at h₁ h₂
  have he := congrArg ZMod.val e
  rw [ZMod.val_natCast_of_lt h₁.1,ZMod.val_natCast_of_lt h₂.1] at he
  cases u <;> cases v <;> simp [q] at h₁ h₂ he ⊢ <;> omega

def qPoint (p s : ℕ) (t : Bool × Triple) : Pt (ZMod p) :=
  ⟨q p s t.2.1 t.1, q p s t.2.2.1 t.1, q p s t.2.2.2 (!t.1)⟩

def qBox (p s : ℕ) := ((univ : Finset Bool) ×ˢ box s).image (qPoint p s)

theorem qBox_card (hr : 11*r ≤ p) (hs : 2*s+4*h ≤ r) (hh : 0 < h) :
    (qBox p s).card = 2*s^3 := by
  unfold qBox
  rw [card_image_iff.mpr ?_,card_product,box_card]
  · simp
  rintro ⟨u,a,b,c⟩ ht ⟨v,i,j,l⟩ hq e
  simp only [Finset.mem_coe, box, mem_product, mem_range] at ht hq
  obtain ⟨rfl,rfl⟩ := q_inj hr hs hh ht.2.1 hq.2.1 (u := u) (v := v) (congrArg Pt.x e)
  obtain ⟨rfl,_⟩ := q_inj hr hs hh ht.2.2.1 hq.2.2.1 (u := u) (v := u) (congrArg Pt.y e)
  obtain ⟨rfl,_⟩ := q_inj hr hs hh ht.2.2.2 hq.2.2.2 (u := !u) (v := !u) (congrArg Pt.z e)
  rfl

theorem q_shift (hr : 11*r ≤ p) (hs : 2*s+4*h ≤ r)
    {a i : ℕ} (ha : a < s) (hi : i < h) (b : Bool) :
    (if b then 3*p else p) ≤ 4*((q p s a b : ZMod p)+(i : ZMod p)).val+r ∧
    4*((q p s a b : ZMod p)+(i : ZMod p)).val ≤ (if b then 3*p else p)+r := by
  have bounds := q_bounds hr hs ha hi b
  rw [← Nat.cast_add,ZMod.val_natCast_of_lt bounds.1]
  exact bounds.2

theorem quarter_shifts (hr : 11*r ≤ p) (hs : 2*s+4*h ≤ r) :
    ∀ P ∈ qBox p s, ∀ U ∈ shifts p h, shift P U ∈ quarter p r := by
  intro P hP U hU
  obtain ⟨⟨b,a,c,d⟩,ht,rfl⟩ := mem_image.mp hP
  obtain ⟨⟨i,j,l⟩,hu,rfl⟩ := mem_image.mp hU
  simp only [box,mem_product,mem_range] at ht
  simp only [mem_product,mem_range] at hu
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  cases b
  · exact Or.inl ⟨q_shift hr hs ht.2.1 hu.1 false,
      q_shift hr hs ht.2.2.1 hu.2.1 false,q_shift hr hs ht.2.2.2 hu.2.2 true⟩
  · exact Or.inr ⟨q_shift hr hs ht.2.1 hu.1 true,
      q_shift hr hs ht.2.2.1 hu.2.1 true,q_shift hr hs ht.2.2.2 hu.2.2 false⟩

end Volume

theorem volume_count {p r s h H : ℕ} [Fact p.Prime] (k : ZMod p)
    (ht : (2 : ZMod p) ≠ 0) (hk : ¬IsSquare k) (hr : 11*r ≤ p)
    (hs : 2*s+4*h ≤ r) (hh : 0 < h) (hw : p^2 ≤ h^3) (hp : 5*H^2 ≤ p) :
    34*H*s^3 ≤ H*p*((surface k ∩ hotSet p r).card +
      (surface k ∩ quarter p r).card) + 2*p^3 := by
  have hw' : p^2 ≤ (shifts p h).card := by rwa [shifts_card (by omega : h ≤ p)]
  have h₁ := spread k _ _ _ ht hk hw' hp (Volume.hot_shifts hr hs)
  have h₂ := spread k _ _ _ ht hk hw' hp (Volume.quarter_shifts hr hs)
  rw [Volume.qBox_card hr hs hh] at h₂
  have h₃ := Nat.mul_le_mul_left H (Volume.hotBox_card hr hs)
  linarith only [h₁,h₂,h₃]

end Cube
