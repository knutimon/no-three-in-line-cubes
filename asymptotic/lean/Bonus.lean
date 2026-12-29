import Regions
/- Negative diagonals. We retain the corner rule of 00sodj and add
two reflected quarter boxes. -/
namespace Cube
open Finset Kind

set_option maxHeartbeats 2400000
theorem maskFacts (s : Mask) :
    s.r₁.special = s.special ∧ s.r₂.special = s.special ∧ s.r₃.special = s.special ∧
    (s.hot = true → s.special = true) ∧
    (s.drop = true → s.kind.size = 0 ∧ s.hot = false) ∧
    (s.xok = true → s.special = true → s.e = true ∨ s.f = true) ∧
    (s.yok = true → s.special = true → s.d = true ∨ s.f = true) := by
  rcases s with ⟨a,b,c,d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide +kernel

variable {p : ℕ} [Fact p.Prime] (r : ℕ)

def emptyHere (P : Pt (ZMod p)) : Bool :=
  (mask r P).drop || decide (P ∈ quarter p r)

theorem nearInt {x : ZMod p} (hx : small r x = true) :
    ∃ a : ℤ, -(r:ℤ) ≤ a ∧ a ≤ r ∧ (a : ZMod p) = x := by
  have h := (small_iff r x).mp hx
  refine ⟨(base r x : ℤ) - r, by omega, by omega, ?_⟩
  push_cast
  simp [base_cast]

theorem farInt (a : ℤ) (h : ((r:ℤ) < a ∧ a+r < p) ∨
    (a < -(r:ℤ) ∧ -(p:ℤ) < a-r)) : small r (a : ZMod p) = false := by
  rcases h with h|h
  · exact int_away a h.1 h.2
  · have e := int_away (p:=p) (r:=r) (a+p) (by omega) (by omega)
    simpa using e

theorem quarterFacts {P : Pt (ZMod p)} (hr : 11*r ≤ p) (hq : P ∈ quarter p r) :
    mask r P = ⟨false,false,false,false,false,true⟩ ∧
    (mask r (N₁ P)).xok = true ∧ (mask r (N₂ P)).yok = true ∧
    small (2*r) P.x = false ∧ small (2*r) P.y = false := by
  have hp := (Fact.out : p.Prime).pos
  have hr' : 2*r < p := by omega
  have H := (mem_filter.mp hq).2
  have hx : small r P.x = false := by
    simpa using (int_away (p:=p) (r:=r) (P.x.val : ℤ) (by omega) (by omega))
  have hy : small r P.y = false := by
    simpa using (int_away (p:=p) (r:=r) (P.y.val : ℤ) (by omega) (by omega))
  have hz : small r P.z = false := by
    simpa using (int_away (p:=p) (r:=r) (P.z.val : ℤ) (by omega) (by omega))
  have hxy : small r (P.x - P.y) = true := by
    simpa using (int_small hr' ((P.x.val : ℤ)-P.y.val) (by omega) (by omega))
  have hxz : small r (P.x - P.z) = false := by
    simpa using (farInt (p:=p) r ((P.x.val : ℤ)-P.z.val) (by omega))
  have hyz : small r (P.y - P.z) = false := by
    simpa using (farInt (p:=p) r ((P.y.val : ℤ)-P.z.val) (by omega))
  have hx' : small (2*r) P.x = false := by
    simpa using (int_away (p:=p) (r:=2*r) (P.x.val : ℤ) (by omega) (by omega))
  have hy' : small (2*r) P.y = false := by
    simpa using (int_away (p:=p) (r:=2*r) (P.y.val : ℤ) (by omega) (by omega))
  have nm (a b : ZMod p) (e :
      (-(r:ℤ) ≤ (a.val:ℤ)-3*b.val ∧ (a.val:ℤ)-3*b.val ≤ r) ∨
      (-(r:ℤ) ≤ (a.val:ℤ)-3*b.val+2*p ∧ (a.val:ℤ)-3*b.val+2*p ≤ r)) :
      small r (a-3*b) = true := by
    rcases e with e|e
    · simpa using int_small hr' _ e.1 e.2
    · simpa using int_small hr' _ e.1 e.2
  have np (a b : ZMod p) (e :
      (-(r:ℤ) ≤ (a.val:ℤ)+3*b.val-p ∧ (a.val:ℤ)+3*b.val-p ≤ r) ∨
      (-(r:ℤ) ≤ (a.val:ℤ)+3*b.val-3*p ∧ (a.val:ℤ)+3*b.val-3*p ≤ r)) :
      small r (a+3*b) = true := by
    rcases e with e|e
    · simpa using int_small hr' _ e.1 e.2
    · simpa using int_small hr' _ e.1 e.2
  simp [mask, hx, hy, hz, hxy, hxz, hyz, Mask.xok, Mask.yok, N₁, N₂,
    nm P.z P.x (by omega), nm P.z P.y (by omega), np P.y P.x (by omega),
    np P.x P.y (by omega), hx', hy']

theorem awayBonus {x y z : ZMod p} (hr : 11*r ≤ p) (hx : small r x = false)
    (hy : small r y = true) (hz : small r z = true)
    (h : small r (x - z) = true ∨ small r (x - y) = true) :
    small (2*r) x = true ∧ small r (x - (z - 3*x)) = false ∧
    small r (x - (y + 3*x)) = false := by
  have hp := (Fact.out : p.Prime).pos
  have h2 : small (2*r) x = true := by
    have step (t : ZMod p) (ht : small r t = true) (hu : small r (x-t) = true) :
        small (2*r) x = true := by
      obtain ⟨a,al,au,ha⟩ := nearInt r ht
      obtain ⟨b,bl,bu,hb⟩ := nearInt r hu
      have e := int_small (p:=p) (r:=2*r) (by omega) (b+a) (by omega) (by omega)
      rw [Int.cast_add, hb, ha, sub_add_cancel] at e
      exact e
    exact h.elim (step z hz) (step y hy)
  obtain ⟨a,al,au,ha⟩ := nearInt (2*r) h2
  obtain ⟨b,bl,bu,hb⟩ := nearInt r hy
  obtain ⟨c,cl,cu,hc⟩ := nearInt r hz
  have e : a < -(r:ℤ) ∨ (r:ℤ) < a := by
    by_contra! h'
    have t := int_small (p:=p) (r:=r) (by omega) a (by omega) (by omega)
    rw [ha,hx] at t
    contradiction
  refine ⟨h2, ?_, ?_⟩
  · simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, ha, hc] using
      (farInt (p:=p) r (a-(c-3*a)) (by omega))
  · simpa only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, ha, hb] using
      (farInt (p:=p) r (a-(b+3*a)) (by omega))

theorem specialNotBonus {P : Pt (ZMod p)} (hr : 11*r ≤ p) (hs : (mask r P).special = true) :
    ((mask r P).xok = true → emptyHere r (N₁ P) = false) ∧
    ((mask r P).yok = true → emptyHere r (N₂ P) = false) := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨hx,hy⟩ := (maskFacts (mask r P)).2.2.2.2.2
  constructor
  · intro a
    have h := hx a hs
    simp only [Mask.xok, mask, Bool.and_eq_true, Bool.not_eq_true'] at a
    obtain ⟨w,b,c⟩ := awayBonus r hr a.1.1 a.1.2 a.2 h
    have hq : N₁ P ∉ quarter p r := by
      intro hj
      have t := (quarterFacts r hr hj).2.2.2.1
      exact Bool.false_ne_true (t.symm.trans w)
    rw [emptyHere, decide_eq_false_iff_not.mpr hq]
    simp [mask, N₁, Mask.drop, two, b, c]
  · intro a
    have h := hy a hs
    simp only [Mask.yok, mask, Bool.and_eq_true, Bool.not_eq_true'] at a
    change small r (P.y - P.z) = true ∨ small r (P.x - P.y) = true at h
    rw [small_rev r (by omega : 2*r < p) P.y P.x] at h
    obtain ⟨w,b,c⟩ := awayBonus r hr a.1.2 a.1.1 a.2 h
    have hq : N₂ P ∉ quarter p r := by
      intro hj
      have t := (quarterFacts r hr hj).2.2.2.2
      exact Bool.false_ne_true (t.symm.trans w)
    rw [small_rev r (by omega : 2*r < p) (P.z - 3*P.y) P.y] at b
    rw [emptyHere, decide_eq_false_iff_not.mpr hq]
    simp [mask, N₂, Mask.drop, two, b, c]
end Cube
