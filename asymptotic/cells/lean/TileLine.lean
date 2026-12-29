import TileCheck

/- A line contains a pair in the same residue class. Extract an oriented
   primitive direction and the integer parameter of the third point.
   The surface and its field_cap and chord lemmas are from CubeDensity. -/
namespace Cube.Tiles

private def flatDirs : List V := [⟨1,0,0⟩, ⟨0,1,0⟩, ⟨0,0,1⟩, ⟨1,1,1⟩]

private theorem orient (d : V)
    (hx : -1 ≤ d.x ∧ d.x ≤ 1) (hy : -1 ≤ d.y ∧ d.y ≤ 1)
    (hz : -1 ≤ d.z ∧ d.z ≤ 1) (hne : d ≠ ⟨0,0,0⟩) :
    d ∈ dirs ++ banned ++ flatDirs ∨ sm (-1) d ∈ dirs ++ banned ++ flatDirs := by
  obtain ⟨x,y,z⟩ := d
  dsimp only at hx hy hz
  have tri (a : ℤ) (h : -1 ≤ a ∧ a ≤ 1) : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  rcases tri x hx with rfl|rfl|rfl <;>
    rcases tri y hy with rfl|rfl|rfl <;>
    rcases tri z hz with rfl|rfl|rfl <;>
    first | exact False.elim (hne rfl) | decide +kernel

private theorem unit_dir {d : V} (h : d ∈ dirs ++ banned ++ flatDirs) :
    d.x = 1 ∨ d.y = 1 ∨ d.z = 1 := by
  simp [dirs,banned,flatDirs] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem small_diff {p : ℕ} {x y : ℤ} (h : (x : ZMod p) = (y : ZMod p))
    (h₁ : x-y < 2*(p:ℤ)) (h₂ : y-x < 2*(p:ℤ)) :
    ∃ t : ℤ, (-1 ≤ t ∧ t ≤ 1) ∧ y = x + (p:ℤ)*t := by
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub x y p).mp h
  have lo : -2 < t := by
    apply lt_of_mul_lt_mul_left (a := (p:ℤ)) _ (by omega)
    omega
  have hi : t < 2 := by
    apply lt_of_mul_lt_mul_left (a := (p:ℤ)) _ (by omega)
    omega
  exact ⟨t, by omega, by omega⟩

private theorem int_parameter {X d W : V} {p : ℕ} (hp : (p : ℤ) ≠ 0)
    (hd : d.x = 1 ∨ d.y = 1 ∨ d.z = 1) (h : Col X (step X d p) W) :
    ∃ m : ℤ, W = step X d m := by
  simp only [Col,step,add,sm,add_sub_cancel_left,mul_assoc] at h
  obtain ⟨hxy,hxz,hyz⟩ := h
  have a := mul_left_cancel₀ hp hxy
  have b := mul_left_cancel₀ hp hxz
  have c := mul_left_cancel₀ hp hyz
  rcases hd with hx|hy|hz
  · simp only [hx,one_mul] at a b
    refine ⟨W.x-X.x, Pt.ext ?_ ?_ ?_⟩ <;> simp only [step,add,sm,hx]
    · ring
    · linear_combination a
    · linear_combination b
  · simp only [hy,one_mul] at a c
    refine ⟨W.y-X.y, Pt.ext ?_ ?_ ?_⟩ <;> simp only [step,add,sm,hy]
    · linear_combination -a
    · ring
    · linear_combination c
  · simp only [hz,one_mul] at b c
    refine ⟨W.z-X.z, Pt.ext ?_ ?_ ?_⟩ <;> simp only [step,add,sm,hz]
    · linear_combination -b
    · linear_combination -c
    · ring

private theorem residue_chord {p : ℕ} [Fact p.Prime] (k : ZMod p)
    (ht : (2 : ZMod p) ≠ 0) (hk : ¬IsSquare k)
    (X d : V) (m : ℤ) (hm : (m : ZMod p) ≠ 0)
    (hu : d.x = 1 ∨ d.y = 1 ∨ d.z = 1)
    (ha : Q (reduce p X) = k) (hb : Q (reduce p (step X d m)) = k) :
    Q (reduce p d) ≠ 0 := by
  have ne : reduce p X ≠ reduce p (step X d m) := by
    intro e
    apply hm
    rcases hu with hx|hy|hz
    · simpa [reduce,step,add,sm,hx,eq_comm] using congrArg Pt.x e
    · simpa [reduce,step,add,sm,hy,eq_comm] using congrArg Pt.y e
    · simpa [reduce,step,add,sm,hz,eq_comm] using congrArg Pt.z e
  have hh := chord ht hk ha hb ne
  have scale : Q (diff (reduce p (step X d m)) (reduce p X)) =
      (m : ZMod p)^2 * Q (reduce p d) := by
    simp only [Q,diff,reduce,step,add,sm,Int.cast_add,Int.cast_mul]
    ring
  intro eh
  exact hh (by rw [scale,eh,mul_zero])

private theorem no_flat {p : ℕ} [Fact p.Prime] {d : V} (h : Q (reduce p d) ≠ 0) :
    d ∉ flatDirs := by
  intro hd
  apply h
  simp [flatDirs] at hd
  rcases hd with rfl|rfl|rfl|rfl <;> simp [reduce,Q]
  ring

private theorem step_parameter {p : ℕ} [Fact p.Prime] (X d : V) (m : ℤ)
    (hm : (m : ZMod p) ≠ 0) (hd : d ∈ dirs) (hq : Q (reduce p d) ≠ 0)
    (h : Q (reduce p (step X d m)) = Q (reduce p X)) :
    ∃ j : ℤ, m = lin d X + j*p := by
  have eq : Q (reduce p (step X d m)) - Q (reduce p X) =
      Q (reduce p d) * (m : ZMod p) * ((m : ZMod p) - (lin d X : ZMod p)) := by
    simp [dirs] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [Q,reduce,step,add,sm,lin] <;> ring
  have hcast : (lin d X : ZMod p) = (m : ZMod p) := by
    rw [h, sub_self] at eq
    exact (sub_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left (mul_ne_zero hq hm))).symm
  obtain ⟨j,hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp hcast
  exact ⟨j, by rw [mul_comm j]; omega⟩

private def Conflict (p : ℕ) (S : Finset V) : Prop :=
  ∃ X ∈ S, ∃ d ∈ dirs ++ banned, step X d p ∈ S ∧
    ∃ m : ℤ, step X d m ∈ S ∧ (d ∈ dirs → ∃ j : ℤ, m = lin d X + j*p)

private def Narrow (p : ℕ) (S : Finset V) : Prop :=
  ∀ X ∈ S, ∀ Y ∈ S,
    X.x - Y.x < 2*(p:ℤ) ∧ X.y - Y.y < 2*(p:ℤ) ∧ X.z - Y.z < 2*(p:ℤ)

private theorem oriented_pair {p : ℕ} [Fact p.Prime] (k : ZMod p)
    (ht : (2 : ZMod p) ≠ 0) (hk : ¬IsSquare k)
    (S : Finset V) (hon : ∀ X ∈ S, Q (reduce p X) = k) (hwidth : Narrow p S)
    {X d W : V} (hd : d ∈ dirs ++ banned ++ flatDirs)
    (ha : X ∈ S) (hb : step X d p ∈ S) (hc : W ∈ S)
    (hac : X ≠ W) (hbc : step X d p ≠ W) (hcol : Col X (step X d p) W) :
    Conflict p S := by
  have hu := unit_dir hd
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨m,rfl⟩ := int_parameter hp hu hcol
  have hm : (m : ZMod p) ≠ 0 := by
    intro he
    obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp he
    have mb : m < 2*(p:ℤ) ∧ (p:ℤ)-m < 2*(p:ℤ) := by
      have h₁ := hwidth _ hc _ ha
      have h₂ := hwidth _ hb _ hc
      rcases hu with hx|hy|hz
      · simp only [step,add,sm,hx,mul_one] at h₁ h₂
        omega
      · simp only [step,add,sm,hy,mul_one] at h₁ h₂
        omega
      · simp only [step,add,sm,hz,mul_one] at h₁ h₂
        omega
    have lo : -1 < j := by
      apply lt_of_mul_lt_mul_left (a := (p:ℤ)) _ (by omega)
      omega
    have hi : j < 2 := by
      apply lt_of_mul_lt_mul_left (a := (p:ℤ)) _ (by omega)
      omega
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · apply hac
      simp [hj,step,add,sm]
    · apply hbc
      simp [hj]
  have hq := residue_chord k ht hk X d m hm hu (hon _ ha) (hon _ hc)
  have hd' := (List.mem_append.mp hd).resolve_right (no_flat hq)
  exact ⟨X, ha, d, hd', hb, m, hc, fun hmem =>
    step_parameter X d m hm hmem hq ((hon _ hc).trans (hon _ ha).symm)⟩

private theorem repeated_pair {p : ℕ} [Fact p.Prime] (k : ZMod p)
    (ht : (2 : ZMod p) ≠ 0) (hk : ¬IsSquare k)
    (S : Finset V) (hon : ∀ X ∈ S, Q (reduce p X) = k) (hwidth : Narrow p S)
    {A B D : V} (ha : A ∈ S) (hb : B ∈ S) (hc : D ∈ S)
    (hab : A ≠ B) (hac : A ≠ D) (hbc : B ≠ D) (hcol : Col A B D)
    (he : reduce p A = reduce p B) : Conflict p S := by
  have h₁ := hwidth _ ha _ hb
  have h₂ := hwidth _ hb _ ha
  obtain ⟨x, hx, bx⟩ := small_diff (p := p) (x := A.x) (y := B.x)
    (congrArg Pt.x he) h₁.1 h₂.1
  obtain ⟨y, hy, by'⟩ := small_diff (p := p) (x := A.y) (y := B.y)
    (congrArg Pt.y he) h₁.2.1 h₂.2.1
  obtain ⟨z, hz, bz⟩ := small_diff (p := p) (x := A.z) (y := B.z)
    (congrArg Pt.z he) h₁.2.2 h₂.2.2
  let d : V := ⟨x,y,z⟩
  have bf : B = step A d p := Pt.ext bx by' bz
  have af : A = step B (sm (-1) d) p := by
    rw [bf]
    apply Pt.ext <;> simp only [step,add,sm] <;> ring
  have hd : d ≠ ⟨0,0,0⟩ := by
    intro ez
    apply hab
    rw [bf,ez]
    simp [step,add,sm]
  rcases orient d hx hy hz hd with hd|hd
  · rw [bf] at hb hbc hcol
    exact oriented_pair k ht hk S hon hwidth hd ha hb hc hac hbc hcol
  · have hcol' : Col B A D := hcol.cycle.swap
    rw [af] at ha hac hcol'
    exact oriented_pair k ht hk S hon hwidth hd hb ha hc hbc hac hcol'

/-- Three distinct points on a real line give a pair investigated by the table.
    The third point is an integer step. For each of the six active directions
    its parameter agrees with the table's linear form modulo the prime. -/
theorem bad_pair {p : ℕ} [Fact p.Prime] (k : ZMod p)
    (ht : (2 : ZMod p) ≠ 0) (hk : ¬IsSquare k)
    (S : Finset V) (hon : ∀ X ∈ S, Q (reduce p X) = k)
    (hwidth : ∀ X ∈ S, ∀ Y ∈ S, X.x - Y.x < 2*(p:ℤ) ∧ X.y - Y.y < 2*(p:ℤ) ∧ X.z - Y.z < 2*(p:ℤ))
    {A B D : V} (ha : A ∈ S) (hb : B ∈ S) (hc : D ∈ S)
    (hab : A ≠ B) (hac : A ≠ D) (hbc : B ≠ D) (hcol : Col A B D) :
    ∃ X ∈ S, ∃ d ∈ dirs ++ banned, step X d p ∈ S ∧
      ∃ m : ℤ, step X d m ∈ S ∧ (d ∈ dirs → ∃ j : ℤ, m = lin d X + j*p) := by
  by_cases e : reduce p A = reduce p B
  · exact repeated_pair k ht hk S hon hwidth ha hb hc hab hac hbc hcol e
  by_cases f : reduce p A = reduce p D
  · exact repeated_pair k ht hk S hon hwidth ha hc hb hac hab hbc.symm hcol.swap f
  by_cases g : reduce p B = reduce p D
  · exact repeated_pair k ht hk S hon hwidth hb hc ha hbc hab.symm hac.symm hcol.cycle g
  exfalso
  apply field_cap ht hk (hon _ ha) (hon _ hb) (hon _ hc) e f g
  rcases hcol with ⟨a,b,c⟩
  have u := congrArg (fun n : ℤ => (n : ZMod p)) a
  have v := congrArg (fun n : ℤ => (n : ZMod p)) b
  have w := congrArg (fun n : ℤ => (n : ZMod p)) c
  simp only [Int.cast_mul, Int.cast_sub] at u v w
  exact ⟨u,v,w⟩

#print axioms bad_pair

end Cube.Tiles
