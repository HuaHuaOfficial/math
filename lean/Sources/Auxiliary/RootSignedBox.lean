import AstraBoxError

/-! Actual residue counts in centered integer boxes, including negative coordinates. -/
noncomputable section
open scoped BigOperators Classical
namespace G5.RootSignedBox
open G5.AstraBoxError

def coords (d u : ℕ) (A B : ℝ) : Finset ℤ :=
  (steps d u A B).image (fun j ↦ (u:ℤ)+d*j)

theorem coords_iff {d u : ℕ} (hd : 0<d) {A B : ℝ} {x : ℤ} :
    x∈coords d u A B ↔ (x:ZMod d)=(u:ZMod d) ∧ A≤(x:ℝ) ∧ (x:ℝ)≤B := by
  rw [coords,Finset.mem_image]
  constructor
  · rintro ⟨j,hj,he⟩
    have hj' := (steps_iff hd).mp hj
    have hx : (x:ℝ)=(u:ℝ)+d*j := by exact_mod_cast he.symm
    refine ⟨?_,by rw [hx];exact hj'⟩
    rw [← he]
    push_cast
    simp
  · rintro ⟨hc,hl,hr⟩
    have hc' : ((u:ℤ):ZMod d)=(x:ZMod d) := by simpa using hc.symm
    obtain ⟨j,hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (u:ℤ) x d).mp hc'
    have he : (u:ℤ)+d*j=x := by linarith
    refine ⟨j,(steps_iff hd).mpr ?_,he⟩
    have hx : (x:ℝ)=(u:ℝ)+d*j := by exact_mod_cast he.symm
    rw [← hx]
    exact ⟨hl,hr⟩

theorem coords_card {d : ℕ} (hd : 0<d) (u : ℕ) (A B : ℝ) :
    (coords d u A B).card=(steps d u A B).card := by
  apply Finset.card_image_of_injOn
  intro i hi j hj he
  exact mul_left_cancel₀ (by exact_mod_cast hd.ne' : (d:ℤ)≠0) (add_left_cancel he)

theorem coords_error {d : ℕ} (hd : 0<d) (u : ℕ) {A B : ℝ} (hle : A≤B) :
    |((coords d u A B).card:ℝ)-(B-A)/d|≤1 := by
  have he := interval_error (div_le_div_of_nonneg_right
    (sub_le_sub_right hle (u:ℝ)) (by positivity : (0:ℝ)≤d))
  rw [coords_card hd,steps]
  convert he using 2
  ring

def square (Y : ℕ) : Finset (ℤ×ℤ) :=
  (Finset.Icc (-(Y:ℤ)) (Y:ℤ)) ×ˢ (Finset.Icc (-(Y:ℤ)) (Y:ℤ))

def red (d : ℕ) (z : ℤ×ℤ) : ZMod d × ZMod d := (z.1,z.2)

theorem fiber_error {d : ℕ} [NeZero d] (Y : ℕ) (w : ZMod d × ZMod d) :
    |(((square Y).filter (fun z ↦ red d z=w)).card:ℝ)-(2*(Y:ℝ)/d)^2| ≤
      4*(Y:ℝ)/d+1 := by
  have hd : 0<d := NeZero.pos d
  have hY0 : (0:ℝ)≤Y := Nat.cast_nonneg Y
  have he : (square Y).filter (fun z ↦ red d z=w) =
      coords d w.1.val (-(Y:ℝ)) Y ×ˢ coords d w.2.val (-(Y:ℝ)) Y := by
    ext z
    rw [Finset.mem_filter, square, Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc,
      Finset.mem_product,coords_iff hd,coords_iff hd]
    rcases w with ⟨u,v⟩
    simp only [ZMod.natCast_zmod_val,red,Prod.mk.injEq]
    have hx : (-(Y:ℤ)≤z.1 ∧ z.1≤Y) ↔ (-(Y:ℝ)≤(z.1:ℝ) ∧ (z.1:ℝ)≤Y) := by
      exact_mod_cast Iff.rfl
    have hy : (-(Y:ℤ)≤z.2 ∧ z.2≤Y) ↔ (-(Y:ℝ)≤(z.2:ℝ) ∧ (z.2:ℝ)≤Y) := by
      exact_mod_cast Iff.rfl
    rw [hx,hy]
    tauto
  have hx := coords_error hd w.1.val (show -(Y:ℝ)≤Y by linarith)
  have hy := coords_error hd w.2.val (show -(Y:ℝ)≤Y by linarith)
  rw [show (Y:ℝ)-(-Y)=2*Y by ring] at hx hy
  rw [he,Finset.card_product,Nat.cast_mul]
  convert product_error (by positivity : (0:ℝ)≤2*Y/d) hx hy using 1
  ring

theorem box_error {d : ℕ} [NeZero d] (Y : ℕ) (S : Finset (ZMod d × ZMod d)) :
    |(((square Y).filter (fun z ↦ red d z∈S)).card:ℝ)-S.card*(2*(Y:ℝ)/d)^2| ≤
      S.card*(4*(Y:ℝ)/d+1) := by
  rw [← Finset.sum_card_fiberwise_eq_card_filter (square Y) S (red d),Nat.cast_sum]
  have he : (S.card:ℝ)*(2*(Y:ℝ)/d)^2=∑ _∈S,(2*(Y:ℝ)/d)^2 := by simp
  rw [he,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _∈S,(4*(Y:ℝ)/d+1) := Finset.sum_le_sum (fun w _ ↦ fiber_error Y w)
    _ = _ := by simp [mul_add]

end G5.RootSignedBox
#print axioms G5.RootSignedBox.coords_error
#print axioms G5.RootSignedBox.fiber_error
#print axioms G5.RootSignedBox.box_error
