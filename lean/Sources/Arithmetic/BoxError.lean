import AstraCRT

/-! Exact interval counting with a uniform endpoint error, and an
unweighted two-dimensional count for the original rectangular lattice. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
namespace G5.AstraBoxError
open DotsRaw DotsRectangle G5.AstraCount G5.AstraLattice
variable {a b u v M L d x y K : ℕ} {t η : ℚ} {H A B : ℝ} {j : ℤ}

def steps (M u : ℕ) (A B : ℝ) : Finset ℤ :=
  Finset.Icc ⌈(A-u)/M⌉ ⌊(B-u)/M⌋

def coords (M u : ℕ) (A B : ℝ) : Finset ℕ :=
  (steps M u A B).image (fun j => ((u:ℤ)+M*j).toNat)

theorem steps_iff (hm : 0<M) :
    j∈steps M u A B ↔ A≤(u:ℝ)+M*j ∧ (u:ℝ)+M*j≤B := by
  have hm' : (0:ℝ)<M := by exact_mod_cast hm
  rw [steps,Finset.mem_Icc,Int.ceil_le,Int.le_floor,div_le_iff₀ hm',le_div_iff₀ hm']
  constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith

theorem nonneg_step (hm : 0<M) (ha : 0≤A) (h : j∈steps M u A B) :
    0≤(u:ℤ)+M*j := by
  exact_mod_cast ha.trans ((steps_iff hm).mp h).1

theorem coords_iff (hm : 0<M) (ha : 0≤A) :
    x∈coords M u A B ↔ x ≡ u [MOD M] ∧ A≤x ∧ (x:ℝ)≤B := by
  rw [coords,Finset.mem_image]
  constructor
  · rintro ⟨j,hj,he⟩
    have hz : (x:ℤ)=(u:ℤ)+M*j := by
      rw [← he,Int.toNat_of_nonneg (nonneg_step hm ha hj)]
    have hxr : (x:ℝ)=(u:ℝ)+M*j := by exact_mod_cast hz
    refine ⟨Nat.ModEq.symm (Nat.modEq_iff_dvd.mpr ⟨j,by rw [hz];ring⟩),?_⟩
    rw [hxr]
    exact (steps_iff hm).mp hj
  · rintro ⟨hc,hl,hr⟩
    obtain ⟨j,hj⟩ := Nat.modEq_iff_dvd.mp hc.symm
    have hz : (x:ℤ)=(u:ℤ)+M*j := by linarith
    have hxr : (x:ℝ)=(u:ℝ)+M*j := by exact_mod_cast hz
    refine ⟨j,(steps_iff hm).mpr ?_,?_⟩
    · rw [← hxr]
      exact ⟨hl,hr⟩
    · rw [← hz,Int.toNat_natCast]

theorem coords_card (hm : 0<M) (ha : 0≤A) :
    (coords M u A B).card = (steps M u A B).card := by
  apply Finset.card_image_of_injOn
  intro i hi j hj he
  have hi' := nonneg_step hm ha (show i∈steps M u A B from hi)
  have hj' := nonneg_step hm ha (show j∈steps M u A B from hj)
  have hu := congrArg (fun n : ℕ => (n:ℤ)) he
  dsimp only at hu
  rw [Int.toNat_of_nonneg hi',Int.toNat_of_nonneg hj'] at hu
  exact mul_left_cancel₀ (by exact_mod_cast hm.ne' : (M:ℤ)≠0) (add_left_cancel hu)

theorem interval_error (hle : A≤B) :
    |((Finset.Icc ⌈A⌉ ⌊B⌋).card:ℝ) - (B-A)| ≤ 1 := by
  have hb := Int.lt_floor_add_one B
  have ha := Int.ceil_lt_add_one A
  have he : ⌈A⌉ ≤ ⌊B⌋+1 := Int.ceil_le.mpr (by push_cast; linarith)
  have hz : 0 ≤ ⌊B⌋ + 1 - ⌈A⌉ := sub_nonneg.mpr he
  rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg hz]
  push_cast
  exact abs_le.mpr ⟨by linarith, by linarith [Int.le_ceil A,Int.floor_le B]⟩

theorem coords_error (hm : 0<M) (ha : 0≤A) (hle : A≤B) (u : ℕ) :
    |((coords M u A B).card:ℝ) - (B-A)/M| ≤ 1 := by
  have h : (A-u)/M ≤ (B-u)/M :=
    div_le_div_of_nonneg_right (sub_le_sub_right hle _) (by positivity)
  have e := interval_error h
  rw [coords_card hm ha,steps]
  convert e using 2
  ring

theorem product_error {u v T : ℝ} (ht : 0≤T)
    (hu : |u-T|≤1) (hv : |v-T|≤1) : |u*v-T^2|≤2*T+1 := by
  have h₁ : |(u-T)*(v-T)|≤1 := by
    rw [abs_mul]
    simpa using mul_le_mul hu hv (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp hu).1 ht
  have h₃ := mul_le_mul_of_nonneg_right (abs_le.mp hu).2 ht
  have h₄ := mul_le_mul_of_nonneg_right (abs_le.mp hv).1 ht
  have h₅ := mul_le_mul_of_nonneg_right (abs_le.mp hv).2 ht
  obtain ⟨hl,hr⟩ := abs_le.mp h₁
  exact abs_le.mpr ⟨by linarith,by linarith⟩


theorem joint [NeZero d] (hc : L.Coprime d) (u : ℕ) (w : ZMod d) :
    ∃ q : ℕ, ∀ x : ℕ, x ≡ q [MOD L*d] ↔ x ≡ u [MOD L] ∧ (x:ZMod d)=w := by
  obtain ⟨q,hq,hq'⟩ := Nat.chineseRemainder hc u w.val
  have hw : (q:ZMod d)=w := ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hq').trans
    (ZMod.natCast_zmod_val _)
  refine ⟨q,?_⟩
  intro x
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hc, ← ZMod.natCast_eq_natCast_iff x q d, hw]
  exact and_congr (⟨fun e => e.trans hq,fun e => e.trans hq.symm⟩) Iff.rfl

theorem interval_mem (hh : 0<H) (c : ℝ) (η : ℚ) (n : ℕ) :
    |(n:ℝ)/H-c|≤(η:ℝ) ↔ (c-η)*H≤n ∧ (n:ℝ)≤(c+η)*H := by
  rw [abs_le, ← le_div_iff₀ hh, ← div_le_iff₀ hh]
  constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith

theorem lower_left (hr : Strict K t η) : 0 < (t:ℝ)-η ∧ 0 < (1:ℝ)-η := by
  have hη : (0:ℝ)<η := by exact_mod_cast hr.1
  have hi : Inside t η ((t:ℝ)-η) (1-η) := by
    unfold Inside
    rw [abs_le,abs_le]
    constructor <;> constructor <;> linarith
  obtain ⟨hy,hx,-⟩ := hr.2 _ _ hi
  exact ⟨hy.trans hx,hy⟩

def width (L d : ℕ) (η : ℚ) (H : ℝ) : ℝ := 2*(η:ℝ)*H/((L*d:ℕ):ℝ)

theorem fiber_error [NeZero d] (hl : 0<L) (hc : L.Coprime d) (hr : Strict K t η)
    (hh : 0<H) (a b : ℕ) (w : ZMod d × ZMod d) :
    |(((box L a b t η H).filter (fun z => red d z=w)).card:ℝ) - width L d η H ^ 2| ≤
      2*width L d η H + 1 := by
  obtain ⟨q,hq⟩ := joint hc a w.1
  obtain ⟨r,hr'⟩ := joint hc b w.2
  have hm : 0<L*d := Nat.mul_pos hl (NeZero.pos _)
  have hη : (0:ℝ)<η := by exact_mod_cast hr.1
  have hA := (mul_pos (lower_left hr).1 hh).le
  have hB := (mul_pos (lower_left hr).2 hh).le
  have he : (box L a b t η H).filter (fun z=>red d z=w) =
      (coords (L*d) q (((t:ℝ)-η)*H) (((t:ℝ)+η)*H)) ×ˢ
        (coords (L*d) r ((1-(η:ℝ))*H) ((1+(η:ℝ))*H)) := by
    ext ⟨x,y⟩
    rw [Finset.mem_filter, mem_box hh,Finset.mem_product,coords_iff hm hA,coords_iff hm hB,
      hq x,hr' y]
    rcases w with ⟨i,j⟩
    simp only [Inside, interval_mem hh,red,Prod.mk.injEq]
    tauto
  have hx := coords_error hm hA (show ((t:ℝ)-η)*H ≤ ((t:ℝ)+η)*H by
    exact mul_le_mul_of_nonneg_right (by linarith) hh.le) q
  have hy := coords_error hm hB (show (1-(η:ℝ))*H ≤ (1+(η:ℝ))*H by
    exact mul_le_mul_of_nonneg_right (by linarith) hh.le) r
  rw [show ((t:ℝ)+η)*H - ((t:ℝ)-η)*H = 2*(η:ℝ)*H by ring] at hx
  rw [show (1+(η:ℝ))*H - (1-(η:ℝ))*H = 2*(η:ℝ)*H by ring] at hy
  rw [he,Finset.card_product,Nat.cast_mul]
  exact product_error (T:=width L d η H) (by unfold width; positivity) hx hy

theorem box_error [NeZero d] (hl : 0<L) (hc : L.Coprime d) (hr : Strict K t η)
    (hh : 0<H) (a b : ℕ) (S : Finset (ZMod d × ZMod d)) :
    |(((box L a b t η H).filter (fun z => red d z∈S)).card:ℝ) -
      S.card*width L d η H ^ 2| ≤ S.card*(2*width L d η H + 1) := by
  rw [← Finset.sum_card_fiberwise_eq_card_filter (box L a b t η H) S (red d),Nat.cast_sum]
  have he : (S.card:ℝ)*width L d η H ^ 2=∑ _∈ S,width L d η H ^ 2 := by simp
  rw [he,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ S, (2*width L d η H+1) :=
      Finset.sum_le_sum (fun w _ => fiber_error hl hc hr hh a b w)
    _ = _ := by simp [mul_add]

end G5.AstraBoxError
end
#print axioms G5.AstraBoxError.coords_error
#print axioms G5.AstraBoxError.product_error
#print axioms G5.AstraBoxError.fiber_error
#print axioms G5.AstraBoxError.box_error

