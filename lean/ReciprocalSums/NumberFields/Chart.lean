import ReciprocalSums.NumberFields.Order
open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Rectangle ReciprocalSums.Diophantine.DegreeOne Filter
noncomputable section
namespace ReciprocalSums.PrimesInNumberFields
open G5.RootCompleteSieve G5.RootSubsetMoment
open ReciprocalSums.Transference ReciprocalSums.Count
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {K N L A B C a b X M z D P q : ℕ} {t η : ℚ} {H : ℝ}
variable {e : ZBasis (𝓞 E)} {c : Ideal (𝓞 E)} {S : Finset (𝓞 E)}
variable {r : Fin 4 → Plane} {d : Fin 4 → ℕ}
variable {u v : Fin 4 → ℤ → ℝ}

variable {Q R : Finset ℕ} {g : Fin 4 → ℤ → Prop} {ρ V w : ℝ}
variable {Ω : Finset (Ideal (𝓞 E) × 𝓞 E)} {F₀ : ℕ → ℝ}

open G5.RootWeightedFibre G5.RootTransportMoment G5.RootNormEuler G5.RootActualFibre

variable {Z n : ℕ}

open ReciprocalSums.Diophantine.FiveTerm
variable {β : 𝓞 E} {x y : ℕ}

def dualX (e : ZBasis (𝓞 E)) (β : 𝓞 E) : Plane :=
  ((coord e β).2, -(coord e β).1)
def dualY (e : ZBasis (𝓞 E)) : Plane :=
  (-(coord e 1).2, (coord e 1).1)

def rows (K : ℕ) (e : ZBasis (𝓞 E)) (β : 𝓞 E) : Fin 4 → Plane :=
  ![dualX e β,dualY e,dualX e β - dualY e,(K:ℤ) • dualY e - dualX e β]

def denoms (A B : ℕ) (e : ZBasis (𝓞 E)) (β : 𝓞 E) : Fin 4 → ℕ :=
  fun i => (orient e β).natAbs * ![A,1,1,B] i

theorem sep_rows (hK : 32 ≤ K) (ho : 0 < orient e β) (i j : Fin 4) (hne : i ≠ j) :
    det (rows K e β i) (rows K e β j) ≠ 0 := by
  have hd : det (dualX e β) (dualY e) = orient e β := by
    unfold dualX dualY orient det
    ring
  have hK' : 1 < (K:ℤ) := by omega
  have ht : 0 < (K:ℤ) * orient e β := mul_pos (by omega) ho
  have hl := mul_lt_mul_of_pos_right hK' ho
  rw [one_mul] at hl
  rw [← hd] at ho ht hl
  unfold det at ho ht hl
  have h0 : rows K e β 0 = dualX e β := rfl
  have h1 : rows K e β 1 = dualY e := rfl
  have h2 : rows K e β 2 = dualX e β - dualY e := rfl
  have h3 : rows K e β 3 = (K:ℤ) • dualY e - dualX e β := rfl
  fin_cases i <;> fin_cases j <;> simp only [Fin.isValue,Fin.reduceFinMk] at *
  all_goals try contradiction
  all_goals
    simp only [h0,h1,h2,h3,det,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul]
    intro he
    linarith

theorem row01 (K : ℕ) (e : ZBasis (𝓞 E)) (β : 𝓞 E) (x y : ℕ) :
    entries e (rows K e β) (lift β (x,y)) 0 = orient e β * (x:ℤ) ∧
    entries e (rows K e β) (lift β (x,y)) 1 = orient e β * (y:ℤ) := by
  simp only [entries,rows,Matrix.cons_val_zero,Matrix.cons_val_one,lift,coord_add,
    coord_smul,dualX,dualY,dot,orient,det,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul]
  constructor <;> ring

theorem row_eval (hl : RawLocal K N L A B C a b)
    (ht : Strict K t η) (hh : 0 < H) (hi : (x,y) ∈ ReciprocalSums.Count.box L a b t η H)
    (ho : 0 < orient e β) (i : Fin 4) :
    entries e (rows K e β) (lift β (x,y)) i =
      (↑(denoms A B e β i * linearQ K A B (x,y) i) : ℤ) := by
  obtain ⟨h0,h2,h3,-⟩ := ReciprocalSums.Lattice.content_of_box hl ht hh hi
  obtain ⟨hx,hy⟩ := row01 K e β x y
  rw [denoms,Nat.cast_mul,Nat.cast_mul,Int.natAbs_of_nonneg ho.le]
  fin_cases i
  · change entries e (rows K e β) (lift β (x,y)) 0 = _ * (A:ℤ) * (linearQ K A B (x,y) 0:ℤ)
    rw [hx,h0,mul_assoc]
  · change entries e (rows K e β) (lift β (x,y)) 1 = _ * ((1:ℕ):ℤ) * (y:ℤ)
    rw [hy,Nat.cast_one,mul_one]
  · change dot (dualX e β - dualY e) _ = _ * ((1:ℕ):ℤ) * (linearQ K A B (x,y) 2:ℤ)
    unfold entries at hx hy
    change dot (dualX e β) _ = _ at hx
    change dot (dualY e) _ = _ at hy
    rw [← h2,Nat.cast_one]
    unfold dot at *
    simp only [Prod.fst_sub,Prod.snd_sub]
    linear_combination hx - hy
  · change dot ((K:ℤ) • dualY e - dualX e β) _ = _ * (B:ℤ) * (linearQ K A B (x,y) 3:ℤ)
    unfold entries at hx hy
    change dot (dualX e β) _ = _ at hx
    change dot (dualY e) _ = _ at hy
    rw [mul_assoc,← h3]
    unfold dot at *
    simp only [Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination (K:ℤ) * hy - hx

def region (β : 𝓞 E) (L C a b : ℕ) (t η : ℚ) (H : ℝ) : Finset (𝓞 E) :=
  (ReciprocalSums.Count.box (L*C) a b t η H).image (lift β)

theorem subbox (hh : 0<H) (w : ℕ × ℕ)
    (hw : w ∈ ReciprocalSums.Count.box (L*C) a b t η H) :
    w ∈ ReciprocalSums.Count.box L a b t η H := by
  rcases w with ⟨x,y⟩
  obtain ⟨hx,hy,ht⟩ := (ReciprocalSums.Count.mem_box hh).mp hw
  exact (ReciprocalSums.Count.mem_box hh).mpr
    ⟨hx.of_dvd (dvd_mul_right _ _),hy.of_dvd (dvd_mul_right _ _),ht⟩

theorem region_fixed (β : 𝓞 E) (hh : 0<H) {α : 𝓞 E}
    (hα : α ∈ region β L C a b t η H) : anchor β a b C ∣ gen α := by
  obtain ⟨⟨x,y⟩,hw,rfl⟩ := mem_image.mp hα
  obtain ⟨hx,hy,-⟩ := (ReciprocalSums.Count.mem_box hh).mp hw
  exact anchor_divides _ (hx.symm.of_dvd (dvd_mul_left _ _))
    (hy.symm.of_dvd (dvd_mul_left _ _))

theorem den_pos (hl : RawLocal K N L A B C a b) (ho : 0 < orient e β)
    (i : Fin 4) : 0 < denoms A B e β i := by
  apply Nat.mul_pos (Int.natAbs_pos.mpr ho.ne')
  fin_cases i
  · exact Nat.pos_of_ne_zero hl.a0
  · exact Nat.one_pos
  · exact Nat.one_pos
  · exact Nat.pos_of_ne_zero hl.b0

theorem actual_chart (hE : Module.finrank ℚ E = 2) (hl : RawLocal K N L A B C a b)
    (hβ : rootEq K β) (ho : 0 < orient e β) (ht : Strict K t η) (hh : 0<H) :
    Chart K L A B C a b t η H e (anchor β a b C) (region β L C a b t η H)
      (rows K e β) (denoms A B e β) := by
  refine ⟨hh,den_pos hl ho,?_⟩
  intro α hα I hI
  obtain ⟨⟨x,y⟩,hw,rfl⟩ := mem_image.mp hα
  have hi := subbox hh _ hw
  refine ⟨(x,y),hi,?_,row_eval hl ht hh hi ho⟩
  have hnorm := lift_gen ho hβ x y
  rw [hI,map_mul,anchor_norm hE hl ho hβ,(ReciprocalSums.Lattice.content_of_box hl ht hh hi).2.2.2,
    Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at hnorm
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hl.c0) hnorm.symm

def coordGate (A L C a b : ℕ) (t η : ℚ) (H : ℝ) (i : Fin 4) (n : ℕ) : Prop :=
  (i = 0 → A*n ≡ a [MOD L*C] ∧ |((A*n:ℕ):ℝ)/H-t| ≤ (η:ℝ)) ∧
  (i = 1 → n ≡ b [MOD L*C] ∧ |(n:ℝ)/H-1| ≤ (η:ℝ))

def fixedGate (d : Fin 4 → ℕ) (A L C a b X : ℕ) (t η : ℚ) (H : ℝ)
    (i : Fin 4) (k : ℤ) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ d i*n ≤ X ∧ k = (↑(d i * n) : ℤ) ∧ coordGate A L C a b t η H i n

theorem reverse_support (K : ℕ) (hh : 0 < H) (ho : 0 < orient e β) (α : 𝓞 E)
    (hs : ∀ i, fixedGate (denoms A B e β) A L C a b X t η H i
      (entries e (rows K e β) α i)) :
    α ∈ region β L C a b t η H := by
  obtain ⟨u,-,-,hu,hx⟩ := hs 0
  obtain ⟨y,-,-,hy,hy'⟩ := hs 1
  obtain ⟨h1,h2⟩ := hx.1 rfl
  obtain ⟨h3,h4⟩ := hy'.2 rfl
  refine mem_image.mpr ⟨(A*u,y),(ReciprocalSums.Count.mem_box hh).mpr ⟨h1,h3,h2,h4⟩,?_⟩
  apply coord_injective e
  obtain ⟨hu',hv'⟩ := row01 K e β (A*u) y
  have hd : det (dualX e β) (dualY e) ≠ 0 := by
    convert ho.ne' using 1
    unfold dualX dualY orient det
    ring
  change entries e (rows K e β) α 0 = (↑((orient e β).natAbs * A * u) : ℤ) at hu
  change entries e (rows K e β) α 1 = (↑((orient e β).natAbs * 1 * y) : ℤ) at hy
  rw [mul_assoc,Nat.cast_mul,Int.natAbs_of_nonneg ho.le] at hu
  rw [mul_one,Nat.cast_mul,Int.natAbs_of_nonneg ho.le] at hy
  -- The determinant identity holds over ℤ; no inversion in ℚ is needed.
  have h0 := hu'.trans hu.symm
  have h1' := hv'.trans hy.symm
  change dot (dualX e β) _ = dot (dualX e β) _ at h0
  change dot (dualY e) _ = dot (dualY e) _ at h1'
  apply Prod.ext
  · apply mul_left_cancel₀ hd
    unfold dot at h0 h1'
    unfold det
    linear_combination (dualY e).2 * h0 - (dualX e β).2 * h1'
  · apply mul_left_cancel₀ hd
    unfold dot at h0 h1'
    unfold det
    linear_combination (dualX e β).1 * h1' - (dualY e).1 * h0


theorem region_rows (hl : RawLocal K N L A B C a b) (ht : Strict K t η)
    (hh : 0 < H) (ho : 0 < orient e β)
    {α : 𝓞 E} (hα : α ∈ region β L C a b t η H)
    (hD : ∀ i, height (rows K e β i) ≤ D) (hsize : height (coord e α) ≤ X) (i : Fin 4) :
    fixedGate (denoms A B e β) A L C a b (2*D*X) t η H i (entries e (rows K e β) α i) := by
  obtain ⟨⟨x,y⟩,hw,rfl⟩ := mem_image.mp hα
  have hbox := subbox hh _ hw
  have hr := row_eval hl ht hh hbox ho i
  obtain ⟨hx,hy,hx',hy'⟩ := (ReciprocalSums.Count.mem_box hh).mp hw
  obtain ⟨h0,h2,h3,-⟩ := ReciprocalSums.Lattice.content_of_box hl ht hh hbox
  obtain ⟨ha,hb,hc,-⟩ := ReciprocalSums.Lattice.box_positive ht hh hbox
  have hX : x = A * linearQ K A B (x,y) 0 := by exact_mod_cast h0
  refine ⟨linearQ K A B (x,y) i,?_,?_,hr,?_⟩
  · fin_cases i
    · change 1 ≤ linearQ K A B (x,y) 0
      exact Nat.pos_of_ne_zero (fun he => by rw [he,mul_zero] at hX; omega)
    · exact ha
    · change 1 ≤ linearQ K A B (x,y) 2
      omega
    · change 1 ≤ linearQ K A B (x,y) 3
      apply Nat.pos_of_ne_zero
      intro he
      have hx' : (x:ℤ) < K*(y:ℤ) := by exact_mod_cast hc
      rw [he,Nat.cast_zero,mul_zero] at h3
      omega
  · have hs : (entries e (rows K e β) (lift β (x,y)) i).natAbs ≤ 2*D*X :=
      (dot_size _ _).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (hD i)) hsize)
    rwa [hr,Int.natAbs_natCast] at hs
  · constructor
    · intro he
      subst i
      exact (show A*linearQ K A B (x,y) 0 ≡ a [MOD L*C] ∧
        |((A*linearQ K A B (x,y) 0 : ℕ):ℝ)/H-t| ≤ (η:ℝ) by
          rw [← hX]
          exact ⟨hx,hx'⟩)
    · intro he
      subst i
      exact ⟨hy,hy'⟩

end ReciprocalSums.PrimesInNumberFields
