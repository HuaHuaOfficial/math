import ReciprocalSums.SimultaneousPrimes.CrossAngular
import ReciprocalSums.SimultaneousPrimes.CrossRows
import ReciprocalSums.SimultaneousPrimes.CrossWiden

/-! Fix the entire old ideal before taking the sieve.  Its norm includes
both the change-of-lattice scalar and the old quadratic charge. -/
open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset Filter
open ReciprocalSums.CrossPrime ReciprocalSums.PrimesInNumberFields
noncomputable section
namespace ReciprocalSums.CrossKai
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
variable {k : ℕ} {F : Forms k} {D : Frame k}
variable {E : Type} [Field E] [NumberField E]
variable {e : ZBasis (𝓞 E)}

open ReciprocalSums.ChineseRemainder ReciprocalSums.Lattice ReciprocalSums.Moments ReciprocalSums.Density
open ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Rectangle
namespace NormPlane
variable (N : NormPlane D.forms e)

def bill (D : Frame k) (N : NormPlane D.forms e) := N.charge * G D none
def stepSize (D : Frame k) (N : NormPlane D.forms e) := N.index * D.modulus
def origin (D : Frame k) (N : NormPlane D.forms e) := N.point D.r₀ D.s₀
def oldIdeal (D : Frame k) (N : NormPlane D.forms e) :=
  ReciprocalSums.PrimesInNumberFields.cut (gen (N.origin D)) (N.bill D)

structure Fixed (D : Frame k) (N : NormPlane D.forms e) : Prop where
  good : Admissible D
  idx : N.index ∣ D.modulus
  nbr : N.bill D ∣ D.modulus

variable {N}
theorem Fixed.step_pos (h : Fixed D N) : 0 < N.stepSize D := Nat.mul_pos N.index_pos h.good.modulus
theorem Fixed.bill_pos (h : Fixed D N) : 0 < N.bill D := Nat.mul_pos N.pos (h.good.G_pos _)

theorem Fixed.old_norm (h : Fixed D N) (hE : Module.finrank ℚ E = 2) :
    Ideal.absNorm (N.oldIdeal D) = N.bill D := by
  obtain ⟨w,hw,hu⟩ := h.good.split_value
    (show InClass D D.r₀ D.s₀ by simp [InClass]) none
  apply ReciprocalSums.PrimesInNumberFields.old_norm hE (W:=w.natAbs)
  · rw [origin,N.ideal_norm,hw,Int.natAbs_mul,Int.natAbs_natCast,bill,mul_assoc]
  · exact Nat.Coprime.of_dvd_left h.nbr hu

theorem Fixed.nonzero (h : Fixed D N) (hE : Module.finrank ℚ E = 2) :
    N.oldIdeal D ≠ 0 := by
  intro hz
  have h1 := h.old_norm hE
  rw [hz,map_zero] at h1
  exact h.bill_pos.ne h1

def reserve (D : Frame k) (N : NormPlane D.forms e) (m : ℕ) : Ideal (𝓞 E) :=
  gen (↑(N.stepSize D * m):𝓞 E)*N.oldIdeal D

def fixedCell (D : Frame k) (N : NormPlane D.forms e) :=
  gen (N.stepSize D:𝓞 E) * N.oldIdeal D

theorem Fixed.lifted {α : 𝓞 E} (_h : Fixed D N)
    (hw : α - N.origin D ∈ N.fixedCell D) :
    ∃ x y : ℤ, α = N.point x y ∧ InClass D x y := by
  obtain ⟨x,y,he,hx,hy⟩ := N.lattice_coset
    (show α - N.point D.r₀ D.s₀ ∈ gen (↑(N.index*D.modulus):𝓞 E)
      from (Ideal.mul_le_left : N.fixedCell D ≤ _) hw)
  exact ⟨x,y,he,hx,hy⟩

theorem Fixed.coprime {n : ℕ} (h : Fixed D N) (hc : D.modulus.Coprime n) :
    (N.stepSize D * N.bill D).Coprime n :=
  ((Nat.Coprime.of_dvd_left h.idx hc).mul_left hc).mul_left
    (Nat.Coprime.of_dvd_left h.nbr hc)

theorem Fixed.split {m : ℕ} {ζ : 𝓞 E} (h : Fixed D N) (hm : D.modulus.Coprime m)
    (hζ : ζ - N.origin D ∈ N.fixedCell D) (α : 𝓞 E) :
    α-ζ ∈ N.reserve D m ↔ α - N.origin D ∈ N.fixedCell D ∧ α-ζ ∈ gen (m:𝓞 E) := by
  have ho : gen (↑(N.stepSize D*N.bill D):𝓞 E) ≤ N.fixedCell D := by
    rw [gen_prod]
    exact Ideal.mul_mono le_rfl le_sup_right
  have hs : gen (↑(N.stepSize D*N.bill D):𝓞 E) ⊔ gen (m:𝓞 E) = ⊤ :=
    (Ideal.sup_eq_top_iff_isCoprime _ _).mpr (h.coprime hm).cast
  have hc : IsCoprime (N.fixedCell D) (gen (m:𝓞 E)) :=
    Ideal.isCoprime_iff_sup_eq.mpr (top_unique (hs.ge.trans (sup_le_sup_right ho _)))
  rw [reserve,gen_prod,mul_right_comm]
  change α-ζ ∈ N.fixedCell D * gen (m:𝓞 E) ↔ _
  rw [Ideal.mul_eq_inf_of_isCoprime hc]
  change _ ∧ _ ↔ _ ∧ _
  apply and_congr_left
  intro _
  constructor
  · intro h1
    simpa only [sub_add_sub_cancel] using Ideal.add_mem _ h1 hζ
  · intro h1
    have hi := Ideal.sub_mem _ h1 hζ
    rw [sub_sub_sub_cancel_right] at hi
    exact hi

theorem Fixed.primitive_point {m : ℕ} {x y : ℤ} (h : Fixed D N)
    (hE : Module.finrank ℚ E = 2) (hx : InClass D x y)
    (hu : m.Coprime (V D.forms x y none).natAbs) :
    primitive (N.oldIdeal D) (N.stepSize D*m) (N.point x y) := by
  obtain ⟨w,hw,hsmall⟩ := h.good.split_value hx none
  have hbig : m.Coprime w.natAbs := by
    rw [hw,Int.natAbs_mul] at hu
    exact Nat.Coprime.of_dvd_right (dvd_mul_left _ _) hu
  have hc : (N.stepSize D*m).Coprime w.natAbs :=
    ((Nat.Coprime.of_dvd_left h.idx hsmall).mul_left hsmall).mul_left hbig
  have hC : (N.bill D:ℤ) ∣ (D.modulus:ℤ) := by exact_mod_cast h.nbr
  have hold : N.oldIdeal D ∣ gen (N.point x y) := by
    rw [Ideal.dvd_iff_le,gen]
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    have ht : N.origin D ∈ N.oldIdeal D :=
      (show gen (N.origin D) ≤ N.oldIdeal D from le_sup_left)
        (Ideal.subset_span (Set.mem_singleton _))
    have he : N.point x y - N.origin D ∈ N.oldIdeal D :=
      (show gen (N.bill D:𝓞 E) ≤ N.oldIdeal D from le_sup_right)
        (N.point_congr (hC.trans hx.1) (hC.trans hx.2))
    simpa only [sub_add_cancel] using Ideal.add_mem _ he ht
  obtain ⟨I,hI⟩ := hold
  have hn := N.ideal_norm x y
  rw [hI,map_mul,h.old_norm hE,hw,Int.natAbs_mul,Int.natAbs_natCast,←mul_assoc] at hn
  have he : Ideal.absNorm I = w.natAbs := Nat.eq_of_mul_eq_mul_left h.bill_pos hn
  have hi' : I ⊔ gen (↑(N.stepSize D * m):𝓞 E) = ⊤ := by
    have h₀ : gen (Ideal.absNorm I:𝓞 E) ≤ I :=
      (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.absNorm_mem I)
    rw [← he] at hc
    exact top_unique (((Ideal.sup_eq_top_iff_isCoprime _ _).mpr hc.symm.cast).ge.trans
      (sup_le_sup_right h₀ _))
  rw [primitive,modI,hI,mul_comm (gen _),← Ideal.mul_sup,hi',Ideal.mul_top]

theorem zmod_iff {m : ℕ} (x y : ℤ) :
    (x:ZMod m) = (y:ZMod m) ↔ (m:ℤ) ∣ x-y := by
  rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem value_iff (F : Forms k) (j : Slot k) (x y : ℤ) (p : ℕ) :
    V F (x:ZMod p) (y:ZMod p) j = 0 ↔ (p:ℤ) ∣ V F x y j := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  cases j <;> simp only [V,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_id]

theorem Fixed.lift_tuple (h : Fixed D N) (hE : Module.finrank ℚ E = 2)
    (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime) (hu : ∀ p ∈ T, p ∉ D.S)
    (v : ∀ i : T, ZMod i.val × ZMod i.val)
    (hv : ∀ i : T, V D.forms (v i).1 (v i).2 none ≠ 0) :
    ∃ j k : ℤ, (∀ i : T, (j:ZMod i.val) = (v i).1 ∧ (k:ZMod i.val) = (v i).2) ∧
      N.point j k - N.origin D ∈ N.fixedCell D ∧
      primitive (N.oldIdeal D) (N.stepSize D * (∏ p ∈ T,p)) (N.point j k) := by
  let m := N.stepSize D * N.bill D
  letI : NeZero m := ⟨(Nat.mul_pos h.step_pos h.bill_pos).ne'⟩
  have hu' : D.modulus.Coprime (∏ p ∈ T,p) := by
    exact Nat.coprime_prod_right_iff.mpr (fun p hq =>
      ((hp p hq).coprime_iff_not_dvd.mpr fun hd => hu p hq
        ((h.good.support p).mpr ⟨hp p hq,hd⟩)).symm)
  have hc : m.Coprime (modulus (ReciprocalSums.PrimesInNumberFields.index T hp)) := by
    have hx : modulus (ReciprocalSums.PrimesInNumberFields.index T hp) = ∏ p ∈ T,p := Finset.prod_coe_sort T id
    rw [hx]
    exact h.coprime hu'
  obtain ⟨j,k,hj,hk,hjk⟩ := ReciprocalSums.PrimesInNumberFields.prod_points (L:=N.stepSize D) (C:=N.bill D)
    (ReciprocalSums.PrimesInNumberFields.index T hp) (ReciprocalSums.PrimesInNumberFields.index_inj T hp) hc v (D.r₀:ZMod m).val (D.s₀:ZMod m).val
  have ho {x : ℕ} {a : ℤ} (hx : x ≡ (a:ZMod m).val [MOD m]) : (m:ℤ) ∣ (x:ℤ)-a := by
    apply (zmod_iff _ _).mp
    rw [Int.cast_natCast]
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hx).trans (ZMod.natCast_zmod_val _)
  have hr (i : T) : ((j:ℤ):ZMod i.val) = (v i).1 ∧ ((k:ℤ):ZMod i.val) = (v i).2 := by
    rw [Int.cast_natCast,Int.cast_natCast]
    exact ⟨congrArg Prod.fst (hjk i),congrArg Prod.snd (hjk i)⟩
  have hm : N.point j k - N.origin D ∈ N.fixedCell D := by
    have hd : gen (m:𝓞 E) ≤ N.fixedCell D := by
      unfold m
      rw [gen_prod]
      exact Ideal.mul_mono le_rfl le_sup_right
    exact hd (N.point_congr (ho hj) (ho hk))
  have ht : (D.modulus:ℤ) ∣ (m:ℤ) := by
    exact_mod_cast (show D.modulus ∣ m from dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  refine ⟨j,k,hr,hm,h.primitive_point hE ⟨ht.trans (ho hj),ht.trans (ho hk)⟩ ?_⟩
  apply Nat.coprime_prod_left_iff.mpr
  intro p hq
  apply (hp p hq).coprime_iff_not_dvd.mpr
  intro hd
  have hz := (value_iff D.forms none (j:ℤ) (k:ℤ) p).mpr (Int.natCast_dvd.mpr hd)
  let i : T := ⟨p,hq⟩
  apply hv i
  rw [← (hr i).1,← (hr i).2]
  exact hz

end NormPlane

end ReciprocalSums.CrossKai
