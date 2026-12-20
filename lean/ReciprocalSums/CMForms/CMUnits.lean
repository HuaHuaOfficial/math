import ReciprocalSums.CMForms.CMFactor
import ReciprocalSums.CMForms.CMFixed
import ReciprocalSums.KummerTheory.AbsoluteBundle

/-! Odd prime-to-q kernel coordinates really do avoid all three
branch points at the chosen place. The q-adic large-input comparison
is a unit statement, not simply a leading-degree comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace ReciprocalSums.ComplexMultiplication.Norm
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.CM ReciprocalSums.EllipticCurves.Good ReciprocalSums.Selmer ReciprocalSums.Frobenius
open ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.Diophantine.Division Finset
open scoped Classical

variable {k : Type} [Field k] {ρ : ZI →+* k} {m v t : AA}

def Safe (ρ : ZI →+* k) (m v : AA) : Prop :=
  UnitAt ρ v ∧ UnitAt ρ (1-v) ∧ UnitAt ρ (v-m)

theorem Safe.flip (h : Safe ρ m v) : Safe ρ (1-m) (1-v) := by
  refine ⟨h.2.1,by simpa only [sub_sub_cancel] using h.1,?_⟩
  obtain ⟨u,hu,he⟩ := h.2.2
  rw [show 1-v-(1-m)= -(v-m) by ring]
  exact ⟨-u,neg_ne_zero.mpr hu,he.neg⟩

theorem safe_of_double (hb : Clean ρ m) {w : AA} (hv : v ∈ store ρ) (hw : w ∈ store ρ)
    (he : w * (4*v*(v-1)*(v-m)) = (v^2-m)^2) :
    Safe ρ m v := by
  obtain ⟨u,hu⟩ := mem_store.mp hv
  obtain ⟨d,hd⟩ := mem_store.mp hw
  obtain ⟨b,hb₀,hs⟩ := hb.1
  have hb₁ : 1-b≠0 := hb.2.equiv (spSub (Sp.one ρ) hs)
  have h4 : Sp ρ 4 4 := by
    have h := (Sp.one ρ).add (Sp.one ρ)
    convert h.add h using 1 <;> norm_num
  have h := hd.mul (((h4.mul hu).mul (spSub hu (Sp.one ρ))).mul (spSub hu hs))
  rw [he] at h
  have h' := spSub (hu.mul hu) hs
  have e : d*(4*u*(u-1)*(u-b))=(u^2-b)^2 := by
    rw [pow_two u,pow_two]
    exact h.unique (by simpa only [pow_two] using h'.mul h')
  have nz (hh : 4*u*(u-1)*(u-b)=0) : u^2-b=0 := by
    rw [hh,mul_zero] at e
    exact sq_eq_zero_iff.mp e.symm
  refine ⟨⟨u,?_,hu⟩,⟨1-u,?_,spSub (Sp.one ρ) hu⟩,⟨u-b,?_,spSub hu hs⟩⟩
  · intro h0
    apply hb₀
    simpa only [h0,zero_pow (by decide : 2≠0),zero_sub,neg_eq_zero] using nz (by simp [h0])
  · intro h1
    have hh : u=1 := (sub_eq_zero.mp h1).symm
    exact hb₁ (by simpa only [hh,one_pow] using nz (by simp [hh]))
  · intro h2
    have h3 := nz (by rw [h2,mul_zero])
    apply (mul_ne_zero hb₀ hb₁)
    rw [sub_eq_zero.mp h2] at h3
    linear_combination -h3

variable {L M : PeriodPair} {a b : ℂ} {ι : AA →+* ℂ}
  {q N : ℕ} [Fact q.Prime] [CharP k q]

theorem odd_safe (hq : 2<q) (A : Frame ι L a b) (hb : Clean ρ A.μ)
    (ho : Odd N) (hn : ¬q∣N) (s : grid L)
    (hp : A.D.table ι A.eq s≠0) (ht : N • A.D.table ι A.eq s=0) :
    Safe ρ A.μ (xc (A.D.table ι A.eq s)) := by
  let j := A.D.table ι A.eq
  have hd : j (s+s) ≠ 0 := by
    intro h
    have hh : (2:ℕ) • j s = 0 := by rwa [two_smul,←map_add]
    obtain ⟨e,he⟩ := ho
    change N • j s=0 at ht
    rw [he,add_smul,mul_comm 2 e,mul_smul,hh,smul_zero,zero_add,one_smul] at ht
    exact hp ht
  have ht' : N • j (s+s)=0 := by
    change N • j s=0 at ht
    rw [map_add,smul_add,ht,zero_add]
  refine safe_of_double hb (RealSlope.odd_integral hq hb ho hn hp ht)
    (RealSlope.odd_integral hq hb ho hn hd ht') (ι.injective ?_)
  have h₁ := A.D.abscissa ι A.eq s (fun h => hp ((A.D.zero ι A.eq s).mpr h))
  have h₂ := A.D.abscissa ι A.eq (s+s) (fun h => hd ((A.D.zero ι A.eq _).mpr h))
  unfold j xc
  simp only [map_mul,map_sub,map_pow,map_one,map_ofNat,h₁,h₂,A.eq]
  exact WP.double L A.D.ha A.D.ta A.D.hb A.D.tb A.D.hd
    (fun h => hp ((A.D.zero ι A.eq s).mpr h))
    (fun h => hd ((A.D.zero ι A.eq (s+s)).mpr h))

theorem first_unit (h : Safe ρ m v) : UnitAt ρ (factor m 1 v) := by
  rw [factor,one_mul]
  exact h.2.2.div h.2.1

theorem at_mark (hb : Clean ρ m) (h : Safe ρ m v) : UnitAt ρ (factor m m v) := by
  rw [factor,show m*v-m = -(m*(1-v)) by ring,show m-v= -(v-m) by ring,neg_div_neg_eq]
  exact (hb.1.mul h.2.1).div h.2.2

theorem large_unit (hb : Clean ρ m) (hv : UnitAt ρ v) (ht : t≠0)
    (he : Sp ρ t⁻¹ 0) : UnitAt ρ (factor m t v) := by
  obtain ⟨u,hu,hs⟩ := hv
  obtain ⟨c,_,hc⟩ := hb.1
  have ha : Sp ρ (v-m*t⁻¹) u := by simpa only [mul_zero,sub_zero] using spSub hs (hc.mul he)
  have hy : Sp ρ (1-v*t⁻¹) 1 := by simpa only [mul_zero,sub_zero] using spSub (Sp.one ρ) (hs.mul he)
  rw [factor,←mul_div_mul_right _ _ (inv_ne_zero ht),sub_mul,sub_mul,
    mul_comm t v,mul_assoc v t,mul_inv_cancel₀ ht,mul_one]
  exact ⟨u/1,div_ne_zero hu one_ne_zero,spDiv ha hy one_ne_zero⟩

variable {J : Type*} [AddCommGroup J] [Fintype J]
  {V : J → AA} (hV : ∀ i : J, i≠0 → Safe ρ m (V i))

include hV in
theorem denominator_unit : UnitAt ρ (old m 1 V) := by
  rw [old,one_mul]
  exact UnitAt.prod (fun i hi => first_unit (hV i (mem_erase.mp hi).1))

include hV in
theorem image_unit (hb : Clean ρ m) : UnitAt ρ (push m m V) := by
  refine UnitAt.div ?_ (denominator_unit hV)
  exact hb.1.mul (UnitAt.prod (fun i hi => at_mark hb (hV i (mem_erase.mp hi).1)))

include hV in
theorem comparison (hb : Clean ρ m) (ht : t≠0) (he : Sp ρ t⁻¹ 0) :
    UnitAt ρ (t / push m t V) := by
  let u := ∏ i ∈ univ.erase (0:J),factor m t (V i)
  have hu : UnitAt ρ u :=
    UnitAt.prod (fun i hi => large_unit hb (hV i (mem_erase.mp hi).1).1 ht he)
  change UnitAt ρ (t / (t * u / old m 1 V))
  rw [div_div_eq_mul_div,mul_div_mul_left _ _ ht]
  exact (denominator_unit hV).div hu

namespace Cover
variable (C : Cover L M J) (A : Frame ι L a b)
    (ho : Odd N) (hN : ∀ i : J, N • i=0)

omit [Fintype J] in
theorem kernel_units (hq : 2<q) (hb : Clean ρ A.μ) (hn : ¬q∣N) :
    ∀ i : J, i≠0 → Safe ρ A.μ (xc (C.kernel A.D ι A.eq ho.pos hN i)) := by
  intro i hi
  have he : C.kernel A.D ι A.eq ho.pos hN i≠0 :=
    fun h => hi (C.kernel_injective A.D hN ι A.eq ho.pos (h.trans (map_zero _).symm))
  have hp : N • C.kernel A.D ι A.eq ho.pos hN i=0 := by rw [←map_nsmul,hN,map_zero]
  exact odd_safe hq A hb ho hn (C.source ho.pos hN i) he hp

theorem propagate (hq : 2<q) (hb : Clean ρ A.μ) (hn : ¬q∣N) (HM : Mark M a b) :
    let v := fun j => xc (C.kernel A.D ι A.eq ho.pos hN j)
    let l := push A.μ A.μ v
    ι l=WP.lam M a b ∧ Clean ρ l := by
  let v := fun j => xc (C.kernel A.D ι A.eq ho.pos hN j)
  have hv : ∀ i : J, i≠0 → ι (v i)= WP.x L a b (C.rep i) :=
    fun i hi => C.kernel_coordinate A.D hN ι A.eq ho.pos i hi
  obtain ⟨e,h⟩ := C.linked_both A.D ho hN ι A.eq hv HM
  have hs := C.kernel_units A ho hN hq hb hn
  refine ⟨e,image_unit hs hb,?_⟩
  rw [←h]
  exact image_unit (V:=fun j => 1-v j) (fun j hj => (hs j hj).flip) (clean_flip hb)

end Cover
end ReciprocalSums.ComplexMultiplication.Norm
