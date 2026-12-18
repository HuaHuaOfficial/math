import DotsModelCuspClean
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! Red62. The integral translate projector needs no bad-prime
recurrence. No division of elliptic values, no coprimality between
the input level and the translation denominators. -/
set_option autoImplicit false
set_option maxHeartbeats 390000
noncomputable section

namespace DotsMod.Projector
open UpperHalfPlane Matrix Finset ArithmeticFunction
open scoped MatrixGroups Classical

variable {N M r : ℕ} {γ : SL(2,ℤ)}

def shift (i : Fin r) (z : ℍ) : ℍ :=
  ⟨(z:ℂ)+(i.val:ℂ)/r,by simp only [Complex.add_im,Complex.div_natCast_im,
     Complex.natCast_im,zero_div,add_zero]; exact z.im_pos⟩

private theorem frac (γ : SL(2,ℤ)) (z : ℍ) :
    ((γ•z:ℍ):ℂ)=((γ 0 0:ℂ)*z+(γ 0 1:ℂ))/((γ 1 0:ℂ)*z+(γ 1 1:ℂ)) := by
  rw [coe_specialLinearGroup_apply γ z]
  simp

private theorem det_one (γ : SL(2,ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0=1 := by
  have h := γ.property
  rwa [Matrix.det_fin_two] at h

private def unimod (a b c d : ℤ) (h : a*d-b*c=1) : SL(2,ℤ) :=
  ⟨!![a,b;c,d],by rw [Matrix.det_fin_two];exact h⟩

/-- The same d² reindexing works for every translate and every argument. -/
private theorem permutes (hr : 0<r) {a d : ℤ} (he : (a:ZMod r)*d=1) :
    ∃ F : Equiv.Perm (Fin r), ∀ i, (r:ℤ) ∣ i.val*d-(F i).val*a := by
  let _ : NeZero r := ⟨hr.ne'⟩
  let f : Fin r → Fin r := fun i =>
    ⟨((d:ZMod r)^2*i.val).val,ZMod.val_lt _⟩
  have eq (i : Fin r) : ((f i).val:ZMod r) = (d:ZMod r)^2 * i.val :=
    ZMod.natCast_zmod_val _
  have inv (i : Fin r) : (a:ZMod r)^2 * (f i).val = i.val := by
    rw [eq,←mul_assoc,←mul_pow,he,one_pow,one_mul]
  have hf : Function.Injective f := by
    intro i j hij
    have h : (i.val:ZMod r) = j.val := by rw [←inv i,hij,inv]
    exact Fin.ext ((ZMod.val_natCast_of_lt i.isLt).symm.trans
      ((congrArg ZMod.val h).trans (ZMod.val_natCast_of_lt j.isLt)))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),fun i => ?_⟩
  change (r:ℤ) ∣ i.val*d-(f i).val*a
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [eq]
  linear_combination -(d:ZMod r)*i.val*he

private theorem transform {a b c d i j s : ℤ}
    (hc : s^2 ∣ c) (h : a*d-b*c=1) (hk : s ∣ i*d-j*a) :
    ∃ A B D : ℤ, A*D-B*c=1 ∧ s*A=s*a+i*c ∧
      s*B + A*j=s*b+i*d ∧ s*D+c*j=s*d := by
  obtain ⟨t,rfl⟩ := hc
  obtain ⟨k,hk⟩ := hk
  refine ⟨a+i*s*t,b+k-i*j*t,d-j*s*t,?_,?_,?_,?_⟩
  · linear_combination h + s*t*hk
  · ring
  · linear_combination -hk
  · ring

private theorem intertwine {A B D a b c d i j s : ℤ}
    (hA : s*A=s*a+i*c) (hB : s*B + A*j=s*b+i*d) (hD : s*D+c*j=s*d)
    (z : ℂ) (hs : (s:ℂ) ≠ 0) (hne : (c:ℂ)*z+d≠0) :
    ((A:ℂ)*(z+j/(s:ℂ))+B)/((c:ℂ)*(z+j/(s:ℂ))+D) =
      ((a:ℂ)*z+b)/((c:ℂ)*z+d)+i/(s:ℂ) := by
  have h₁ : (s:ℂ)*A=s*(a:ℂ)+i*(c:ℂ) := by exact_mod_cast hA
  have h₂ : (s:ℂ)*B + A*(j:ℂ)=s*(b:ℂ)+i*(d:ℂ) := by exact_mod_cast hB
  have h₃ : (s:ℂ)*D+c*(j:ℂ)=s*(d:ℂ) := by exact_mod_cast hD
  have hd : (c:ℂ)*(z+j/(s:ℂ))+D = (c:ℂ)*z+d := by
    rw [mul_add,add_assoc]
    apply congrArg ((c:ℂ)*z+·)
    field_simp
    linear_combination h₃
  rw [hd,div_eq_iff hne,add_mul _ (i/(s:ℂ)),div_mul_cancel₀ _ hne]
  field_simp
  linear_combination z*h₁+h₂

private theorem enact (hr : 0<r) (hg : (r:ℤ)^2 ∣ γ 1 0) (i j : Fin r)
    (hi : (r:ℤ) ∣ (i.val:ℤ)*γ 1 1-j.val*γ 0 0) :
    ∃ θ : SL(2,ℤ), θ 1 0=γ 1 0 ∧ ∀ z : ℍ, θ • shift j z = shift i (γ • z) := by
  obtain ⟨A,B,D,h,hA,hB,hD⟩ := transform hg (det_one γ) hi
  let θ := unimod A B (γ 1 0) D h
  refine ⟨θ,rfl,fun z => ?_⟩
  have hne : (γ 1 0:ℂ)*z+(γ 1 1:ℂ)≠0 := by
    intro hs
    apply (γ•z:ℍ).ne_zero
    rw [frac]
    exact div_eq_zero_iff.mpr (Or.inr hs)
  have h' := intertwine hA hB hD z (by exact_mod_cast hr.ne') hne
  apply UpperHalfPlane.ext
  change _= ((γ•z:ℍ):ℂ)+(i.val:ℂ)/r
  rw [frac,frac]
  simp only [Int.cast_natCast] at h'
  exact h'

theorem conjugates (hr : 0<r) (hg : (r:ℤ)^2 ∣ γ 1 0) :
    ∃ F : Equiv.Perm (Fin r), ∀ i, ∃ θ : SL(2,ℤ), θ 1 0=γ 1 0 ∧
      ∀ z : ℍ, θ • shift (F i) z = shift i (γ • z) := by
  have hh : (γ 0 0:ZMod r)*γ 1 1=1 := by
    obtain ⟨t,ht⟩ := hg
    have h := det_one γ
    rw [ht] at h
    have he := congrArg (fun x : ℤ => (x:ZMod r)) h
    simpa [ZMod.natCast_self] using he
  obtain ⟨F,hF⟩ := permutes hr hh
  exact ⟨F,fun i => enact hr hg i (F i) (hF i)⟩

def law (M : ℕ) (B : AddSubgroup ℂ) (F : ℍ → ℂ) : Prop :=
  ∀ γ : SL(2,ℤ), (M:ℤ) ∣ γ 1 0 → ∀ z : ℍ, F (γ • z) - F z ∈ B

def packet (r : ℕ) (F : ℍ → ℂ) (z : ℍ) := ∑ i : Fin r, F (shift i z)

def clean (N : ℕ) (F : ℍ → ℂ) (z : ℍ) :=
  ∑ r ∈ N.divisors, (moebius r * ((N/r:ℕ):ℤ)) • packet r F z

variable {F : ℍ → ℂ} {B : AddSubgroup ℂ}

theorem law.packet (h : law M B F) (hm : M∣N) (hr : r ∈ N.divisors) :
    law (N^2) B (packet r F) := by
  intro γ hg z
  have hd : (r:ℤ)^2 ∣ γ 1 0 := by
    apply dvd_trans _ hg
    exact_mod_cast pow_dvd_pow_of_dvd (Nat.dvd_of_mem_divisors hr) 2
  obtain ⟨π,hπ⟩ := conjugates (Nat.pos_of_mem_divisors hr) hd
  have ht : (M:ℤ) ∣ γ 1 0 := by
    apply dvd_trans _ hg
    have hel : M ∣ N^2 := by rw [pow_two]; exact dvd_mul_of_dvd_left hm _
    exact_mod_cast hel
  unfold Projector.packet
  rw [←Equiv.sum_comp π (fun i => F (shift i z)),←Finset.sum_sub_distrib]
  refine B.sum_mem (fun i _ => ?_)
  obtain ⟨θ,hθ,he⟩ := hπ i
  rw [←he]
  exact h θ (by rwa [hθ]) _

theorem law.clean (h : law M B F) (hm : M∣N) : law (N^2) B (clean N F) := by
  intro γ hg z
  unfold Projector.clean
  rw [←Finset.sum_sub_distrib]
  refine B.sum_mem (fun r hr => ?_)
  rw [←smul_sub]
  exact B.zsmul_mem (h.packet hm hr γ hg z) _

end DotsMod.Projector
#print axioms DotsMod.Projector.conjugates
#print axioms DotsMod.Projector.law.packet
#print axioms DotsMod.Projector.law.clean