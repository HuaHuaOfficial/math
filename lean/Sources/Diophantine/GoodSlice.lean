import DotsGoodEigen

/-! Red66. Reindexing the entire U_r packet without assuming that the
chosen nonzero Fourier coefficient is the first one. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
noncomputable section

namespace DotsMod.Projector
open UpperHalfPlane Matrix Finset
open DotsCurve.Center.Receiver.CM.QSeries
open DotsCurve.TateImage
open scoped MatrixGroups Classical Real

variable {N M r : ℕ} {γ : SL(2,ℤ)} {m : ℚ}

def shrink (hr : 0<r) (z : ℍ) : ℍ :=
  ⟨(z:ℂ)/r,by
    rw [Complex.div_natCast_im]
    exact div_pos z.im_pos (by exact_mod_cast hr)⟩

def U (hr : 0<r) (F : ℍ → ℂ) (z : ℍ) := packet r F (shrink hr z)

namespace Slice
private theorem frac (γ : SL(2,ℤ)) (z : ℍ) :
    ((γ•z:ℍ):ℂ)=((γ 0 0:ℂ)*z+(γ 0 1:ℂ))/((γ 1 0:ℂ)*z+(γ 1 1:ℂ)) := by
  rw [coe_specialLinearGroup_apply γ z]
  simp

private theorem det_one (γ : SL(2,ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0=1 := by
  have h := γ.property
  rwa [Matrix.det_fin_two] at h

private def unimod (a b c d : ℤ) (h : a*d-b*c=1) : SL(2,ℤ) :=
  ⟨!![a,b;c,d],by rw [Matrix.det_fin_two];exact h⟩


private theorem permutes (hr : 0<r) {a d : ℤ} (b : ℤ) (he : (a:ZMod r)*d=1) :
    ∃ F : Equiv.Perm (Fin r), ∀ i, (r:ℤ) ∣ b+i.val*d-(F i).val*a := by
  let _ : NeZero r := ⟨hr.ne'⟩
  let f : Fin r → Fin r := fun i =>
    ⟨((d:ZMod r)*(b+i.val*(d:ZMod r))).val,ZMod.val_lt _⟩
  have eq (i : Fin r) : ((f i).val:ZMod r) = (d:ZMod r)*(b+i.val*(d:ZMod r)) :=
    ZMod.natCast_zmod_val _
  have inv (i : Fin r) : (a:ZMod r)*((a:ZMod r)*(f i).val-b) = i.val := by
    rw [eq,←mul_assoc,he,one_mul]
    linear_combination (i.val:ZMod r)*he
  have hf : Function.Injective f := by
    intro i j hij
    have h : (i.val:ZMod r)=j.val := by rw [←inv i,hij,inv]
    exact Fin.ext ((ZMod.val_natCast_of_lt i.isLt).symm.trans
      ((congrArg ZMod.val h).trans (ZMod.val_natCast_of_lt j.isLt)))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),fun i => ?_⟩
  change (r:ℤ) ∣ b+i.val*d-(f i).val*a
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [eq]
  linear_combination -((b:ZMod r)+i.val*(d:ZMod r))*he

private theorem transform {a b c d i j s : ℤ}
    (hc : s ∣ c) (h : a*d-b*c=1) (hk : s ∣ b+i*d-j*a) :
    ∃ A B D : ℤ, A*D-B*(s*c)=1 ∧ A=a+i*c ∧
      s*B + A*j=b+i*d ∧ D+c*j=d := by
  obtain ⟨t,rfl⟩ := hc
  obtain ⟨k,hk⟩ := hk
  refine ⟨a+i*s*t,k-i*j*t,d-j*s*t,?_,?_,?_,?_⟩
  · linear_combination h + s*t*hk
  · ring
  · linear_combination -hk
  · ring

private theorem intertwine {A B D a b c d i j s : ℤ}
    (hA : A=a+i*c) (hB : s*B + A*j=b+i*d) (hD : D+c*j=d)
    (z : ℂ) (hs : (s:ℂ) ≠ 0) (hne : (c:ℂ)*z+d≠0) :
    ((A:ℂ)*((z+j)/s)+B)/((s:ℂ)*c*((z+j)/s)+D) =
      (((a:ℂ)*z+b)/((c:ℂ)*z+d)+i)/(s:ℂ) := by
  have h₁ : (A:ℂ)=a+i*(c:ℂ) := by exact_mod_cast hA
  have h₂ : (s:ℂ)*B + A*(j:ℂ)=b+i*(d:ℂ) := by exact_mod_cast hB
  have h₃ : (D:ℂ)+c*(j:ℂ)=(d:ℂ) := by exact_mod_cast hD
  have hd : (s:ℂ)*c*((z+j)/s)+D = (c:ℂ)*z+d := by
    rw [mul_comm (s:ℂ),mul_assoc,mul_div_cancel₀ _ hs]
    linear_combination h₃
  rw [hd,div_eq_iff hne,div_mul_eq_mul_div,add_mul,div_mul_cancel₀ _ hne]
  field_simp
  linear_combination z*h₁+h₂

theorem conjugates (hr : 0<r) (hg : (r:ℤ) ∣ γ 1 0) :
    ∃ F : Equiv.Perm (Fin r), ∀ i, ∃ θ : SL(2,ℤ), θ 1 0=(r:ℤ)*γ 1 0 ∧
      ∀ z : ℍ, θ • shift (F i) (shrink hr z) = shift i (shrink hr (γ • z)) := by
  have hh : (γ 0 0:ZMod r)*γ 1 1=1 := by
    obtain ⟨t,ht⟩ := hg
    have h := det_one γ
    rw [ht] at h
    have he := congrArg (fun x : ℤ => (x:ZMod r)) h
    simpa [ZMod.natCast_self] using he
  obtain ⟨F,hF⟩ := permutes hr (γ 0 1) hh
  refine ⟨F,fun i => ?_⟩
  obtain ⟨A,B,D,h,hA,hB,hD⟩ := transform hg (det_one γ) (hF i)
  let θ := unimod A B ((r:ℤ)*γ 1 0) D h
  refine ⟨θ,rfl,fun z => ?_⟩
  have hne : (γ 1 0:ℂ)*z+(γ 1 1:ℂ)≠0 := by
    intro hs
    apply (γ•z:ℍ).ne_zero
    rw [frac]
    exact div_eq_zero_iff.mpr (Or.inr hs)
  have h' := intertwine hA hB hD z (by exact_mod_cast hr.ne') hne
  apply UpperHalfPlane.ext
  change _= ((γ•z:ℍ):ℂ)/r+(i.val:ℂ)/r
  rw [frac,frac]
  change ((A:ℂ)*((z:ℂ)/r+(F i).val/(r:ℂ))+B)/
    ((((r:ℤ)*γ 1 0:ℤ):ℂ)*((z:ℂ)/r+(F i).val/(r:ℂ))+D) = _
  simp only [←add_div,Int.cast_mul,Int.cast_natCast] at h' ⊢
  exact h'

end Slice

variable {F : ℍ → ℂ} {b : ℕ → ℂ} {G : AddSubgroup ℂ}

theorem law.slice (h : law M G F) (hr : 0<r) (hrN : r∣N) (hm : M∣N) :
    law N G (U hr F) := by
  intro γ hg z
  have hd : (r:ℤ) ∣ γ 1 0 := dvd_trans (by exact_mod_cast hrN : (r:ℤ)∣N) hg
  obtain ⟨perm,hperm⟩ := Slice.conjugates hr hd
  have ht : (M:ℤ) ∣ γ 1 0 := dvd_trans (by exact_mod_cast hm : (M:ℤ)∣N) hg
  unfold U Projector.packet
  rw [←Equiv.sum_comp perm (fun i => F (shift i (shrink hr z))),←Finset.sum_sub_distrib]
  refine G.sum_mem (fun i _ => ?_)
  obtain ⟨θ,hθ,he⟩ := hperm i
  rw [←he]
  exact h θ (by rw [hθ]; exact dvd_mul_of_dvd_right ht _) _

theorem series.slice (h : series b F) (hr : 0<r) :
    series (fun n => (r:ℂ)*b (r*n)) (U hr F) := by
  intro z
  have hj : Function.Injective (fun n : ℕ => r*n) :=
    fun _ _ e => Nat.eq_of_mul_eq_mul_left hr e
  have ht : (qt (shrink hr z))^r = qt z := by
    rw [qt,qt,←Complex.exp_nat_mul]
    congr 1
    change (r:ℂ)*(2*π*Complex.I*((z:ℂ)/r)) = _
    have hn : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
    field_simp
  let f := fun n => if r ∣ n then (r:ℂ)*(b n*(qt (shrink hr z))^n) else 0
  refine ((hj.hasSum_iff (f:=f) ?_).mpr (h.packet hr.ne' (shrink hr z))).congr_fun ?_
  · intro n hn
    exact ite_eq_right (show ¬ r ∣ n from fun h => let ⟨j,hj⟩ := h; hn ⟨j,hj.symm⟩)
  intro n
  simp only [f,Function.comp_apply,dvd_mul_right,ite_true,pow_mul,ht,mul_assoc]

theorem Away.slice (h : Away m N b) (hr : 0<r) (hrN : r∣N) :
    Away m N (fun n => (r:ℂ)*b (r*n)) := by
  intro p hp hpN n hn
  have hpr : ¬p ∣ r := fun h => hpN (h.trans hrN)
  have hh := h p hpN (r*n) (mul_ne_zero hr.ne' hn)
  have he : p∣r*n ↔ p∣n := by rw [hp.out.dvd_mul];simp [hpr]
  unfold wave at hh ⊢
  rw [mul_left_comm p r] at hh
  by_cases hd : p∣n
  · rw [ite_eq_left (he.mpr hd), Nat.mul_div_assoc r hd] at hh
    rw [ite_eq_left hd]
    linear_combination (r:ℂ)*hh
  · rw [ite_eq_right (mt he.mp hd)] at hh
    rw [ite_eq_right hd]
    linear_combination (r:ℂ)*hh

end DotsMod.Projector
#print axioms DotsMod.Projector.Slice.conjugates
#print axioms DotsMod.Projector.law.slice
#print axioms DotsMod.Projector.series.slice
#print axioms DotsMod.Projector.Away.slice