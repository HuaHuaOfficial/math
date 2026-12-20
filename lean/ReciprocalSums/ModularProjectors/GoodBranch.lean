import ReciprocalSums.ModularProjectors.GoodHecke
import ReciprocalSums.CurveModels.CuspPeriod

/-! Genuine action of Gamma0(M) on all p+1 branches.
The lower-left congruence uses only p coprime to M, never p=1 mod M.
The same permutation also works for unrestricted cusp substitutions. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace ReciprocalSums.ModularForms.Projector.Branch
open UpperHalfPlane ReciprocalSums.ModularForms.Cusp
open scoped Classical MatrixGroups
variable {p M : ℕ} [Fact p.Prime]

def Fits (v : ℤ × ℤ) : Option (Fin p) → Prop
  | none => (p:ℤ) ∣ v.1
  | some i => (p:ℤ) ∣ v.2-v.1*i.val

theorem find (v : ℤ × ℤ) : ∃ j : Option (Fin p), Fits v j := by
  by_cases hp : (p:ℤ) ∣ v.1
  · exact ⟨none,hp⟩
  have he : (v.1:ZMod p) ≠ 0 := fun e => hp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e)
  let t := (v.2:ZMod p) / v.1
  refine ⟨some ⟨t.val,t.val_lt⟩,?_⟩
  change (p:ℤ) ∣ v.2-v.1*t.val
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    ZMod.natCast_zmod_val,show (v.1:ZMod p)*t=v.2 from mul_div_cancel₀ _ he,sub_self]

omit [Fact p.Prime] in
theorem cross {j : Option (Fin p)} {v w : ℤ × ℤ} (h : Fits v j) (h' : Fits w j) :
    (p:ℤ) ∣ v.1*w.2-v.2*w.1 := by
  cases j with
  | none => exact dvd_sub (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right h' _)
  | some i =>
    rw [show v.1*w.2-v.2*w.1 = v.1*(w.2-w.1*i.val)-(v.2-v.1*i.val)*w.1 by ring]
    exact dvd_sub (dvd_mul_of_dvd_right h' _) (dvd_mul_of_dvd_left h _)

def active (γ : SL(2,ℤ)) : Option (Fin p) → ℤ × ℤ
  | none => (γ 1 0,γ 1 1)
  | some i => (γ 0 0+i.val*γ 1 0,γ 0 1+i.val*γ 1 1)

def top (γ : SL(2,ℤ)) : Option (Fin p) → ℤ × ℤ
  | none => (p*γ 0 0,p*γ 0 1)
  | some i => active γ (some i)

def bot (γ : SL(2,ℤ)) : Option (Fin p) → ℤ × ℤ
  | none => (γ 1 0,γ 1 1)
  | some _ => (p*γ 1 0,p*γ 1 1)

omit [Fact p.Prime] in
theorem detp (γ : SL(2,ℤ)) (i : Option (Fin p)) :
    (top γ i).1*(bot γ i).2-(top γ i).2*(bot γ i).1=(p:ℤ) := by
  cases i <;> simp only [top,bot,active] <;> linear_combination (p:ℤ)*(det γ)

theorem unique (γ : SL(2,ℤ)) (i j : Option (Fin p))
    (h : (p:ℤ) ∣ (active γ i).1*(active γ j).2-(active γ i).2*(active γ j).1) :
    i=j := by
  have hp := (Fact.out : p.Prime).not_dvd_one
  have hn : ¬(p:ℤ)∣1 := by exact_mod_cast hp
  rcases i with _|i <;> rcases j with _|j <;> simp only [active] at h
  · rfl
  · exfalso
    apply hn
    have hd : γ 1 0*(γ 0 1+j.val*γ 1 1)-γ 1 1*(γ 0 0+j.val*γ 1 0) = -1 := by
      linear_combination -(det γ)
    rwa [hd,dvd_neg] at h
  · exfalso
    apply hn
    have hd : (γ 0 0+i.val*γ 1 0)*γ 1 1-(γ 0 1+i.val*γ 1 1)*γ 1 0 = 1 := by
      linear_combination det γ
    rwa [hd] at h
  · have hd : (γ 0 0+i.val*γ 1 0)*(γ 0 1+j.val*γ 1 1)-
        (γ 0 1+i.val*γ 1 1)*(γ 0 0+j.val*γ 1 0) = (j.val:ℤ)-i.val := by
      linear_combination ((j.val:ℤ)-i.val)*(det γ)
    rw [hd,←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,
      Int.cast_natCast,sub_eq_zero] at h
    have he := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt j.isLt,ZMod.val_natCast_of_lt i.isLt] at he
    exact congrArg some (Fin.ext he.symm)

theorem rows (γ : SL(2,ℤ)) :
    ∃ π : Equiv.Perm (Option (Fin p)), ∀ i, Fits (top γ i) (π i) ∧ Fits (bot γ i) (π i) := by
  choose σ hs using fun i : Option (Fin p) => find (p:=p) (active γ i)
  have hi : Function.Injective σ := by
    intro i j h
    exact unique γ i j (cross (hs i) (h.symm ▸ hs j))
  have hd (r s : ℤ) (j : Option (Fin p)) : Fits (p*r,p*s) j := by
    cases j with
    | none => exact dvd_mul_right _ _
    | some j => exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  refine ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hi),?_⟩
  rintro (_|i)
  · exact ⟨hd _ _ _,hs none⟩
  · exact ⟨hs (some i),hd _ _ _⟩

theorem node_matrix (γ : SL(2,ℤ)) (z : ℍ) (i : Option (Fin p)) :
    (node p i (γ • z):ℂ) = (((top γ i).1:ℂ)*z+(top γ i).2) /
      (((bot γ i).1:ℂ)*z+(bot γ i).2) := by
  have hδ : (γ 1 0:ℂ)*z+(γ 1 1:ℂ)≠0 := by
    intro h
    exact (γ • z : ℍ).ne_zero (by rw [mob,h,div_zero])
  cases i with
  | none =>
    change (p:ℂ)*((γ • z:ℍ):ℂ)=_
    simp only [mob,top,bot,Int.cast_mul,Int.cast_natCast]
    rw [←mul_div_assoc]
    congr 1; ring
  | some i =>
    change (((γ • z:ℍ):ℂ)+i.val)/(p:ℂ)=_
    rw [mob,div_add' _ _ _ hδ,div_div]
    simp only [top,bot,active,Int.cast_mul,Int.cast_add,Int.cast_natCast]
    congr 1 <;> ring

theorem left (γ : SL(2,ℤ)) (i j : Option (Fin p)) (h₁ : Fits (top γ i) j)
    (h₂ : Fits (bot γ i) j) :
    ∃ κ : SL(2,ℤ), (∀ z, node p i (γ • z) = κ • node p j z) ∧
      (∀ M, ¬p∣M → (M:ℤ)∣γ 1 0 → (M:ℤ)∣κ 1 0) := by
  obtain ⟨a,b,h₁',h₂'⟩ : ∃ a b:ℤ, (top γ i).1=a ∧ (top γ i).2=b := ⟨_,_,rfl,rfl⟩
  obtain ⟨c,d,h₃',h₄'⟩ : ∃ c d:ℤ, (bot γ i).1=c ∧ (bot γ i).2=d := ⟨_,_,rfl,rfl⟩
  have hdet := detp γ i
  rw [h₁',h₂',h₃',h₄'] at hdet
  have hlev (M : ℕ) (hc : (M:ℤ)∣γ 1 0) : (M:ℤ)∣c := by
    rw [←h₃']
    cases i with
    | none => exact hc
    | some i => exact dvd_mul_of_dvd_right hc _
  have hp := (Fact.out : p.Prime)
  have hp' : (p:ℤ)≠0 := Int.natCast_ne_zero.mpr hp.ne_zero
  cases j with
  | none =>
    change (p:ℤ) ∣ (top γ i).1 at h₁
    change (p:ℤ) ∣ (bot γ i).1 at h₂
    rw [h₁'] at h₁
    rw [h₃'] at h₂
    obtain ⟨u,hu⟩ := h₁
    obtain ⟨w,hw⟩ := h₂
    have hd : u*d-b*w=1 := by
      apply mul_left_cancel₀ hp'
      rw [hu,hw] at hdet
      linear_combination hdet
    refine ⟨ReciprocalSums.ModularForms.Cusp.make u b w d hd,?_,?_⟩
    · intro z
      apply UpperHalfPlane.ext
      rw [node_matrix,h₁',h₂',h₃',h₄',hu,hw,mob_make,
        show (node p none z : ℂ)=(p:ℂ)*z from rfl]
      push_cast
      congr 1 <;> ring
    intro M hn hc
    change (M:ℤ) ∣ w
    exact (Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr hn).symm).dvd_of_dvd_mul_left
      (by rw [←hw]; exact hlev M hc)
  | some j =>
    change (p:ℤ) ∣ (top γ i).2-(top γ i).1*j.val at h₁
    change (p:ℤ) ∣ (bot γ i).2-(bot γ i).1*j.val at h₂
    rw [h₁',h₂'] at h₁
    rw [h₃',h₄'] at h₂
    obtain ⟨v,hv⟩ := h₁
    obtain ⟨x,hx⟩ := h₂
    have hd : a*x-v*c=1 := by
      apply mul_left_cancel₀ hp'
      linear_combination hdet - a*hx + c*hv
    refine ⟨ReciprocalSums.ModularForms.Cusp.make a v c x hd,?_,fun M _ hc => hlev M hc⟩
    intro z
    apply UpperHalfPlane.ext
    rw [node_matrix,h₁',h₂',h₃',h₄',mob_make,
      show (node p (some j) z:ℂ)=((z:ℂ)+j.val)/p from rfl]
    have hpc : (p:ℂ)≠0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have he (a b v : ℤ) (h : b-a*j.val=(p:ℤ)*v) :
        (a:ℂ)*(((z:ℂ)+j.val)/p)+v = ((a:ℂ)*z+b)/p := by
      have ht : (b:ℂ)-a*(j.val:ℂ)=(p:ℂ)*v := by exact_mod_cast h
      field_simp
      linear_combination -ht
    rw [he a b v hv,he c d x hx,div_div_div_cancel_right₀ hpc]

theorem permute (γ : SL(2,ℤ)) (p : ℕ) [Fact p.Prime] :
    ∃ (π : Equiv.Perm (Option (Fin p))) (κ : Option (Fin p) → SL(2,ℤ)),
      (∀ i z, node p i (γ • z) = κ i • node p (π i) z) ∧
      ∀ M, ¬ p ∣ M → (M:ℤ) ∣ γ 1 0 → ∀ i, (M:ℤ) ∣ (κ i) 1 0 := by
  obtain ⟨π,hπ⟩ := rows (p:=p) γ
  choose κ hk hl using fun i => left γ i (π i) (hπ i).1 (hπ i).2
  exact ⟨π,κ,hk,fun M hn hg i => hl i M hn hg⟩

end ReciprocalSums.ModularForms.Projector.Branch
