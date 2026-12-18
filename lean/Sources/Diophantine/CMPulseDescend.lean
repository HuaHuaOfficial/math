import ReceiverInverseFourier
import ReceiverTateValuation
import DotsCMPulseIntegral

/-! Quantitative finite Fourier recovery, including an antisymmetric
difference when only primitive Fourier data are known. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate.Wire
open IsUltrametricDist
open scoped Classical
local notation "K₂" => ℂ_[2]

private theorem rec_sum {ι:Type} {ε:ℝ} (he:0 ≤ ε)
    (f:ι→K₂) (s:Finset ι) (h:∀i,‖f i‖ ≤ ε) :
    ‖∑i∈s,f i‖ ≤ ε := by
  induction s using Finset.induction_on with
  | empty => simpa using he
  | insert i s hs ih =>
    rw [Finset.sum_insert hs]
    exact (norm_add_le_max _ _).trans (max_le (h i) ih)

private theorem rec_norm {n:ℕ} (ψ:AddChar (M n) K₂) (x:M n) : ‖ψ x‖=1 := by
  have he : (ψ x)^(2^n:ℕ)=1 := by
    rw [←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,
      show (↑(2^n:ℕ):M n)=0 from ZMod.natCast_self (2^n),
      zero_mul,AddChar.map_zero_eq_one]
  have h:=congrArg (fun z:K₂=>‖z‖) he
  rw [norm_pow,norm_one] at h
  exact (pow_left_inj₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
    (by positivity : (2:ℕ)^n≠0)).mp (h.trans (one_pow _).symm)

private theorem rec_prim (n:ℕ) : ∃ψ:AddChar (M n) K₂, ψ.IsPrimitive := by
  obtain ⟨ζ,hζ⟩:=HasEnoughRootsOfUnity.exists_isPrimitiveRoot K₂ (2^n)
  exact ⟨AddChar.zmodChar _ hζ.pow_eq_one,AddChar.zmodChar_primitive_of_primitive_root _ hζ⟩

private theorem rec_norm_card (n:ℕ) :
    ‖(Fintype.card (M n):K₂)‖=(1/2:ℝ)^n := by
  change ‖(Fintype.card (ZMod (2^n)):K₂)‖=_
  rw [ZMod.card,Nat.cast_pow,Nat.cast_ofNat,norm_pow,two_norm]

private theorem rec_shift {n:ℕ} (v:M n→K₂) (ψ:AddChar (M n) K₂) (j:M n) :
    integral ψ v j = ∑ t, (ψ.mulShift j) t * v t := by
  unfold integral
  simp only [AddChar.mulShift_apply,mul_comm j]

theorem recover_bound {n k:ℕ} (v:M n→K₂)
    (hv:∀ θ:AddChar (M n) K₂, ‖∑ t, θ t * v t‖ ≤ (1/2:ℝ)^(k+n))
    (t:M n) : ‖v t‖ ≤ (1/2:ℝ)^k := by
  obtain ⟨ψ,hψ⟩:=rec_prim n
  rw [←congrFun (recover_unique ψ hψ v) t,recover,norm_div,rec_norm_card,
    div_le_iff₀ (by positivity),←pow_add]
  refine rec_sum (by positivity) _ _ (fun j=>?_ )
  rw [norm_mul,rec_norm,one_mul,rec_shift]
  exact hv _

theorem primitive_half {n:ℕ} {θ:AddChar (M (n+1)) K₂} (hp:θ.IsPrimitive) :
    θ (2^n)= -1 := by
  have h₀ : θ ((2:M (n+1))^n)^2=1 := by
    rw [sq,←AddChar.map_add_eq_mul,←mul_two,←pow_succ,
      show (2:M (n+1))^(n+1)=0 by simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^(n+1)),
      AddChar.map_zero_eq_one]
  have hn : (2:M (n+1))^n≠0 := by
    have h : (↑(2^n:ℕ):M (n+1))≠0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by positivity)
        (pow_lt_pow_right₀ (by decide : 1<(2:ℕ)) (by omega))
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using h
  exact (sq_eq_one_iff.mp h₀).resolve_left
    (mt (AddChar.IsPrimitive.zmod_char_eq_one_iff _ hp _).mp hn)

private theorem rec_kill {n:ℕ} {x:M (n+1)} (hx:¬IsUnit x) :
    x*2^n=0 := by
  obtain ⟨a,rfl⟩ : ∃a:ℕ, (a:M (n+1))=x := ⟨x.val,ZMod.natCast_zmod_val x⟩
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (Nat.succ_pos _),
    not_not] at hx
  obtain ⟨b,rfl⟩ := hx
  rw [show ((2*b:ℕ):M (n+1)) * 2^n = ↑(2^(n+1):ℕ) * (b:M (n+1))
    by push_cast;ring,ZMod.natCast_self,zero_mul]

theorem primitive_bound {n k:ℕ} (v:M (n+1)→K₂)
    (hv:∀ θ:AddChar (M (n+1)) K₂, θ.IsPrimitive →
      ‖∑ t, θ t * v t‖ ≤ (1/2:ℝ)^(k+(n+1))) (t:M (n+1)) :
    ‖v t-v (t+2^n)‖ ≤ (1/2:ℝ)^k := by
  obtain ⟨ψ,hψ⟩:=rec_prim (n+1)
  rw [←congrFun (recover_unique ψ hψ v) t,←congrFun (recover_unique ψ hψ v) (t+2^n),
    recover,recover,←sub_div,norm_div,rec_norm_card, div_le_iff₀ (by positivity),
    ←pow_add,←Finset.sum_sub_distrib]
  refine rec_sum (by positivity) _ _ (fun j=>?_ )
  by_cases hj:IsUnit j
  · have hm:(ψ.mulShift j).IsPrimitive := by
      refine AddChar.zmod_char_primitive_of_eq_one_only_at_zero _ _ (fun a ha=>?_)
      rw [AddChar.mulShift_apply,AddChar.IsPrimitive.zmod_char_eq_one_iff _ hψ] at ha
      exact hj.mul_left_cancel (ha.trans (mul_zero _).symm)
    have hu : ‖integral ψ v j‖≤(1/2:ℝ)^(k+(n+1)):=by rw [rec_shift];exact hv _ hm
    rw [sub_eq_add_neg]
    exact (norm_add_le_max _ _).trans (max_le
      (by rw [norm_mul,rec_norm,one_mul];exact hu)
      (by rw [norm_neg,norm_mul,rec_norm,one_mul];exact hu))
  rw [add_mul t _ j,mul_comm (2^n) j, rec_kill hj,add_zero,sub_self,norm_zero]
  positivity

end DotsCurve.Center.Receiver.CM.Tate.Wire
#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.recover_bound
#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.primitive_half
#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.primitive_bound
end

/-! CP1093–1102. Recover a mixed primitive row from both variables
and control the Fourier transform of its untwisted integral projection. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair.Pulse
open Tate Tate.Wire IsUltrametricDist
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical
local notation "K₂" => ℂ_[2]
variable {n h k:ℕ}

theorem norm_phase (θ:AddChar (ZMod (2^n)) K₂) (x:ZMod (2^n)) : ‖θ x‖=1 := by
  have he : (θ x)^(2^n:ℕ)=1 := by
    rw [←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,CharP.cast_eq_zero,zero_mul,AddChar.map_zero_eq_one]
  have hv:=congrArg (fun z:K₂=>‖z‖) he
  rw [norm_pow,norm_one] at hv
  exact (pow_left_inj₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
    (by positivity : (2:ℕ)^n≠0)).mp (hv.trans (one_pow _).symm)


theorem small_full {J:Type} [Fintype J] {ε:ℝ} (he:0≤ε) (f:J→K₂) (h:∀j,‖f j‖≤ε) :
    ‖∑ j,f j‖≤ε:=by
  suffices ∀s:Finset J, ‖∑j∈s,f j‖≤ε from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using he
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact add_norm_le (h j) ih

def test₁ (θ:AddChar (M n) K₂) (v:M n→K₂) := ∑x,θ x*v x

def test₂ (θ:AddChar (M n) K₂) (η:AddChar (M h) K₂) (v:M n×M h→K₂) :=
  ∑x,(θ x.1*η x.2)*v x

theorem test₂_eq (θ:AddChar (M n) K₂) (η:AddChar (M h) K₂) (v:M n×M h→K₂) :
    test₂ θ η v=test₁ η (fun y=>test₁ θ (fun x=>v (x,y))):=by
  rw [test₂,Fintype.sum_prod_type,Finset.sum_comm]
  unfold test₁
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _=>Finset.sum_congr rfl (fun _ _=>by ring))

theorem test₁_small {ε:ℝ} (he:0≤ε) (θ:AddChar (M n) K₂)
    (v:M n→K₂) (h:∀x,‖v x‖≤ε) : ‖test₁ θ v‖≤ε:=by
  refine small_full he _ (fun x=>?_)
  rw [norm_mul,norm_phase,one_mul]
  exact h x

theorem primitive₂ (v:M (n+1) × M h→K₂)
    (hv:∀(θ:AddChar (M (n+1)) K₂)(η:AddChar (M h) K₂),θ.IsPrimitive→
      ‖test₂ θ η v‖≤(1/2:ℝ)^(k+(n+1)+h)) (x:M (n+1)) (y:M h) :
    ‖v (x,y)-v (x+2^n,y)‖≤(1/2:ℝ)^k:=by
  refine primitive_bound (fun t=>v (t,y)) ?_ x
  intro θ ht
  refine recover_bound (fun z=>test₁ θ (fun t=>v (t,z))) ?_ y
  intro η
  have hc:=hv θ η ht
  rw [test₂_eq] at hc
  exact hc

theorem test₁_half (θ:AddChar (M (n+1)) K₂) (ht:θ (2^n)= -1)
    (v:M (n+1)→K₂) (hv:∀x,‖v x-v (x+2^n)‖≤(1/2:ℝ)^(k+1)) :
    ‖test₁ θ v‖≤(1/2:ℝ)^k:=by
  have e:(2:K₂)*test₁ θ v=test₁ θ (fun t=>v t-v (t+2^n)):=by
    rw [two_mul]
    unfold test₁
    nth_rw 2 [← Equiv.sum_comp (Equiv.addRight (2^n:M (n+1))) (fun t=>θ t*v t)]
    rw [←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _=>?_
    change θ t*v t+θ (t+2^n)*v (t+2^n)=_
    rw [AddChar.map_add_eq_mul,ht]
    ring
  have hp:=test₁_small (by positivity:(0:ℝ)≤(1/2)^(k+1)) θ (fun t=>v t-v (t+2^n)) hv
  rw [←e,norm_mul,two_norm,pow_succ'] at hp
  exact le_of_mul_le_mul_left hp (by norm_num)

#print axioms test₂_eq
#print axioms primitive₂
#print axioms test₁_half
end DotsCurve.Center.Receiver.CM.AxisPair.Pulse
end

/-! CP1103–1114. An additive retraction need not be multiplicative.
Project after taking all products, not before. All phases are tested
at once; nonprimitive horizontal phases are not hypotheses. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair.Pulse
open Tate Tate.Wire IsUltrametricDist
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical
local notation "K₂" => ℂ_[2]
variable {n h k:ℕ}


def view (i:ℤ) : coeffs→+*K₂ :=
  (Pi.evalRingHom (fun _ : ℤ=>K₂) i).comp coeffs.subtype

def put (f:coeffs→+ℤ_[2]) : coeffs→+K₂:=incl.toAddMonoidHom.comp f

theorem view_put (f:coeffs→+ℤ_[2]) (hf:f 1=1)
    (i:ℤ) (x:coeffs) (y:ℤ_[2])
    (he:‖view i x - incl y‖≤(1/2:ℝ)^k) : ‖put f x - incl y‖≤(1/2:ℝ)^k:=
  red_close _ _ k (clock_read f hf i k x y he)

theorem project₁ (f:coeffs→+ℤ_[2]) (hf:f 1=1) (i:ℤ)
    (x:M h→coeffs) (y:M h→ℤ_[2])
    (hv:∀η:AddChar (M h) K₂,
      ‖test₁ η (fun t=>view i (x t)-incl (y t))‖≤(1/2:ℝ)^(k+h))
    (η:AddChar (M h) K₂) :
    ‖test₁ η (fun t=>put f (x t)-incl (y t))‖≤(1/2:ℝ)^k:=by
  refine test₁_small (by positivity) η _ (fun t=>view_put f hf i _ _ ?_)
  exact recover_bound (fun u=>view i (x u)-incl (y u)) hv t

theorem project₂ (f:coeffs→+ℤ_[2]) (hf:f 1=1) (i:ℤ)
    (x:M (n+1)×M h→coeffs) (y:M (n+1)×M h→ℤ_[2])
    (hv:∀(θ:AddChar (M (n+1)) K₂)(η:AddChar (M h) K₂),θ.IsPrimitive→
      ‖test₂ θ η (fun t=>view i (x t)-incl (y t))‖≤(1/2:ℝ)^(k+1+(n+1)+h))
    (θ:AddChar (M (n+1)) K₂) (η:AddChar (M h) K₂) (ht:θ.IsPrimitive) :
    ‖test₂ θ η (fun t=>put f (x t)-incl (y t))‖≤(1/2:ℝ)^k:=by
  rw [test₂_eq]
  refine test₁_small (by positivity) η _ (fun b=>test₁_half θ (primitive_half ht) _ ?_)
  intro a
  have hl:=primitive₂ (k:=k+1) (fun t=>view i (x t)-incl (y t)) hv a b
  rw [sub_sub_sub_comm,←map_sub,←map_sub] at hl
  have ha:=view_put f hf i _ _ hl
  rw [map_sub,map_sub,sub_sub_sub_comm] at ha
  exact ha

theorem test₁_sub (η:AddChar (M h) K₂) (x y:M h→K₂) :
    test₁ η (fun t=>x t-y t)=test₁ η x-test₁ η y:=by
  simp only [test₁,mul_sub,Finset.sum_sub_distrib]

theorem test₂_sub (θ:AddChar (M n) K₂) (η:AddChar (M h) K₂) (x y:M n×M h→K₂) :
    test₂ θ η (fun t=>x t-y t)=test₂ θ η x-test₂ θ η y:=by
  simp only [test₂,mul_sub,Finset.sum_sub_distrib]

theorem projected (f:coeffs→+ℤ_[2]) (hf:f 1=1) (i:ℤ)
    (x:M n×M h→coeffs) (y:M n×M h→ℤ_[2]) (hn:0<n)
    (hv:∀(θ:AddChar (M n) K₂)(η:AddChar (M h) K₂),θ.IsPrimitive→
      ‖test₂ θ η (view i ∘ x)-test₂ θ η (incl ∘ y)‖≤(1/2:ℝ)^(k+1+n+h))
    (θ:AddChar (M n) K₂) (η:AddChar (M h) K₂) (ht:θ.IsPrimitive) :
    ‖test₂ θ η (put f ∘ x)-test₂ θ η (incl ∘ y)‖≤(1/2:ℝ)^k:=by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [←test₂_sub]
  refine project₂ f hf i x y ?_ θ η ht
  intro α β hα
  have ha:=hv α β hα
  rw [←test₂_sub] at ha
  exact ha

#print axioms view_put
#print axioms project₁
#print axioms project₂
#print axioms projected
end DotsCurve.Center.Receiver.CM.AxisPair.Pulse
end