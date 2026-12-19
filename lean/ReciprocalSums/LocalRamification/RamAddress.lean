import ReciprocalSums.LocalRamification.RamThin

/-! Genuine local Galois elements applied to the shifted geometric and
scalar rows. The chosen primitive root may vary with the layer. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
namespace ReciprocalSums.DescentCohomology.LocalTwo.Unram
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.Primary ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.QuadraticOrders
open CM CM.AxisPair CM.Tate CM.Tate.Wire CM.Dyadic
open scoped Classical
local notation "C₂" => ℂ_[2]
local notation "A₂" => PadicAlgCl 2
local notation "G₂" => Γ ℚ_[2]
local notation "V₂" => (Rat.castHom ℚ_[2])
variable {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k} {χ:Quad ℚ}
    {n:ℕ} {ζ:A₂} {g:G₂} {b:cutGroup χ→*Multiplicative ℤ_[2]} {c:ℤ_[2]ˣ}

theorem adjust (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ)) (f:G₂) :
    ∃σ∈inertia,(σ*f) ζ=ζ := by
  obtain ⟨w,_,hw⟩:=hζ.eq_pow_of_pow_eq_one (show (f ζ)^(2^(n+2):ℕ)=1 by
    rw [←map_pow,hζ.pow_eq_one,map_one])
  have hw':Odd w := by
    rcases Nat.even_or_odd w with ⟨s,hs⟩|hs
    · have he:w*2^(n+1)=2^(n+2)*s := by rw [hs];ring
      have ho:=hζ.map_of_injective f.injective
      exact False.elim (ho.pow_ne_one_of_pos_of_lt (l:=2^(n+1)) (by positivity)
        (pow_lt_pow_right₀ (by decide) (by omega)) (by
          rw [←hw,←pow_mul,he,pow_mul,hζ.pow_eq_one,one_pow]))
    exact hs
  obtain ⟨γ,hγ,he⟩:=spin hζ w hw'
  refine ⟨γ⁻¹,inertia.inv_mem hγ,?_⟩
  rw [AlgEquiv.mul_apply,←hw,←he,←AlgEquiv.mul_apply,inv_mul_cancel]
  rfl

theorem half_unit (n:ℕ) (c:ℤ_[2]ˣ) :
    red (n+1) c.val * 2^n=2^n := by
  have ho:red 1 c.val=1 :=
    (show ∀v:ZMod 2,v≠0→v=1 by decide) _ (c.isUnit.map (red 1)).ne_zero
  obtain ⟨u,hu⟩:=(CM.Dyadic.red_zero 1 (c.val-1)).mp (by rw [map_sub,ho,map_one,sub_self])
  have hp:red (n+1) ((c.val-1)*2^n)=0 :=
    (CM.Dyadic.red_zero _ _).mpr ⟨u,by rw [hu];ring⟩
  rwa [map_mul,map_sub,map_one,map_pow,map_ofNat,sub_mul,one_mul,sub_eq_zero] at hp

theorem axis_shift (h:Splits χ) (a:GI)
    (he:∀z:ZI, ρ z=0 ↔ ‖emb a (algebraMap ZI AA z)‖<1)
    (hb:∀w i,Rotor ρ w i→(b i).toAdd=c.val*log4 w)
    (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ)) (hg:g∈inertia) :
    (g ζ=ζ → red (n+1) (localShift h a b g).toAdd=0) ∧
    (g ζ= -ζ → red (n+1) (localShift h a b g).toAdd=2^n) ∧
    (g ζ=ζ⁻¹ → red (n+1) (localShift h a b g).toAdd=0) := by
  let ψ:AddChar (Tate.R (n+1)) A₂:=AddChar.zmodChar _ hζ.pow_eq_one
  have h₁:ψ 1=ζ:=by
    have hu:=AddChar.zmodChar_apply' hζ.pow_eq_one 1
    rw [Nat.cast_one,pow_one] at hu
    exact hu
  have hd (v:Tate.U (n+1)) (hv:g ζ=ψ v) := send_digit h a he hb hζ hg v hv
  refine ⟨fun ht=>?_,fun ht=>?_,fun ht=>?_⟩
  · rw [hd 1 (by rw [Units.val_one,h₁,ht]),(digit_kernel (n+1) 1).mpr (.inl rfl),mul_zero]
  · have hf:ψ (Tate.flip (n+1))= -ζ := by
      have hp:=minpoly.aeval L ζ
      rw [cyclotomic_minpoly hζ,map_add,map_pow,Polynomial.aeval_X,map_one] at hp
      have hv:(Tate.flip (n+1):Tate.R (n+1))=((1+2^(n+1+1):ℕ):Tate.R (n+1)) := by
        change red (n+1+2) (1+2^(n+1+1))=_
        rw [map_add,map_pow,map_one,map_ofNat,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
      rw [hv]
      dsimp only [ψ]
      rw [AddChar.zmodChar_apply',pow_add,pow_one,eq_neg_of_add_eq_zero_left hp,mul_neg_one]
    rw [hd (Tate.flip (n+1)) (ht.trans hf.symm),Tate.Half.flip_half,half_unit]
  · rw [hd (-1) (by rw [Units.val_neg,Units.val_one,AddChar.map_neg_eq_inv,h₁,ht]),
        (digit_kernel (n+1) (-1)).mpr (.inr rfl),mul_zero]

theorem thin_axis (h:Splits χ) (a:GI)
    (he:∀z:ZI, ρ z=0 ↔ ‖emb a (algebraMap ZI AA z)‖<1)
    (hb:∀w i,Rotor ρ w i→(b i).toAdd=c.val*log4 w)
    (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ))
    {K:ℕ} {ε m:ℚ} (s:Sample K ε m)
    (V:ZMod (2^(n+1))→Geom (m:ℚ_[2]))
    (hi:∀g∈inertia,∀t, act (m:ℚ_[2]) g (V t)=V (t+red (n+1) (localShift h a b g).toAdd))
    (ha:∀t,V (t+2^n)= -V t) :
    (∀t,thin m ((2:ℕ)^(n+1+2) • V t)) ∧
    ∀g∈inertia, g ζ=ζ⁻¹→∀t,act (m:ℚ_[2]) g (V t)=V t := by
  refine ⟨fun t=>ram_thin s hζ ?_ ?_,fun g hg hz t=>?_⟩
  · intro g hg hz
    rw [hi g hg,(axis_shift h a he hb hζ hg).1 hz,add_zero]
  · intro g hg hz
    rw [hi g hg,(axis_shift h a he hb hζ hg).2.1 hz,ha]
  · rw [hi g hg,(axis_shift h a he hb hζ hg).2.2 hz,add_zero]

end ReciprocalSums.DescentCohomology.LocalTwo.Unram
