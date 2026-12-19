import ReciprocalSums.LocalRamification.RamPlus
import ReciprocalSums.CMForms.CMPulseCalibrate
import ReciprocalSums.DescentCohomology.CTSection

/-! Genuine local-to-global calibration at the chosen place.
The ramified coordinate uses all inertia elements, and the same constant c
for every height and every choice of compatible or incompatible primitive
root. The lift of Frobenius may be chosen separately at each fixed height.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
namespace ReciprocalSums.DescentCohomology.LocalTwo.Unram
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.Primary ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.QuadraticOrders
open CM CM.AxisPair CM.Tate.Wire CM.Dyadic
open scoped Classical
local notation "C₂" => ℂ_[2]
local notation "A₂" => PadicAlgCl 2
local notation "G₂" => Γ ℚ_[2]
local notation "V₂" => (Rat.castHom ℚ_[2])

def realizeAt (a:GI) : AA→+*A₂ := (closureMap V₂).comp a.toRingEquiv.toRingHom

theorem into_send (a:GI) (g:G₂) (x:AA) :
    realizeAt a (send a g x)=g (realizeAt a x) := by
  change closureMap V₂ (a (send a g x))=g (closureMap V₂ (a x))
  rw [show a (send a g x)=(resGal V₂ g) (a x) by
        rw [send,←AlgEquiv.mul_apply,←mul_assoc,←mul_assoc,
          mul_inv_cancel,one_mul,AlgEquiv.mul_apply],over_act]

variable {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k} {χ:Quad ℚ}
    {n:ℕ} {ζ:A₂} {g:G₂} {b:cutGroup χ→*Multiplicative ℤ_[2]} {c:ℤ_[2]ˣ}

theorem send_rotor (h:Splits χ) (a:GI)
    (he:∀z:ZI, ρ z=0 ↔ ‖emb a (algebraMap ZI AA z)‖<1) (hg:g∈inertia) :
    Rotor ρ (cyc (send a g)) (⟨send a g,cut_send h a g⟩:cutGroup χ) := by
  refine ⟨?_,local_inertia a hg,rfl⟩
  let j:ZI→+*A₂ := (realizeAt a).comp (algebraMap ZI AA)
  have eq (z:ZI):j (send a g • z)=g (j z) := into_send a g _
  have hp (z:ZI) (hz:ρ z=0):ρ (send a g • z)=0 := by
    rw [he] at hz ⊢
    change ‖evaluate2 (j (send a g • z))‖<1
    rw [eq,gal_norm]
    exact hz
  have ho (d:ℕ) (hd:Odd d) (z:ZI) (hz:z^d=1) : send a g • z=z^1 := by
    have hinj:Function.Injective j := (realizeAt a).injective.comp NumberField.RingOfIntegers.coe_injective
    apply hinj
    rw [eq,hg d hd (j z) (by rw [←map_pow,hz,map_one]),pow_one]
  intro z
  exact (lift_law ρ (send a g) 1 (by decide) hp ho z).trans (pow_one _)

theorem send_digit (h:Splits χ) (a:GI)
    (he:∀z:ZI, ρ z=0 ↔ ‖emb a (algebraMap ZI AA z)‖<1)
    (hb:∀w i,Rotor ρ w i→(b i).toAdd=c.val*log4 w)
    (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ)) (hg:g∈inertia)
    (v:Tate.U n) (hv:g ζ=ζ^(v:Tate.R n).val) :
    red n (localShift h a b g).toAdd=red n c.val*CM.Dyadic.digit n v := by
  have hr:=send_rotor h a he hg
  let w:=cyc (send a g)
  obtain ⟨z,hz⟩:=HasEnoughRootsOfUnity.exists_isPrimitiveRoot AA (2^(n+2))
  have hd:g ζ=ζ^(red (n+2) w.val).val := by
    obtain ⟨j,_,hj⟩:=(hz.map_of_injective (realizeAt a).injective).eq_pow_of_pow_eq_one hζ.pow_eq_one
    rw [←hj,map_pow,←into_send]
    have hzr:send a g z=z^(red (n+2) w.val).val:=hr.rotates _ hz.pow_eq_one
    rw [hzr,map_pow,pow_right_comm]
  have hval := hζ.pow_inj (red (n+2) w.val).val_lt (v:Tate.R n).val_lt (hd.symm.trans hv)
  have hw:redU (n+2) w=v := Units.ext (ZMod.val_injective _ hval)
  rw [localShift,hb _ _ hr,map_mul,← hw,digit_red]

theorem fixed_frob (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ)) :
    ∃f:G₂, cyclo 2 f ∧ f ζ=ζ := by
  obtain ⟨f,hf⟩:=arithmetic_frob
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
  refine ⟨γ⁻¹*f,?_,?_⟩
  · intro d hd y hy
    have hγ':γ⁻¹∈inertia:=inertia.inv_mem hγ
    rw [AlgEquiv.mul_apply,hf d hd y hy,map_pow,hγ' d hd y hy]
  rw [AlgEquiv.mul_apply,←hw,←he,←AlgEquiv.mul_apply,inv_mul_cancel]
  rfl


section
open CM.Tate CM.Return CM.Return.Landing
open CM.Tate.DyadicMarker CM.AxisPair.PrincipalTest
open scoped nonZeroDivisors
variable {A:Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Fintype (ClassGroup A)] [Ring.HasFiniteQuotients A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    {p N q:ℕ} [Fact p.Prime] [NeZero N]
    {π:A→+*ZMod N} {f:Form p N}
    {rep:Reps A N q} {l:ClassGroup A→ℤ_[2]}
    {σ:ℂ→+*C₂}

theorem full_local (h:Splits χ) (a:GI)
    (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hσ:∀x,σ (o.i x)=incl (S.e x))
    (ha:emb a=σ.comp ιc)
    (he:∀z:ZI,ρ z=0 ↔ ‖emb a (algebraMap ZI AA z)‖<1)
    (hd:2∣N) (hh:Odd (Fintype.card (ClassGroup A)))
    (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (hl:Labels (e:=S.e) (o:=o) rep l)
    (hb:∀w,Ray.Law ιc o S.e π rep l w (b w).toAdd) :
    ∃c:ℤ_[2]ˣ, (∀w i,Rotor ρ w i→(b i).toAdd=c.val*log4 w) ∧
      ∀ {n:ℕ} {ζ:A₂},IsPrimitiveRoot ζ (2^(n+2):ℕ)→
        ∀g∈inertia,∀v:Tate.U n,g ζ=ζ^(v:Tate.R n).val→
          red n (localShift h a b g).toAdd=red n c.val*CM.Dyadic.digit n v := by
  have he' : ∀z:ZI,ρ z=0 ↔ ‖σ (ιc (algebraMap ZI AA z))‖<1 := by
    rw [ha] at he
    exact he
  obtain ⟨c,hc⟩:=Pulse.unit_shift o S ho hχ ιc hσ he' hd hh hu hl hb
  exact ⟨c,hc,fun {_ _} hζ _ hg v hv=>send_digit h a he hc hζ hg v hv⟩

end
end ReciprocalSums.DescentCohomology.LocalTwo.Unram
