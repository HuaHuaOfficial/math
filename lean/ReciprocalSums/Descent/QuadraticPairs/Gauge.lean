import ReciprocalSums.Descent.QuadraticPairs.Shifts
import ReciprocalSums.DescentCohomology.CTHarbour

/-! The clocks here are obtained from the exact signed arithmetic branches,
not from independent generators of a product of local Galois groups. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.AxisPair CM.Tate.Wire CM.Dyadic ReciprocalSums.Frobenius ReciprocalSums.OnePlace
open ReciprocalSums.Selmer Filter ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram
open ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator ReciprocalSums.DescentCohomology.Ink
open scoped Classical Topology
local notation "G" => Γ ℚ_[2]
local notation "O" => ℤ_[2]
local notation "A" => PadicAlgCl 2
variable {n h:ℕ} {ζ:A} {χ:Quad ℚ} {k:Type} [Field k] [CharP k 2]
  {ρ:ZI→+*k} {c:Oˣ} {b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}

abbrev coords (t:G→*Multiplicative (I (n+1))) (p:G→*Multiplicative (I h))
    (σ:G) : I (n+1)×I h:=(combine t p σ).toAdd

lemma Hand.minus {B:Type} [AddCommGroup B] {s:G→B} (hs:Hand s) : Hand (-s):=by
  obtain ⟨a,ha⟩:=hs.high
  refine ⟨fun g=>(hs.near g).mono fun γ h=>congrArg Neg.neg h,?_,a,?_⟩
  · intro g f
    simp only [Pi.neg_apply,hs.add,neg_add]
  exact fun g=>by rw [Pi.neg_apply,smul_neg,ha,neg_zero]

theorem Axis.minus {B:Type} [AddCommGroup B] {s:G→B} {r:B} (hs:Axis s r ζ)
    (hr:r+r=0) : Axis (-s) r ζ:=by
  refine ⟨hs.toHand.minus,?_,?_,?_⟩
  · exact fun g h e=>by rw [Pi.neg_apply,hs.fixed g h e,neg_zero]
  · exact fun g h e=>by rw [Pi.neg_apply,hs.anti g h e,neg_eq_of_add_eq_zero_left hr]
  exact fun g h e=>by rw [Pi.neg_apply,hs.real g h e,neg_zero]

def Measured (n:ℕ) (ζ:A) (t:G→*Multiplicative (I (n+1))) : Prop:=
  IsLocallyConstant t ∧ ∀σ∈inertia,
    (σ ζ=ζ→t σ=1) ∧ (σ ζ= -ζ→(t σ).toAdd=2^n) ∧ (σ ζ=ζ⁻¹→t σ=1)

theorem measured (ha:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ) (a:GI)
    (hb:Continuous b)
    (he:∀j:ZI,ρ j=0 ↔ ‖emb a (algebraMap ZI AA j)‖<1)
    (hm:∀u i,Rotor ρ u i→(b i).toAdd=c.val*log4 u)
    (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ)) :
    Measured n ζ (branchMap ha a ((shave (n+1)).comp b)):=by
  refine ⟨branch_lc ha a _ ((shave_cont _).comp hb),fun σ hσ=>?_⟩
  have h:=axis_shift ha a he hm hζ hσ
  exact ⟨h.1,h.2.1,h.2.2⟩

theorem Measured.axis {t:G→*Multiplicative (I (n+1))} (ht:Measured n ζ t)
    {p:G→*Multiplicative (I h)} (hp:IsLocallyConstant p)
    (hi:∀g∈inertia,p g=1) (hn:n+1≤h) :
    Axis (coords t p) (halfAddress n h) ζ:=by
  have hl:Loc (coords t p):=by
    intro σ
    have h₁:∀ᶠτ in 𝓝 σ,t τ=t σ:=(ht.1.isOpen_fiber (t σ)).mem_nhds rfl
    have h₂:∀ᶠτ in 𝓝 σ,p τ=p σ:=(hp.isOpen_fiber (p σ)).mem_nhds rfl
    filter_upwards [h₁,h₂] with τ hτ hτ'
    exact Prod.ext (congrArg Multiplicative.toAdd hτ) (congrArg Multiplicative.toAdd hτ')
  have hh:Hand (coords t p):=⟨hl,fun g f=>by rw [coords,map_mul];rfl,h,fun g=>exposed hn _⟩
  refine ⟨hh,?_,?_,?_⟩
  · exact fun σ h e=>Prod.ext (congrArg Multiplicative.toAdd ((ht.2 σ h).1 e))
      (congrArg Multiplicative.toAdd (hi σ h))
  · exact fun σ h e=>Prod.ext ((ht.2 σ h).2.1 e) (congrArg Multiplicative.toAdd (hi σ h))
  exact fun σ h e=>Prod.ext (congrArg Multiplicative.toAdd ((ht.2 σ h).2.2 e))
    (congrArg Multiplicative.toAdd (hi σ h))

lemma middle (c:Oˣ) (n h:ℕ) :
    inertiaAddress c (n+1) h (Dyadic.digit (n+1) (Tate.flip (n+1)))=halfAddress n h:=by
  rw [Tate.Half.flip_half]
  exact Prod.ext (half_unit n c) rfl

end ReciprocalSums.EllipticCurves.Tower.Binary.Duo
end
