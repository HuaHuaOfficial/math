import ReciprocalSums.ModularForms.CrossHRotate
import ReciprocalSums.Cohomology.CrossMTwisted
import ReciprocalSums.GaloisActions.CrossGODAway
import ReciprocalSums.Cohomology.CrossMRowAgainst
import ReciprocalSums.PrincipalSeries.Lineage

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 930000
namespace ReciprocalSums.CrossPrime.Triad.Braid
open ReciprocalSums.DescentCohomology.Braid (Motion Reflects cross_gauge damping damping_ne pay_slot)
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Dial Wave)
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.Selmer ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius Filter ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace
open ReciprocalSums.DescentCohomology.Braid (shrink_digit)
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "O" => ℤ_[2]
variable {χ:Quad ℚ} {m₀ m₁:ℚ} {I J R W:Type} [AddCommGroup I] [Fintype I] [Fintype J]
    [CommRing R] [Algebra O R] [CommRing W] [Algebra O W]
    {e C:ℕ} {b:Γ ℚ→I} {s:G₂→I} {a:I→R} {a':I→W}
    {a₀ b₀ b₂:Γ ℚ} {D:I→Geom m₀ m₁}
    {T:R→+*W} {M:Dial J R}
open ReciprocalSums.TateModule ReciprocalSums.EllipticCurves.Tower.Binary.Compass
open ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.EllipticCurves.Center.Receiver.CM
local notation "AA₂" => PadicAlgCl 2

variable {J':Type} [Fintype J'] (N:Dial J' W)
    {ζ:AA₂} {r:I} {c:R} {Y:GI→W→+Geom m₀ m₁} {z:GI→I→Geom m₀ m₁}
    {U:Axes (Geom m₀ m₁)} {τ:GI} {P Q:I→Geom m₀ m₁}

def StableSheet (χ:Quad ℚ) (P:I→Geom m₀ m₁) (ζ:AA₂) : Prop :=
  ∀a₀:GI,∀g:G₂,g∈ReciprocalSums.DescentCohomology.LocalTwo.Unram.inertia → g ζ=ζ →
    twistedRes dyad a₀⁻¹ g∈cutGroup χ→
      ∀j,G5.CTSk.act (stable m₀ m₁) (twistedRes dyad a₀⁻¹ g) (P j)=P j

def Measured (χ:Quad ℚ) (M:Dial J R) (a:I→R) (T:R→+*W) (b:GI→I) (e:ℕ)
    (c:R) (z:GI→I→Geom m₀ m₁) (Y:GI→W→+Geom m₀ m₁) : Prop :=
  ∃w:R→+Geom m₀ m₁,(∀v,(2:ℕ)^e • w v=0) ∧
    ∀g:cutGroup χ,∀v:R,Y g.val (T v)=
      (∑j,(PadicInt.toZModPow e (M.coeff (v*(c*a j)))).val • z g.val j) -
        (G5.CTSk.act (stable m₀ m₁) g.val (w (a (b g.val)*v))-w v)

theorem TwistedDescent.reduce_to {E:ℕ}
    (d:Base m₀ m₁ U χ τ) (hb:Motion (cutGroup χ) b)
    (hz:TwistedDescent χ b E P Q z) (he:e≤E) :
    ∃z':GI→I→Geom m₀ m₁,TwistedDescent χ b e P ((2:ℕ)^(E-e) • Q) z' ∧
      ∀g:cutGroup χ,∀j,z' g.val j=(2:ℕ)^(E-e) • z g.val j:=by
  let r:ℕ:=2^(E-e)
  have hr:(2:ℕ)^e*r=(2:ℕ)^E:=by rw [show r=(2:ℕ)^(E-e) from rfl,←pow_add,Nat.add_sub_of_le he]
  have hq (j:I):(2:ℕ)^e • (r • Q) j=P j:=by
    rw [Pi.smul_apply,←mul_smul,hr,hz.division]
  have hc (g:cutGroup χ) (j:I) : ∃A,AbelianAt χ A ∧
      (2:ℕ)^e • A=move m₀ m₁ g (P (j+b g.val))-P j:=by
    obtain ⟨A,hA,hA'⟩:=hz.admits g j
    exact ⟨r • A,hA.nsmul r,by rw [←mul_smul,hr,hA']⟩
  obtain ⟨z',hz'⟩:=Triad.TwistedDescent.descend_at d hb hz.abelian hq hc
  refine ⟨z',hz',?_⟩
  intro g j
  obtain ⟨A,hA,hA'⟩:=hz.admits g j
  have hu:(2:ℕ)^e • (r • A)=move m₀ m₁ g (P (j+b g.val))-P j:=by
    rw [←mul_smul,hr,hA']
  change z' g.val j=r • z g.val j
  rw [hz'.formula g j _ (hA.nsmul r) hu,hz.formula g j A hA hA',Pi.smul_apply,Pi.smul_apply,
    map_nsmul,smul_comm r (4:ℕ)]
  simp only [nsmul_sub]

theorem Measured.of_press {E:ℕ}
    (d:Base m₀ m₁ U χ τ) (hb:Motion (cutGroup χ) b)
    (hz:TwistedDescent χ (-b) E P Q z) (he:e≤E)
    {δ:O} {w:R→+Geom m₀ m₁} (hw:∀t,(2:ℕ)^e • w t=0)
    {v:cutGroup χ→W→+Geom m₀ m₁}
    (hf:∀x:cutGroup χ,∀t:R,v x (T t)=
      (2:ℕ)^(E-e) • mirrorLedger M a hz.thread 1 x (δ • t) -
       (move m₀ m₁ x (w (a (b x.val)*t))-w t)) :
    ∃z':GI→I→Geom m₀ m₁,TwistedDescent χ (-b) e P ((2:ℕ)^(E-e) • Q) z' ∧
      Measured χ M a T b e (algebraMap O R δ) z' (spread v):=by
  obtain ⟨z',hz',hv⟩:=TwistedDescent.reduce_to d hb.backwards hz he
  refine ⟨z',hz',w,hw,?_⟩
  intro g t
  rw [spread_val _ _ g.property,hf,Algebra.smul_def,←mirrorLedger_scale,mirrorLedger_apply,
    Finset.smul_sum]
  refine congrArg (fun x:Geom m₀ m₁=>x-(move m₀ m₁ g (w (a (b g.val)*t))-w t)) ?_
  refine Finset.sum_congr rfl fun j _=>?_
  rw [smul_comm,←hv,shrink_digit (hz'.thread.apt _ g.property j) he]

theorem Measured.represents (hc:Measured χ M a T b e c z Y)
    (ht:Function.Surjective T) (ha:Wave e a) :
    OddDeck.Represents χ (-b) e 0 z Y:=by
  obtain ⟨w,hw,h⟩:=hc
  exact OddDeck.Represents.of_row T ht ha
    (fun v j=>(PadicInt.toZModPow e (M.coeff (v*(c*a j)))).val) w hw h

theorem Measured.translated (hc:Measured χ M a T b e c z Y)
    (u:R) :
    Measured χ M a T b e (u*c) z (ReciprocalSums.CrossPrime.Triad.Weave.shiftBy (T u) Y):=by
  obtain ⟨w,hw,h⟩:=hc
  let w':R→+Geom m₀ m₁:=w.comp (AddMonoidHom.mulLeft u)
  have hw' (v:R): w' v=w (u*v):=rfl
  refine ⟨w',fun v=>hw (u*v),?_⟩
  intro g v
  rw [ReciprocalSums.CrossPrime.Triad.Weave.shiftBy_at,←map_mul T u v,h,hw',hw',mul_left_comm u (a (b g.val)) v]
  simp only [←mul_assoc,mul_comm u v]

theorem Measured.multiplied (hc:Measured χ M a T b e c z Y)
    (k:ℕ) : Measured χ M a T b e ((k:R)*c) z (k • Y):=by
  have hk:=hc.translated (k:R)
  have he:ReciprocalSums.CrossPrime.Triad.Weave.shiftBy (T (k:R)) Y=k • Y:=by
    funext g
    apply AddMonoidHom.ext
    intro v
    rw [ReciprocalSums.CrossPrime.Triad.Weave.shiftBy_at,map_natCast,←nsmul_eq_mul,map_nsmul]
    rfl
  rwa [he] at hk

end ReciprocalSums.CrossPrime.Triad.Braid
end
