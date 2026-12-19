import ReciprocalSums.DescentCohomology.CTBanks
import ReciprocalSums.DescentCohomology.CTFleet
import ReciprocalSums.DescentCohomology.CTRidge

/-!
# Actual two-sign local readings on each fixed wild sheet

Retain the signed probe and its address. The tame height may vary,
but the logarithmic price depends only on the fixed wild order. The
product of the two opposite readings is not assumed nonzero.
-/
set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open Tate Tate.Wire Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System Topology TensorProduct
local notation "K₂" => ℂ_[2]
open Velu UpperHalfPlane Filter QSeries ReciprocalSums.OnePlace
open ReciprocalSums.TateModule (J_matrix)
open QSeries.Quay QSeries.Jet ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.QuadraticOrders Facing NumberField

open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]


open ReciprocalSums.RayClassGroups PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology
open IsLocalRing Tate.Wire Angle
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2

variable {N K p q r h n d w:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    {m δ ε:ℚ} {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {J:Model} {π₀:(𝓞 W)→+*ZMod N}
    {χ:Quad ℚ} {ιc:AA→+*ℂ} {G:Geom m→+K₂}
    {z:ClassGroup (𝓞 W)→O} {b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {P:Split (𝓞 W) r} {R':Reps (𝓞 W) N r}
    {L:(ZMod r)ˣ→*Digit h} {a:ClassGroup (𝓞 W)→I h}
    {ψ:cutGroup χ→*Digit h} {x:cutGroup χ}
    {u:Oˣ} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {D:∀n,Fibre X.S.e X.o n} {s t:ℕ} {b₀:GI} {g₀:G₂}
    {v:ℕ→Unram.L} {Z:Points (m:K₂)→+K₂}
    {F:Sheet O} {c:I h→O} {hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ}
    {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k}
    {ζ:A₂} {c₀:Oˣ} {α:I (n+1)→Tate.U (n+1)} {γ:I (n+1)→G₂}

def Invoice (δ:ℚ) (n h:ℕ) (F:Sheet O) (u:Oˣ) (x:I (n+1)×I h→O)
    (h₂:(2:O)∈maximalIdeal O) : Prop :=
  let C:Tape→+*Sheet O := PowerSeries.C
  let c:O→+*Tape := PowerSeries.C
  let Φ:=ReciprocalSums.EllipticCurves.Horizontal.tame (specialize h₂ n)
  ∃E:Sheet O,PowerSeries.constantCoeff (PowerSeries.constantCoeff E)=1 ∧
    wrap h ∣ Φ (C (c (counter (n+1) δ))^2*F) -
      Φ (C (c (δ.den:O))^2*(E*(press (beam u x)*press (beam u (reverseBoth x)))))

def Recovered (m:ℚ) (n h:ℕ) (Z:Points (m:K₂)→+K₂)
    (Y:I (n+1)×I h→Geom (m:k₂)) (t:G₂→*Multiplicative (I (n+1)×I h))
    (γ:I (n+1)→G₂) (ζ:A₂) (c₀:Oˣ) (f:G₂) (v:ℕ→Unram.L)
    (x:I (n+1)×I h→O) : Prop :=
  let V:=(2:ℕ)^(n+1) • framed m Y
  Shift t V ∧ (∀j,thin m (V j)) ∧
  Rebuilt m Z V γ ζ (inertiaAddress c₀ (n+1) h) f (v h) h (t f).toAdd x

set_option maxHeartbeats 4100000 in
theorem Taken.recover (sm:Sample K ε m)
    (T:Angle.Table X.o X.πN π₀ ιc X.S.e R' P sm.gates.1.ne' sm.gates.2.1.ne J 1 z
      ((ReciprocalSums.OnePlace.scale u.val).comp θ) L a ψ)
    (H:Taken m δ hs b₀ g₀ v Z s t d X π₀ ιc J R' P L a ψ u z G D c F)
    (hlo:s ≤ n+1) (hhi:n+1 ≤ s+t) (hn:n+1≤h)
    (hr:Odd r) (hx:ReciprocalSums.RayClassGroups.Signed r x ψ)
    (he:∀j:ZI,ρ j=0 ↔ ‖emb b₀ (algebraMap ZI AA j)‖<1)
    (hb:∀w i,Rotor ρ w i→(((ReciprocalSums.OnePlace.scale u.val).comp θ) i).toAdd=c₀.val*log4 w)
    (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ)) (mu:High.Mark ζ α γ)
    {f:G₂} (hf:cyclo 2 f) (hfix:f ζ=ζ)
    {v':ℕ→Unram.L} (hv:Compatible f v')
    (hZ:NormalLog (m:=m) Z) (hd:δ≠0) (hG:Ray.Calibrated (emb b₀) δ G)
    (h₂:(2:O)∈maximalIdeal O) :
    let Y:=branchAt m b₀ ∘ Angle.groupRow X.o X.πN ιc J R' P L a z m (D (n+1))
    let τ:=branchMap hs b₀ (Angle.both (n+1) ((ReciprocalSums.OnePlace.scale u.val).comp θ) ψ)
    ∃p:I (n+1)×I h→O,
      Recovered m n h Z Y τ γ ζ c₀ f v' p ∧ Invoice δ n h F u p h₂ := by
  intro Y τ
  obtain ⟨p,hp,ht⟩:=T.boarded sm (D (n+1)) hn hr hx hs b₀ he hb hζ mu hf hfix hv hZ hd hG
  have hq:∀σ∈inertia,localShift hs b₀ ψ σ=1:=
    fun σ hσ=>inertia_quiet hr hx ⟨_,cut_send hs b₀ σ⟩ (local_inertia b₀ hσ)
  have hy:=T.shifted (D (n+1)) hs b₀
  have hthin:∀j,thin m (framed m Y j):=(marked_frame hs b₀ he hb hζ sm hy hq).1
  obtain ⟨r',e⟩:=corrected hf hv
  let d':=(τ f).toAdd
  refine ⟨p,⟨?_,?_,hp⟩,press (beam u (e.both d')),?_,?_⟩
  · exact (thin_power sm (shifted_frame hy) hthin (n+1)).1
  · exact (thin_power sm (shifted_frame hy) hthin (n+1)).2
  · exact (beam_top _ _).trans (e.both_sum d')
  · exact fit (c:=c₀) (δ:=δ) (High.branch_primitive hζ) u e d' (exposed hn d') p
      (fun j=>bare X.o X.πN ιc J R' P L a z G (D j)) ht H.2.1 hlo hhi h₂

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end
