import ReciprocalSums.DescentConditions.CrossDBoard
import ReciprocalSums.DescentConditions.CrossDDovetail
import ReciprocalSums.DescentConditions.CrossDTake
import ReciprocalSums.DescentConditions.CrossDWeave
import ReciprocalSums.DescentCohomology.CTReef

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Quad Cuts)
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Tate CM.Tate.Wire CM.Return CM.Dyadic
open CM.Return.Landing (Model)
open CM.AxisPair.Pulse (Test centralProduct mixedProduct FiniteSheet)
open CM.AxisPair.Ray (positioned)
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal IsLocalRing NumberField
open CM.QSeries CM.QSeries.Quay CM.QSeries.Jet ReciprocalSums.QuadraticOrders
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System Topology TensorProduct
namespace Pulse
local notation "K₂" => ℂ_[2]
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]

open CM.AxisPair.Angle (inertia_quiet both)
open ReciprocalSums.CrossDyad.Node
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2

variable {N p q r h n:ℕ} [NeZero N] [Fact p.Prime]
    [Fact q.Prime] [Fact r.Prime] {α β δ:ℚ}
    {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {J:Model} {π₀:(𝓞 W)→+*ZMod N}
    {χ:Quad ℚ} {ιc:AA→+*ℂ} {G:Geom α β→+K₂}
    {z:ClassGroup (𝓞 W)→O} {b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {P:Split (𝓞 W) r} {R':Reps (𝓞 W) N r}
    {L:(ZMod r)ˣ→*Digit h} {a:ClassGroup (𝓞 W)→ZMod (2^h)}
    {ψ:cutGroup χ→*Digit h} {x:cutGroup χ}
    {u:Oˣ} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {D:∀n,Fibre X.S.e X.o n} {s t d:ℕ} {b₀:Γ ℚ} {g₀:Γ k₂} {w:ℤ}
    {v:ℕ→Unram.L} {Z:Points (α:K₂) (β:K₂)→+K₂}
    {F:Sheet O} {c:ReciprocalSums.DescentCohomology.Ink.I h→O} {hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ}
    {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k}
    {ζ:A₂} {c₀:Oˣ} {uu:ReciprocalSums.DescentCohomology.Ink.I (n+1)→Tate.U (n+1)} {γ:ReciprocalSums.DescentCohomology.Ink.I (n+1)→G₂}

variable {hα:α≠0} {hm:β≠0} {hl:α≠β}

def Invoice (α δ:ℚ) (n h:ℕ) (F:Sheet O) (u:Oˣ) (x:ReciprocalSums.DescentCohomology.Ink.I (n+1)×ReciprocalSums.DescentCohomology.Ink.I h→O)
    (h₂:(2:O)∈maximalIdeal O) : Prop :=
  let C:Tape→+*Sheet O := PowerSeries.C
  let c:O→+*Tape := PowerSeries.C
  let Φ:=ReciprocalSums.EllipticCurves.Horizontal.tame (specialize h₂ n)
  ∃E:Sheet O,PowerSeries.constantCoeff (PowerSeries.constantCoeff E)=1 ∧
    wrap h ∣ Φ (C (c (Disk.root α*counter (n+1) δ))^2*F) -
      Φ (C (c (δ.den:O))^2*(E*(press (beam u x)*press (beam u (reverseBoth x)))))

def Recovered (α β:ℚ) (n h:ℕ) (Z:Points (α:K₂) (β:K₂)→+K₂)
    (Y:ReciprocalSums.DescentCohomology.Ink.I (n+1)×ReciprocalSums.DescentCohomology.Ink.I h→Geom (α:k₂) (β:k₂)) (t:G₂→*Multiplicative (ReciprocalSums.DescentCohomology.Ink.I (n+1)×ReciprocalSums.DescentCohomology.Ink.I h))
    (γ:ReciprocalSums.DescentCohomology.Ink.I (n+1)→G₂) (ζ:A₂) (c₀:Oˣ) (f:G₂) (v:ℕ→Unram.L)
    (x:ReciprocalSums.DescentCohomology.Ink.I (n+1)×ReciprocalSums.DescentCohomology.Ink.I h→O) : Prop :=
  ∀(d:Disk.Key α) (L:ReciprocalSums.EllipticCurves.Points ((β/α:ℚ):K₂)→+K₂),
    ReciprocalSums.DescentCohomology.LocalTwo.Unram.NormalLog (m:=β/α) L →
      (∀P,CM.Tate.incl (Disk.root α)*Z (Disk.overC d β P)=L P) →
        CM.AxisPair.Pulse.Recovered (β/α) n h L ((Disk.overA d β).symm ∘ Y) t γ ζ c₀ f v x

set_option maxHeartbeats 4100000 in
theorem Taken.recover (pk:Packet α β)
    (T:Angle.Table X.o X.πN π₀ ιc X.S.e R' P hα hm hl J 1 z
      ((ReciprocalSums.OnePlace.scale u.val).comp θ) L a ψ)
    (H:Taken α β δ hs b₀ g₀ v Z s t d X π₀ ιc J R' P L a ψ u z G D c F)
    (hlo:s ≤ n+1) (hhi:n+1 ≤ s+t) (hn:n+1≤h)
    (hr:Odd r) (hx:ReciprocalSums.RayClassGroups.Signed r x ψ)
    (he:∀j:ZI,ρ j=0 ↔ ‖emb b₀ (algebraMap ZI AA j)‖<1)
    (hb:∀w i,Rotor ρ w i→(((ReciprocalSums.OnePlace.scale u.val).comp θ) i).toAdd=c₀.val*log4 w)
    (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ)) (mu:High.Mark ζ uu γ)
    {f:G₂} (hf:cyclo 2 f) (hfix:f ζ=ζ)
    {v':ℕ→Unram.L} (hv:Compatible f v')
    (hZ:Triad.NormalLog (α:=α) (β:=β) Z) (hd:δ≠0) (hG:Triad.Ray.Calibrated (emb b₀) δ G)
    (h₂:(2:O)∈maximalIdeal O) :
    let Y:=branchAt α β b₀ ∘ Angle.groupRow X.o X.πN ιc J R' P L a z α β (D (n+1))
    let τ:=branchMap hs b₀ (both (n+1) ((ReciprocalSums.OnePlace.scale u.val).comp θ) ψ)
    ∃p:ReciprocalSums.DescentCohomology.Ink.I (n+1)×ReciprocalSums.DescentCohomology.Ink.I h→O,
      Recovered α β n h Z Y τ γ ζ c₀ f v' p ∧ Invoice α δ n h F u p h₂ := by
  intro Y τ
  obtain ⟨d₀,L₀,hL₀,hEL⟩:=hZ
  obtain ⟨p,hp,ht⟩:=T.boarded pk d₀ (D (n+1)) hn hr hx hs b₀ he hb hζ mu hf hfix hv hL₀ hd hG
  have hq:∀σ∈inertia,localShift hs b₀ ψ σ=1:=
    fun σ hσ=>inertia_quiet hr hx ⟨_,cut_send hs b₀ σ⟩ (local_inertia b₀ hσ)
  have hy:=T.shifted d₀ (D (n+1)) hs b₀
  have hthin:∀j,thin (β/α) (framed (β/α) ((Disk.overA d₀ β).symm ∘ Y) j):=
    (node_marked_frame hs b₀ he hb hζ pk.node_depth hy hq).1
  obtain ⟨r',e⟩:=corrected hf hv
  let d':=(τ f).toAdd
  refine ⟨p,?_,press (beam u (e.both d')),?_,?_⟩
  · intro d₁ L₁ _ he₁
    have eq:L₁=L₀ := by
      ext P
      rw [←he₁,←hEL]
      <;> rfl
    subst L₁
    have hV:=node_thin_power pk.node_depth (shifted_frame hy) hthin (n+1)
    exact ⟨hV.1,hV.2,hp⟩
  · exact (beam_top _ _).trans (e.both_sum d')
  · exact disk_fit (l:=Disk.root α) (c:=c₀) (δ:=δ) (High.branch_primitive hζ) u e d' (exposed hn d') p
      (fun j=>bare X.o X.πN ιc J R' P L a z G (D j)) ht H.2.1 hlo hhi h₂

end Pulse
end ReciprocalSums.CrossPrime.Triad
end
