import ReciprocalSums.DescentConditions.CrossDCrew
import ReciprocalSums.DescentConditions.CrossDCargo
import ReciprocalSums.GaloisActions.CrossGPort
import ReciprocalSums.DescentCohomology.CTFleet

set_option maxHeartbeats 3900000
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.EllipticCurves.Center
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Tate CM.Tate.Wire CM.Return CM.Dyadic
open CM.Return.Landing (Model)
open CM.AxisPair (Fans)
open CM.AxisPair.Pulse (centralProduct mixedProduct FiniteSheet)
open CM.AxisPair.Facing
open ReciprocalSums.Selmer (Quad Γ Cuts)
open ReciprocalSums.Frobenius
open ReciprocalSums.TateModule (Axes)
open ReciprocalSums.EllipticCurves.Derivative
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System Topology TensorProduct
open Filter CM.QSeries CM.QSeries.Quay CM.QSeries.Jet ReciprocalSums.OnePlace
open ReciprocalSums.QuadraticOrders NumberField
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.CrossDyad.Node
namespace Pulse
local notation "K₂" => ℂ_[2]
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]
open ReciprocalSums.RayClassGroups PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology

variable {N p q:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime]
    {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {α β δ:ℚ} {χ:Quad ℚ} {sm:RadicalFrame α β}
    {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic} {r:ℕ→ℕ} {γ:ℕ→cutGroup χ} {d:ℕ}
    {X:WithEis W p N q} {J:Model} {ιc:AA→+*ℂ}

private theorem gather {A B C D:ℕ→Type}
    [∀i,Inhabited (A i)] [∀i,Inhabited (B i)] [∀i,Inhabited (C i)] [∀i,Inhabited (D i)]
    (P:∀i,A i→B i→C i→D i→Prop) (h:∀ᶠ i in atTop,∃a b c d,P i a b c d) :
    ∃(a:∀i,A i) (b:∀i,B i) (c:∀i,C i) (d:∀i,D i),∀ᶠ i in atTop,P i (a i) (b i) (c i) (d i):=by
  have h₁ (i:ℕ): ∃a b c d,(∃a b c d,P i a b c d)→P i a b c d := by
    by_cases hi:∃a b c d,P i a b c d
    · obtain ⟨a,b,c,d,ha⟩:=hi
      exact ⟨a,b,c,d,fun _=>ha⟩
    exact ⟨default,default,default,default,fun t=>False.elim (hi t)⟩
  choose a b c d h₂ using h₁
  exact ⟨a,b,c,d,h.mono h₂⟩

def Fleet (sm:RadicalFrame α β) (δ:ℚ) (θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic)
    (r:ℕ→ℕ) (γ:ℕ→cutGroup χ) (d:ℕ) (X:WithEis W p N q) (J:Model) (ιc:AA→+*ℂ) : Prop :=
  ∃ (_:∀i,Fact (r i).Prime) (π₀:(𝓞 W)→+*ZMod N), Reverse X.o X.πN π₀ ∧
  ∃ (σ:ℂ→+*K₂) (G:Geom α β→+K₂), (∀x,σ (X.o.i x)=incl (X.S.e x)) ∧
    Ray.Calibrated (σ.comp ιc) δ G ∧
  ∃ (z:ClassGroup (𝓞 W)→O) (u:Oˣ) (D:∀n,Fibre X.S.e X.o n),
    Ray.Mounted θ d X J ιc z G u D ∧
  ∃ (b₀:Γ ℚ) (g₀:Γ k₂) (v:ℕ→Unram.L) (Z:Points (α:K₂) (β:K₂)→+K₂),
    emb b₀=σ.comp ιc ∧ cyclo 2 g₀ ∧ Compatible g₀ v ∧ NormalLog (α:=α) (β:=β) Z ∧
  ∃(hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ), IsOfFinAddOrder (oldTrace π₀ X.o X.R (Triad.read ιc J α β)) ∧
        ∀ᶠ n:ℕ in atTop, ∃w:ℕ→ℕ, Tendsto w atTop atTop ∧
        ∀(Extra:∀i,(((cutField χ).fixingSubgroup)→*Digit (height (r i)))→Prop),
          (∀ᶠ i in atTop,∃(x:((cutField χ).fixingSubgroup)) (φ:((cutField χ).fixingSubgroup)→*Digit (height (r i))),
            ExactTame ((cutField χ).fixingSubgroup) (r i) x ∧ Signed (r i) x φ ∧ Extra i φ) →
        ∃ (ξ:∀i,cutGroup χ→*Digit (height (r i))) (Y:∀i,ReciprocalSums.DescentCohomology.Ink.I (height (r i))→Geom (α:k₂) (β:k₂))
          (c:∀i,ReciprocalSums.DescentCohomology.Ink.I (height (r i))→O) (A:ℕ→Sheet O),
          (∀ᶠ i in atTop,Crew sm δ θ (r i) d X J ιc π₀ G z u D b₀ g₀ v Z hs n (w i)
            (Extra i) (ξ i) (Y i) (c i) (A i)) ∧
          ∀V:Ultrafilter ℕ, (V:Filter ℕ)≤atTop→∃(F:Sheet O) (f:Tape),
            Tendsto A V (𝓝 F) ∧ Tendsto (fun i=>ReciprocalSums.DescentCohomology.Ink.stamp (c i)) V (𝓝 f) ∧
            edgeOrder (edge F)=↑(d+16:ℕ) ∧
            (∃a b,InfinitePair (δ.den:O) (countNum (β/α) δ (Disk.root α)) a b f (PowerSeries.constantCoeff F)) ∧
            (∃u:PowerSeries k₂,IsUnit u ∧ up (PowerSeries.constantCoeff F)=u*up f^2) ∧
            PowerSeries.order (up (PowerSeries.constantCoeff F))=(2:ℕ) • PowerSeries.order (up f)

theorem Port.fleet {V:Axes (Geom α β)} (h:Port sm V δ θ r γ d X J ιc) (M:Packet α β) (hd:δ≠0)
    (hh:Tendsto (fun i=>height (r i)) atTop atTop) : Fleet sm δ θ r γ d X J ιc := by
  obtain ⟨hr,π₀,hπ,σ,G,hσ,hG,z,u,D,hM,b₀,g₀,v,Z,hem,hg₀,hv,hZ,hs,hQ,H⟩:=h
  let _ := hr
  refine ⟨hr,π₀,hπ,σ,G,hσ,hG,z,u,D,hM,b₀,g₀,v,Z,hem,hg₀,hv,hZ,hs,hQ,?_⟩
  filter_upwards [AxisPair.Pulse.diagonal (N:=N) _ H] with n hn
  obtain ⟨w,hw,hW⟩:=hn
  refine ⟨w,hw,?_⟩
  intro Extra he
  let row := fun (i:ℕ)=>Crew sm δ θ (r i) d X J ιc π₀ G z u D b₀ g₀ v Z hs n (w i) (Extra i)
  have hR:∀ᶠ i in atTop,∃ξ Y c F,row i ξ Y c F := by
    filter_upwards [he,hW] with i hi hwi
    obtain ⟨x,φ,hx,hφ,ha⟩:=hi
    obtain ⟨hdiv,y,ψ,_,halign,hy,hψ⟩:=ReciprocalSums.DescentCohomology.Stage.signed_along (cut_fixing χ) hx hφ
    obtain ⟨⟨P⟩,R',hr',hm⟩:=hwi
    obtain ⟨L,a,T,hj,atq,hc,c,F,hF⟩:=hm P hdiv hy hψ
    exact ⟨ψ,_,c,F,x,φ,hx,hφ,ha,halign,P,R',L,a,hr',T,hj,
      atq,hc,rfl,hF⟩
  obtain ⟨ξ,Y,c,A,hA⟩:=gather row hR
  refine ⟨ξ,Y,c,A,hA,?_⟩
  intro V hV
  have hall : ∀ᶠ i in V,Parcel α β δ g₀ v Z (height (r i)) (branchMap hs b₀ (ξ i)) (Y i) (c i) (A i) ∧
      edgeOrder (edge (A i))=↑(d+16:ℕ):=by
    filter_upwards [hA.filter_mono hV] with i hi
    obtain ⟨x,φ,_,_,_,_,P,R',L,a,_,T,_,_,_,hY,hF⟩:=hi
    rw [hY]
    exact ⟨hF.1,hF.2.2⟩
  exact same_center M.disk hd (hh.mono_left hV)
    (hall.mono fun _ h'=>h'.1) (hall.mono fun _ h'=>h'.2)

end Pulse
end ReciprocalSums.CrossPrime.Triad
end
