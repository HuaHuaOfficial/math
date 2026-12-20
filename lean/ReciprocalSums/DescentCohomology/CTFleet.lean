import ReciprocalSums.DescentCohomology.CTPort
import ReciprocalSums.DescentCohomology.CTTide
import ReciprocalSums.DescentCohomology.CTCargo

/-!
# The same signed Selmer models and varying sheets

The additional predicate on the signed probe can contain the actual tower,
its upper/lower tests and the whole recorded row. The argument does not
choose a different probe or change the sequence on passing to a limit.
-/
set_option autoImplicit false
set_option maxHeartbeats 3700000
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

variable {K N p q:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime]
    {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {m ε δ:ℚ} {χ:Quad ℚ} {sm:Sample K ε m}
    {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic} {r:ℕ→ℕ} {γ:ℕ→cutGroup χ} {d:ℕ}
    {X:WithEis W p N q} {J:Model} {ιc:AA→+*ℂ}


def Crew (sm:Sample K ε m) (δ:ℚ)
    (θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic) (r:ℕ) [Fact r.Prime]
    (d:ℕ) (X:WithEis W p N q) (J:Model) (ιc:AA→+*ℂ)
    (π₀:(𝓞 W)→+*ZMod N) (G:Geom m→+K₂) (z:ClassGroup (𝓞 W)→O) (u:Oˣ)
    (D:∀n,Fibre X.S.e X.o n) (b₀:Γ ℚ) (g₀:Γ k₂) (v:ℕ→Unram.L) (Z:Points (m:K₂)→+K₂)
    (τ:Γ ℚ) (hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ) (g:Tate ((ordinary m).HSel χ))
    (n w:ℕ) (Extra:(((cutField χ).fixingSubgroup)→*Digit (height r))→Prop)
    (ψ:cutGroup χ→*Digit (height r)) (Y:I (height r)→Geom (m:k₂))
    (c:I (height r)→O) (F:Sheet O) : Prop :=
  let b:=(ReciprocalSums.OnePlace.scale u.val).comp θ
  ∃(x:((cutField χ).fixingSubgroup)) (φ:((cutField χ).fixingSubgroup)→*Digit (height r)),
    ExactTame ((cutField χ).fixingSubgroup) r x ∧ Signed r x φ ∧ Extra φ ∧
    (∀ (t:((cutField χ).fixingSubgroup)) (t':cutGroup χ),t.val=t'.val→φ t=ψ t') ∧
  ∃(P:Split (𝓞 W) r) (R':Reps (𝓞 W) N r) (L:(ZMod r)ˣ→*Digit (height r))
    (a:ClassGroup (𝓞 W)→I (height r)),
    R'.rep=X.R.rep ∧
    Angle.Table X.o X.πN π₀ ιc X.S.e R' P sm.gates.1.ne' sm.gates.2.1.ne J 1 z b L a ψ ∧
    (∀v:Digit (height r),∃y:cutGroup χ,b y=1 ∧ ψ y=v) ∧
    (∀j:ℕ,j≤w →
      let xj:=(((1:O)*((J_matrix sm τ).trace-2)) • g) (dyadicModuleEquiv (denominator j))
      (ordinary m).HLevel χ ((1:ℤ) • newTrace π₀ X.o R' P (read ιc J m)) j xj ∧
      Angle.At sm.gates.1.ne' X.o π₀ ιc R' P sm.gates.2.1.ne J 1 j L a ψ xj) ∧
    (centralProduct (bare0 X.o π₀ ιc J R' P L a G) 0 =
       (((pointTrace m r-2:ℤ):K₂)*G (oldTrace π₀ X.o X.R (read ιc J m)))^2) ∧
    Y=branchAt m b₀ ∘ Integral.pile (Angle.address L a) (Angle.pay ιc J m 1 X.o π₀ R' P) ∧
    Taken m δ hs b₀ g₀ v Z (n+1) w d X π₀ ιc J R' P L a ψ u z G D c F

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

def Fleet (sm:Sample K ε m) (δ:ℚ) (θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic)
    (r:ℕ→ℕ) (γ:ℕ→cutGroup χ) (d:ℕ) (X:WithEis W p N q) (J:Model) (ιc:AA→+*ℂ) : Prop :=
  ∃ (_:∀i,Fact (r i).Prime) (π₀:(𝓞 W)→+*ZMod N), Reverse X.o X.πN π₀ ∧
  ∃ (σ:ℂ→+*K₂) (G:Geom m→+K₂), (∀x,σ (X.o.i x)=incl (X.S.e x)) ∧
    Ray.Calibrated (σ.comp ιc) δ G ∧
  ∃ (z:ClassGroup (𝓞 W)→O) (u:Oˣ) (D:∀n,Fibre X.S.e X.o n),
    Ray.Mounted θ d X J ιc z G u D ∧
  ∃ (b₀:Γ ℚ) (g₀:Γ k₂) (v:ℕ→Unram.L) (Z:Points (m:K₂)→+K₂),
    emb b₀=σ.comp ιc ∧ cyclo 2 g₀ ∧ Compatible g₀ v ∧ NormalLog (m:=m) Z ∧
  ∃ (τ:Γ ℚ), (J_matrix sm τ).trace≠2 ∧
    Tendsto (fun i=>J_matrix sm (γ i).val) atTop (𝓝 (J_matrix sm τ)) ∧
      ∃(hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ) (Q:Points m) (g:Tate ((ordinary m).HSel χ)),
        ReciprocalSums.Selmer.base m Q=oldTrace π₀ X.o X.R (read ιc J m) ∧
        (ordinary m).HKummer χ (ReciprocalSums.Selmer.base m Q) g ∧

        ∀ᶠ n:ℕ in atTop, ∃w:ℕ→ℕ, Tendsto w atTop atTop ∧
        ∀(Extra:∀i,(((cutField χ).fixingSubgroup)→*Digit (height (r i)))→Prop),
          (∀ᶠ i in atTop,∃(x:((cutField χ).fixingSubgroup)) (φ:((cutField χ).fixingSubgroup)→*Digit (height (r i))),
            ExactTame ((cutField χ).fixingSubgroup) (r i) x ∧ Signed (r i) x φ ∧ Extra i φ) →
        ∃ (ξ:∀i,cutGroup χ→*Digit (height (r i))) (Y:∀i,I (height (r i))→Geom (m:k₂))
          (c:∀i,I (height (r i))→O) (A:ℕ→Sheet O),
          (∀ᶠ i in atTop,Crew sm δ θ (r i) d X J ιc π₀ G z u D b₀ g₀ v Z τ hs g n (w i)
            (Extra i) (ξ i) (Y i) (c i) (A i)) ∧
          ∀V:Ultrafilter ℕ, (V:Filter ℕ)≤atTop→∃(F:Sheet O) (f:Tape),
            Tendsto A V (𝓝 F) ∧ Tendsto (fun i=>ReciprocalSums.DescentCohomology.Ink.stamp (c i)) V (𝓝 f) ∧
            edgeOrder (edge F)=↑(d+16:ℕ) ∧
            (∃a b,InfinitePair (δ.den:O) (δ.num:O) a b f (PowerSeries.constantCoeff F)) ∧
            (∃u:PowerSeries k₂,IsUnit u ∧ up (PowerSeries.constantCoeff F)=u*up f^2) ∧
            PowerSeries.order (up (PowerSeries.constantCoeff F))=(2:ℕ) • PowerSeries.order (up f) ∧
            ∀j:ℕ,Reads m g₀ v Z V (fun i=>height (r i)) (fun i=>branchMap hs b₀ (ξ i)) Y f j

theorem Port.fleet (h:Port sm δ θ r γ d X J ιc) (hd:δ≠0)
    (hh:Tendsto (fun i=>height (r i)) atTop atTop) : Fleet sm δ θ r γ d X J ιc := by
  obtain ⟨hr,π₀,hπ,σ,G,hσ,hG,z,u,D,hM,b₀,g₀,v,Z,hem,hg₀,hv,hZ,τ,hτ,ht,hs,Q,g,hQ,hg,H⟩:=h
  let _ := hr
  refine ⟨hr,π₀,hπ,σ,G,hσ,hG,z,u,D,hM,b₀,g₀,v,Z,hem,hg₀,hv,hZ,τ,hτ,ht,hs,Q,g,hQ,hg,?_⟩
  filter_upwards [diagonal (N:=N) _ H] with n hn
  obtain ⟨w,hw,hW⟩:=hn
  refine ⟨w,hw,?_⟩
  intro Extra he
  let row := fun (i:ℕ)=>Crew sm δ θ (r i) d X J ιc π₀ G z u D b₀ g₀ v Z τ hs g n (w i) (Extra i)
  have hR:∀ᶠ i in atTop,∃ξ Y c F,row i ξ Y c F := by
    filter_upwards [he,hW] with i hi hwi
    obtain ⟨x,φ,hx,hφ,ha⟩:=hi
    obtain ⟨hdiv,y,ψ,_,halign,hy,hψ⟩:=ReciprocalSums.DescentCohomology.Stage.signed_along (cut_fixing χ) hx hφ
    obtain ⟨⟨P⟩,R',hr',hm⟩:=hwi
    obtain ⟨L,a,T,hj,atq,hc,c,F,hF⟩:=hm P hdiv hy hψ
    exact ⟨ψ,_,c,F,x,φ,hx,hφ,ha,halign,P,R',L,a,hr',T,hj,
      fun _ hle=>T.lower_at atq hle,hc,rfl,hF⟩
  obtain ⟨ξ,Y,c,A,hA⟩:=gather row hR
  refine ⟨ξ,Y,c,A,hA,?_⟩
  intro V hV
  have hall : ∀ᶠ i in V,Parcel m δ g₀ v Z (height (r i)) (branchMap hs b₀ (ξ i)) (Y i) (c i) (A i) ∧
      edgeOrder (edge (A i))=↑(d+16:ℕ):=by
    filter_upwards [hA.filter_mono hV] with i hi
    obtain ⟨x,φ,_,_,_,_,P,R',L,a,_,T,_,_,_,hY,hF⟩:=hi
    rw [hY]
    exact ⟨hF.1,hF.2.2⟩
  exact same_center sm hd hg₀ hv hZ (hh.mono_left hV)
    (hall.mono fun _ h'=>h'.1) (hall.mono fun _ h'=>h'.2)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end
