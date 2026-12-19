import ReciprocalSums.Descent.SplitPrimes.Drop

/-! A genuine finite-layer M4 specialization. The exclusions
may depend on the height, but not on the Frobenius lift or character.
There is no completed coefficient ring or central rank hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
open Tate Velu UpperHalfPlane Return Return.Landing QSeries QSeries.Wheel
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.QuadraticOrders
open NumberField Filter QSeries.Quay ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors TensorProduct

variable {χ:Quad ℚ} {p N n q d r k:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime]
    {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {a:ClassGroup (𝓞 W)→ℤ_[2]} {m:ℚ} {M:Model}
    {V:ℂ→+Points (m:ℂ)} {c:ℂ} {ιc:AA→+*ℂ}

open ReciprocalSums.OnePlace in
def Down (d n:ℕ) (u:ℤ_[2]ˣ) {F:Type} [Field F]
    (η:AddChar (ZMod (2^(n+d))) F) (θ:AddChar (ZMod (2^n)) F) :=
  ∀ x:ℤ_[2], η (red (n+d) (2^d*(u.val*x)))=θ (red n x)

open ReciprocalSums.OnePlace in
/-- Simultaneous interpolation on both signs. The same coefficient
appears on both sides, also when the character does not separate the
two horizontal shifts. -/
def Compare (n d:ℕ) (u:ℤ_[2]ˣ) (ψ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic)
    (r:ℕ) [Fact r.Prime] (g:cutGroup χ) (a:ClassGroup (𝓞 W)→ℤ_[2])
    (Y Z:Disk (𝓞 W) (n+d)→Geom m) : Prop :=
  ∀(F:Type)[Field F](θ:AddChar (ZMod (2^n)) F) (η:AddChar (ZMod (2^(n+d))) F),
    Down d n u η θ →
    let e:=factor (pointTrace m r) (θ (shave n (ψ g)).toAdd)
    sum η (coord a) Z=e • sum η (coord a) Y ∧
    sum η⁻¹ (coord a) Z=e • sum η⁻¹ (coord a) Y

def Pack (n d:ℕ) (u:ℤ_[2]ˣ) (ψ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic)
    (a:ClassGroup (𝓞 W)→ℤ_[2]) (X:WithEis W p N q) (ιc:AA→+*ℂ)
    (M:Model) (V:ℂ→+Points (m:ℂ)) (c:ℂ) (D:Fibre X.S.e X.o (n+d)) : Prop :=
  let Y := read ιc M m ∘ D.genuine X.πN X.R
  ∃ C:ℕ, ∃ G:∀i:Disk (𝓞 W) (n+d), OldBasis D X.R i,
    (∀ i,plain ιc m (Y i)=V (c*eichler m N 0 (G i).z)) ∧
    ∀r:ℕ,∀[Fact r.Prime],C<r→∀g:cutGroup χ,AbsoluteFrob r g.val→
      ∃ P:Split (𝓞 W) r,
      ∃ H:Siblings D X.R a P ((2:ℤ_[2])^d*(u.val*(ψ g).toAdd)),
        let Z := H.trace Y
        (∀ i, ((G i).live P).card=r-1 ∧ plain ιc m (Z i)=
          ∑ j ∈ (G i).live P, V (c*eichler m N 0 (newZ r (G i).z j))) ∧
        Compare n d u ψ r g a Y Z

open ReciprocalSums.OnePlace in
theorem pack {u:ℤ_[2]ˣ} (ψ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic)
    (hm:m≠0) (hl:m≠1) (hχ:Cuts (-(p:ℚ)) χ) (ho:p%8=7)
    (hu:∀x:𝓞 W,IsUnit x→x=1∨x= -1)
    {hN:1<N} (hp:Param M m hN 0 V c)
    (ha:Labels (e:=X.S.e) (o:=X.o) X.R a)
    (law:∀g, Law ιc X.o X.S.e X.πN X.R a g ((2:ℤ_[2])^d*(u.val*(ψ g).toAdd)))
    (hn:0<n+d) (D:Fibre X.S.e X.o (n+d)) (hs:Safe D N M) :
    Pack n d u ψ a X ιc M V c D := by
  obtain ⟨b,hb⟩ := X.marked hu
  have hf : Fans X.πN := by
    intro r hr
    obtain ⟨h,P,hP,_⟩ := hb r hr
    exact ⟨h,P,hP⟩
  obtain ⟨C,G,hG⟩ := positive_rows D X.R hn ho X.even hf hu X.odd ιc ha (χ:=χ)
  refine ⟨C+p,G,fun i=>(G i).old hm hl ho X.even hp hs ιc,?_⟩
  intro r hr hC g hg
  have h₂ : 2<r := by omega
  obtain ⟨P⟩ := split_at X.o hχ g hg h₂ (by omega)
  obtain ⟨_,hc,hz,⟨H⟩⟩ := hG r (by omega) g _ P hg (law g)
  refine ⟨P,H,fun i=>H.geometric hm hl ho X.even hp hs ιc (allow_zero N) hc h₂ i
    (G i) (hz i).1 (hz i).2,?_⟩
  intro F hF θ η he
  have hh := H.both (read ιc M m ∘ D.genuine X.πN X.R) η
  dsimp only at hh ⊢
  have hs' : (shave n (ψ g)).toAdd=red n (ψ g).toAdd := rfl
  rw [hs',←he (ψ g).toAdd]
  exact hh

open ReciprocalSums.OnePlace in
theorem Compare.square {n d:ℕ} {u:ℤ_[2]ˣ} {ψ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {r:ℕ} [Fact r.Prime] {g:cutGroup χ} {Y Z:Disk (𝓞 W) (n+d)→Geom m}
    (hc:Compare n d u ψ r g a Y Z)
    {F:Type} [Field F] {θ:AddChar (ZMod (2^n)) F} {η:AddChar (ZMod (2^(n+d))) F}
    (h:Down d n u η θ)
    (B:(F ⊗[ℤ] Geom m)→ₗ[F](F ⊗[ℤ] Geom m)→ₗ[F]F) :
    B (sum η (coord a) Z) (sum η⁻¹ (coord a) Z)=
    (factor (pointTrace m r) (θ (shave n (ψ g)).toAdd))^2 *
      B (sum η (coord a) Y) (sum η⁻¹ (coord a) Y) := by
  obtain ⟨fwd,bwd⟩ := hc F θ η h
  rw [fwd,bwd,map_smul,map_smul B,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,sq,mul_assoc]

open ReciprocalSums.OnePlace in
theorem finite_system (ψ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic)
    (hr:Reversed ψ) (hs:Function.Surjective ψ)
    (hm:m≠0) (hl:m≠1) (hχ:Cuts (-(p:ℚ)) χ) (ho:p%8=7)
    (hu:∀x:𝓞 W,IsUnit x→x=1∨x= -1)
    {hN:1<N} (hp:Param M m hN 0 V c)
    (hsafe:∀ᶠ z:ℍ in atImInfty,Landing.chart M N z 2≠0)
    (h:Realized χ m M X ιc) :
    ∃ a:ClassGroup (𝓞 W)→ℤ_[2], Labels (e:=X.S.e) (o:=X.o) X.R a ∧
    ∃ d:ℕ, ∃ u:ℤ_[2]ˣ,
      let b := fun g => (2:ℤ_[2])^d*(u.val*(ψ g).toAdd)
      (∀g, Law ιc X.o X.S.e X.πN X.R a g (b g)) ∧
      ∃ k₀:ℕ, ∀ n:ℕ, k₀≤n → ∃ D:Fibre X.S.e X.o (n+d),
        let Y := read ιc M m ∘ D.genuine X.πN X.R
        (∀v,AbelianAt χ (Y v)) ∧ Pack n d u ψ a X ιc M V c D ∧
        ∀ (F:Type) [Field F] [CharZero F] [IsAlgClosed F] (θ:AddChar (ZMod (2^n)) F),
        θ.IsPrimitive → ∃ η:AddChar (ZMod (2^(n+d))) F, η.IsPrimitive ∧ Down d n u η θ ∧
            let v := sum η (coord a) Y
            let w := sum η⁻¹ (coord a) Y
            v≠0 ∧ w≠0 ∧ ∀g:cutGroup χ,
              onTensor F m g v=θ⁻¹ (shave n (ψ g)).toAdd • v ∧
              onTensor F m g w=θ (shave n (ψ g)).toAdd • w := by
  obtain ⟨a,ha,d,u,law,k,hk⟩ := compressed ho hχ h ψ hr hs
  obtain ⟨k',hk'⟩ := chart_safe X.o M hN hsafe
  refine ⟨a,ha,d,u,law,k+k'+1,?_⟩
  intro n hn
  obtain ⟨D,hY,hθ⟩ := hk n (by omega)
  have hD:Safe D N M := fun hi hz => hk' (by omega) hi hz
  exact ⟨D,hY,pack ψ hm hl hχ ho hu hp ha law (by omega) D hD,hθ⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
