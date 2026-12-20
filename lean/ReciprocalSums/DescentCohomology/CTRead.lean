import ReciprocalSums.DescentCohomology.CTSeed
import ReciprocalSums.Descent.SplitPrimes.Pack

/-!
# A single finite CM disk for the residual comparison

The sample, the integer trace, the split prime, and the two signed
readings belong to the same geometric data. For any high enough
fixed conductor we use the cofinal set of large split primes available
at *that* conductor. The original geometric input and the two integral
readouts are kept as hypotheses. No unit Euler comparison is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
open Tate Velu UpperHalfPlane Return Return.Landing QSeries QSeries.Wheel
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.QuadraticOrders
open NumberField Filter QSeries.Quay ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.OnePlace IsLocalRing
open scoped Classical nonZeroDivisors TensorProduct

variable {χ:Quad ℚ} {p N n q d r k j:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime]
    {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {a:ClassGroup (𝓞 W)→ℤ_[2]} {m ε:ℚ} {M:Model}
    {V:ℂ→+Points (m:ℂ)} {c:ℂ} {ιc:AA→+*ℂ}

theorem even_point (z : Sample k ε m) :
    ∃ C₀ : ℕ, ∀ r:ℕ, ∀ [Fact r.Prime], C₀<r → ∀ g:Γ ℚ, AbsoluteFrob r g →
      (2:ℤ) ∣ pointTrace m r := by
  let P := (ReciprocalSums.DescentCohomology.Spread.signs z).symm (fun _ => 1)
  have hP : P.val ≠ 0 := by
    intro he
    have hz : P=0 := Subtype.ext he
    have hp := (ReciprocalSums.DescentCohomology.Spread.signs z).apply_symm_apply (fun _ => 1)
    change ReciprocalSums.DescentCohomology.Spread.signs z P=_ at hp
    rw [hz,map_zero] at hp
    exact zero_ne_one (congrFun hp false)
  have ht : (2:ℕ) • P.val=0 := P.property
  refine ⟨max 2 (max (modelBound m) (chainBound 0 P.val)),?_⟩
  intro r hr hC g hg
  obtain ⟨hr',hb⟩ := max_lt_iff.mp hC
  have hf := geom_fixed_of_two z.gates.1.ne' z.gates.2.1.ne P.val
    (by rw [←two_smul ℕ];exact ht) g
  obtain ⟨_,Q,hQ⟩ := prime_order z.gates.1.ne' z.gates.2.1.ne hg hf
    (n:=0) (by simpa using hP) ht hb
  have hw := hr.out.eq_two_or_odd.resolve_left hr'.ne'
  have hd : (2:ℕ)^1 ∣ r+1 := by
    change r%2=1 at hw
    rw [pow_one];omega
  simpa only [Nat.zero_add,pow_one] using (order_divides hQ hd).2

variable {O:Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (maximalIdeal O) O] {h₂ : (2:O)∈maximalIdeal O}
    {F:Type} [Field F] {π:RootRing O n→+*F} {θ:AddChar (ZMod (2^(n+1))) F}
    {η:AddChar (ZMod (2^(n+1+d))) F} {ψ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {Y Z:Disk (𝓞 W) (n+1+d)→Geom m} {u:ℤ_[2]ˣ}
    {g:cutGroup χ} {B B' U:PowerSeries O}

abbrev Pairing (F:Type) [Field F] (m:ℚ) :=
  (F ⊗[ℤ] Geom m)→ₗ[F](F ⊗[ℤ] Geom m)→ₗ[F]F

def value (η:AddChar (ZMod (2^j)) F) (a:ClassGroup (𝓞 W)→ℤ_[2])
    (f:Pairing F m) (Y:Disk (𝓞 W) j→Geom m) :=
  f (sum η (coord a) Y) (sum η⁻¹ (coord a) Y)

omit [CharZero O] in
theorem Compare.detect [Fact r.Prime] (hc:Compare (n+1) d u ψ r g a Y Z)
    (ht : j+16<2^n) (he : (2:ℤ) ∣ pointTrace m r)
    (h4 : shave 3 (ψ g)=Multiplicative.ofAdd 4)
    (hπ : Function.Injective π) (hθ : θ 1=π (character O n))
    (hd : Down d (n+1) u η θ)
    (f : Pairing F m) (hb : edgeOrder B=j) (hu : IsUnit U)
    (hY : π (specialize h₂ n B)=value η a f Y)
    (hZ : π (specialize h₂ n B')=π (specialize h₂ n U) * value η a f Z) :
    edgeOrder B'=↑(j+16:ℕ) := by
  have hn : 3≤n+1 := by
    by_contra! hh
    have he' : 2^n ≤ (2:ℕ)^2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine ReciprocalSums.DescentCohomology.Seed.detect (a:=(pointTrace m r:O)) h₂ hπ hθ hn ht h4 ?_ hu hb ?_
  · obtain ⟨x,hx⟩ := he
    rw [hx,Int.cast_mul,Int.cast_ofNat,map_mul,(residue_eq_zero_iff _).mpr h₂,zero_mul]
  rw [hZ,hY]
  have hx : π (specialize h₂ n (PowerSeries.C (pointTrace m r:O)))=(pointTrace m r:F) := by
    rw [map_intCast,map_intCast,map_intCast]
  rw [hx,mul_assoc]
  exact congrArg (π (specialize h₂ n U) * ·) (hc.square hd f)

theorem real_layer (z : Sample k ε m) (ψ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic)
    (hr:Reversed ψ) (hs:Function.Surjective ψ)
    (hχ:Cuts (-(p:ℚ)) χ) (ho:p%8=7)
    (hu:∀x:𝓞 W,IsUnit x→x=1∨x= -1)
    {hN:1<N} (hp:Param M m hN 0 V c)
    (hsafe:∀ᶠ z:ℍ in atImInfty,Landing.chart M N z 2≠0)
    (h:Realized χ m M X ιc) :
    ∃ a:ClassGroup (𝓞 W)→ℤ_[2], Labels (e:=X.S.e) (o:=X.o) X.R a ∧
    ∃ d:ℕ, ∃ u:ℤ_[2]ˣ,
      (∀g, Law ιc X.o X.S.e X.πN X.R a g ((2:ℤ_[2])^d*(u.val*(ψ g).toAdd))) ∧
      ∃ k₀:ℕ, ∀ n:ℕ, k₀≤n → ∃ D:Fibre X.S.e X.o (n+1+d),
        let Y := read ιc M m ∘ D.genuine X.πN X.R
        (∀v,AbelianAt χ (Y v)) ∧ Pack (n+1) d u ψ a X ιc M V c D ∧
        ∃ c₀:ℕ, ∀ (O:Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
          [CharZero O] [IsAdicComplete (maximalIdeal O) O] (h₂ : (2:O)∈maximalIdeal O)
          (F:Type) [Field F] [CharZero F] [IsAlgClosed F]
          (π:RootRing O n→+*F), Function.Injective π →
          ∀ θ:AddChar (ZMod (2^(n+1))) F, θ.IsPrimitive → θ 1=π (character O n) →
          ∃ η:AddChar (ZMod (2^(n+1+d))) F, η.IsPrimitive ∧ Down d (n+1) u η θ ∧
          sum η (coord a) Y≠0 ∧ sum η⁻¹ (coord a) Y≠0 ∧
          ∀r:ℕ,∀[Fact r.Prime],c₀<r→∀g:cutGroup χ,AbsoluteFrob r g.val→
          ∃ P:Split (𝓞 W) r,
          ∃ H:Siblings D X.R a P ((2:ℤ_[2])^d*(u.val*(ψ g).toAdd)),
            let Z := H.trace Y
            Compare (n+1) d u ψ r g a Y Z ∧
            ∀ (f:Pairing F m) (B B' U:PowerSeries O) (j:ℕ),
              j+16<2^n → shave 3 (ψ g)=Multiplicative.ofAdd 4 →
              edgeOrder B=j → IsUnit U →
              π (specialize h₂ n B)=value η a f Y →
              π (specialize h₂ n B')=π (specialize h₂ n U) * value η a f Z →
              edgeOrder B'=↑(j+16:ℕ) := by
  obtain ⟨a,ha,d,u,law,l,hw⟩ := finite_system ψ hr hs z.gates.1.ne' z.gates.2.1.ne
    hχ ho hu hp hsafe h
  obtain ⟨l₀,h₀⟩ := even_point z
  refine ⟨a,ha,d,u,law,l,?_⟩
  intro n hn
  obtain ⟨D,hA,hP,hT⟩ := hw (n+1) (by omega)
  obtain ⟨C,G,hG,hZ⟩ := hP
  refine ⟨D,hA,⟨C,G,hG,hZ⟩,C+l₀,?_⟩
  intro O _ _ _ _ _ h₂ F _ _ _ π hπ θ hθ hh
  obtain ⟨η,hη,hd,hf,hb,_⟩ := hT F θ hθ
  refine ⟨η,hη,hd,hf,hb,?_⟩
  intro r hr hCr g hg
  obtain ⟨P,H,_,hc⟩ := hZ r (by omega) g hg
  refine ⟨P,H,hc,?_⟩
  intro f B B' U j ht h4 hB hU hB₀ hB₁
  exact hc.detect ht (h₀ r (by omega) g.val hg) h4 hπ hh hd f hB hU hB₀ hB₁

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
end
