import ReciprocalSums.PrincipalSeries.Fall
import ReciprocalSums.PrincipalSeries.Discount
import ReciprocalSums.CMForms.CMPulseCalibrate
import ReciprocalSums.CMForms.CMUnwind
import ReciprocalSums.DescentCohomology.CTFrobReduce

/-! Fixed at the *actual* dyadic prime, not just at one conjugate:
a raw fourth-and-higher root test suffices for the standard CM line.
The real sign will be removed separately by a single transfer. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
open Tate Return Return.Landing
open ReciprocalSums.Frobenius ReciprocalSums.TateModule ReciprocalSums.OnePlace ReciprocalSums.Primary ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.QuadraticOrders
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open Tate.DyadicMarker Tate.Wire ReciprocalSums.DescentCohomology.Tame
open scoped Classical nonZeroDivisors
variable {A:Type} [CommRing A] {p N n:ℕ}
    {π:A→+*ZMod N} {f:Form p N} {χ:Quad ℚ} {o:Oriented A f}

theorem orbit_one {e:A→+*ℤ_[2]} (D:Fibre e o n) :
    D.orbit ⊤ 1=std (2^(n+2)) A:=by
  ext x
  rw [Fibre.orbit,D.mem_left]
  constructor
  · rintro ⟨hx,he⟩
    simp only [Units.val_one,one_mul] at he
    let u:ℕ:=(D.r x).val
    have hd:(↑(2^(n+2):ℕ):A) ∣ x-(u:A):=by
      unfold u
      apply D.ker
      · rw [map_sub,map_natCast,ZMod.natCast_zmod_val,he,sub_self]
      · rw [map_sub,map_natCast,ZMod.natCast_zmod_val,sub_self]
    obtain ⟨y,hy⟩:=hd
    refine ⟨(u:ℤ),y,Submodule.mem_top,?_⟩
    rw [Int.cast_natCast,one_mul,←hy]
    abel
  rintro ⟨z,y,hy,rfl⟩
  refine ⟨Submodule.mem_top,?_⟩
  simp only [Units.val_one,one_mul,map_add,map_mul,map_intCast,map_natCast,
    ZMod.natCast_self,zero_mul]

variable [IsDedekindDomain A] [Ring.HasFiniteQuotients A] [CharZero A]
    [Fact p.Prime] [NeZero N] [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    [Fintype (ClassGroup A)]

theorem standard_j (o:Oriented A f) (S:DyadicAt p π) (hm:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hd:2∣N)
    (w:cutGroup χ) (hw:AtInertia 2 w.val)
    (he:red (n+2) (cyc w.val).val=1) :
    w.val (coordJ ιc o (std (2^(n+2)) A))=coordJ ιc o (std (2^(n+2)) A):=by
  obtain ⟨σ,hσ⟩:=Tate.place S o
  obtain ⟨K,hK,hc,ρ,hr⟩:=residue_two σ ιc
  obtain ⟨u,t,ht,hi⟩:=full_prime ρ w hw
  have ht' : Rotor ρ (cyc w.val) t:=by
    let Q:=RingHom.ker ρ
    have hQ:Q.IsPrime:=RingHom.ker_isPrime ρ
    have hq:CharP (ZI ⧸ Q) 2:=by
      refine ⟨fun m=>?_⟩
      rw [←map_natCast (Ideal.Quotient.mk Q),Ideal.Quotient.eq_zero_iff_mem]
      change ρ (m:ZI)=0 ↔ 2∣m
      rw [map_natCast,CharP.cast_eq_zero_iff K 2]
    refine ⟨hi,⟨Q,hQ,hq,fun x=>?_⟩,?_⟩
    · apply Ideal.Quotient.eq.mpr
      change ρ (t.val • x-x)=0
      rw [map_sub,hi,sub_self]
    rw [ht,map_mul,map_mul,map_inv,mul_comm (cyc u),mul_assoc,mul_inv_cancel,mul_one]
  obtain ⟨s,hs,hs'⟩:=rotors ρ (Fact.out:p.Prime) hm hχ
  have h1:Rotor ρ 1 (1:cutGroup χ):=by rw [←hs];exact hs' 1
  have hx:∀x:A,(↑(2^(n+2):ℕ):A)*x∈std (2^(n+2)) A:=by
    intro x
    exact ⟨0,x,Submodule.mem_top,by simp⟩
  have hk:0<(2^(n+2):ℕ):=by positivity
  apply remove_conjugate o S hm hχ ιc ht hk hx
  obtain ⟨D⟩:=fibre_exists o S.e hd n
  have hspan:OddSpan (⊤:Ideal A).toAddSubgroup:=⟨1,odd_one,fun _=>by trivial⟩
  have hH:= (Pulse.grid_cut (S:=S) ⊤ D 1).trans (orbit_one D)
  have hj:ιc (coordJ ιc o (std (2^(n+2)) A))=invJ o (std (2^(n+2)) A):=
    congrFun (Hilbert.algebraic o S hm hχ ιc hk hx) 0
  rw [←hH] at hj ⊢
  exact (Rotor.same_j_iff S o hσ hr hd hm hspan (Tate.lift (1:U n))
    (by omega:0<n+2) ht' h1 hj).mpr (by rw [he,Units.val_one,map_one])

open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary

theorem dyadic_j (o:Oriented A f) (S:DyadicAt p π) (hm:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hd:2∣N)
    {ζ:PadicAlgCl 2} (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (a:GI) {g:Γ ℚ_[2]} (hg:g∈inertia) (hf:g ζ=ζ)
    (hmem:twistedRes dyad a⁻¹ g ∈ cutGroup χ) :
    AtInertia 2 (twistedRes dyad a⁻¹ g) ∧
      twistedRes dyad a⁻¹ g (coordJ ιc o (std (2^(n+2)) A))=
        coordJ ιc o (std (2^(n+2)) A):=by
  have hI:AtInertia 2 (twistedRes dyad a⁻¹ g):=by
    change AtInertia 2 (a⁻¹*resGal (Rat.castHom ℚ_[2]) g*(a⁻¹)⁻¹)
    rw [inv_inv]
    exact local_inertia a hg
  refine ⟨hI,standard_j (n:=n) o S hm hχ ιc hd ⟨_,hmem⟩ hI ?_⟩
  change red (n+2) (cyc (atVertex 2 a⁻¹ g)).val=1
  rw [←compare_units]
  have hh:=cyclotomicCharacter.spec 2 (MulSemiringAction.toRingAut (Γ ℚ_[2]) (Ω ℚ_[2]) g)
    ζ hζ.pow_eq_one
  change g ζ=ζ^(red (n+2) (unitsG ℚ_[2] g).val).val at hh
  rw [hf] at hh
  apply ZMod.val_injective
  apply hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  have :Fact (1<(2^(n+2):ℕ)):=⟨by exact one_lt_pow₀ (by decide) (by omega)⟩
  rw [←hh,ZMod.val_one,pow_one]

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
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


open Solving
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical ReciprocalSums.DescentCohomology.Pass
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Wire
open ReciprocalSums.DescentCohomology.Braid ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.DescentCohomology.Limit ReciprocalSums.DescentCohomology.Repair ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Geometry
open ReciprocalSums.ResidualRepresentations ReciprocalSums.Primary ReciprocalSums.EllipticCurves.Tower IsLocalRing ReciprocalSums.TameSymbols
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.First
open ReciprocalSums.EllipticCurves.Tower.Binary.Port (Aligned Anchor)
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed
open ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.Inert ReciprocalSums.Shear ReciprocalSums.WeilPairing
open ReciprocalSums.DescentCohomology.Bank
open scoped ReciprocalSums.DescentCohomology.Bank
local notation "DX" => ℕ × ℕ
variable {N K p q r h n d w:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    {m δ ε:ℚ} {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {J:Model} {π₀:(𝓞 W)→+*ZMod N}
    {χ:Quad ℚ} {ιc:AA→+*ℂ} {G:Geom m→+K₂}
    {z:ClassGroup (𝓞 W)→O} {b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {P:Split (𝓞 W) r} {R':Reps (𝓞 W) N r}
    {L:(ZMod r)ˣ→*Digit h} {a:ClassGroup (𝓞 W)→I h}
    {ψ:cutGroup χ→*Digit h} {x:cutGroup χ}
    {u:Oˣ} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {D:∀n,Fibre X.S.e X.o n}  {b₀:GI} {g₀:G₂}
    {v:ℕ→Unram.L} {Z:Points (m:K₂)→+K₂}
    {F:Sheet O} {c:I h→O} {hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ}

    {ζ:A₂} {c₀:Oˣ} {α:I (n+1)→Tate.U (n+1)} {γ:I (n+1)→G₂}

open Solving
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical ReciprocalSums.DescentCohomology.Pass
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Wire

variable {sm:Sample K ε m} {τ:Γ ℚ} {g:Tate ((ordinary m).HSel χ)}
    {f:G₂} {v':ℕ→Unram.L} {s₀:ℕ} {E:(((cutField χ).fixingSubgroup)→*Digit (height r))→Prop}
    {ξ:cutGroup χ→*Digit (height r)} {Y:I (height r)→Geom (m:k₂)} {C:I (height r)→O}

variable {r₀:ℕ→ℕ} [∀i,Fact (r₀ i).Prime] {w₀:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    {E₀:∀i,(((cutField χ).fixingSubgroup)→*Digit (height (r₀ i)))→Prop}
    {η:∀i,cutGroup χ→*Digit (height (r₀ i))} {c₁:∀i,I (height (r₀ i))→O}
    {Y₀:∀i,I (height (r₀ i))→Geom (m:k₂)} {W₀:ℕ→Sheet O}
variable {P₀:I (n+1)→Tape} {j:ℕ} {π:ArithmeticFiber n}


open ReciprocalSums.DescentCohomology.Braid ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.EllipticCurves.Tower

open ReciprocalSums.DescentCohomology.Limit ReciprocalSums.DescentCohomology.Repair ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Geometry
open ReciprocalSums.ResidualRepresentations ReciprocalSums.Primary ReciprocalSums.EllipticCurves.Tower IsLocalRing ReciprocalSums.TameSymbols
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.First
open ReciprocalSums.EllipticCurves.Tower.Binary.Port (Aligned Anchor)
variable {S:Finset ℕ} {ι:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ₁:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {T:(cutField χ).fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    {φ₁:∀i,(cutField χ).fixingSubgroup→*Digit (height (r₀ i))}
    {F₁ F₂:cutField χ→+*k₂} {a₀ b₂:GI}
variable {δ₀:ℕ→cutGroup χ}

theorem Sail.stage
    (h:Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n c₀ P₀)
    (he:ReciprocalSums.RayClassGroups.Intertwines ι ρ₁)
    (ha:Aligned ι F₁ a₀) (hb:Aligned ι F₂ b₂) (hF:F₁≠F₂) (hbb:χ b₀=χ a₀)
    (hθ:Visible (cutGroup χ) S θ)
    (ht':∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→T y=θ z)
    (hr:Tendsto r₀ U₀ atTop)
    (hh:Tendsto (fun i=>height (r₀ i)) U₀ atTop)
    (hf:∀ᶠ j in U₀,AbsoluteFrob (r₀ j) (δ₀ j).val ∧
      shave 3 (θ (δ₀ j))=Multiplicative.ofAdd 4)
    (hψ:∀ᶠ i in U₀,
      (∃a:(cutField χ).fixingSubgroup,
        ExactTame (cutField χ).fixingSubgroup (r₀ i) a ∧ Signed (r₀ i) a (φ₁ i)) ∧
      ∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→φ₁ i y=η i z)
    (hdial:Dialed χ b₀ θ u c₀)
    (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ)) (Q:Lens π) (H:ℕ) {N':ℕ} (hN:0<N') :
    ∀ᶠ i in U₀,
      let b:=roll θ (r₀ i) (η i) u n
      let s:=ReciprocalSums.DescentCohomology.Radial.realGauge hs b₀ θ (r₀ i) (η i) u n
      Fact (r₀ i).Prime ∧ ¬r₀ i∣2 ∧ ¬r₀ i∣N' ∧
      (∃g t:cutGroup χ, AbsoluteFrob (r₀ i) g.val ∧ shave 3 (θ g)=Multiplicative.ofAdd 4 ∧
        AtInertia (r₀ i) t.val ∧ Signed (r₀ i) t (η i)) ∧
      Hand s ∧ b ∘ twistedRes ReciprocalSums.EllipticCurves.Tower.Binary.dyad a₀⁻¹ = s ∧
      ∀d:GI, d=a₀ ∨ d=b₂ →
        (∀g:G₂,twistedRes ReciprocalSums.EllipticCurves.Tower.Binary.dyad d⁻¹ g∈cutGroup χ) ∧
        ∃k:Address n (height (r₀ i)),ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Axis
          (b ∘ twistedRes ReciprocalSums.EllipticCurves.Tower.Binary.dyad d⁻¹) k ζ ∧ k+k=0 ∧
          Q.unbeam u H (height (r₀ i)) k= -1 := by
  have ho:∀ᶠ i in U₀,Odd (r₀ i):=by
    filter_upwards [hr.eventually (eventually_gt_atTop 2)] with i hi
    exact (Fact.out:(r₀ i).Prime).odd_of_ne_two (ne_of_gt hi)
  filter_upwards [hr.eventually (eventually_gt_atTop 2),hr.eventually (eventually_gt_atTop N'),
    hψ,hf,h.physical_axis hθ.1 hh ho hdial hζ] with i h₂ hN' hψ' hf' haxis
  obtain ⟨⟨t,hex,hη⟩,heq⟩:=hψ'
  obtain ⟨v,hv,hsig⟩:=signed_to_cut hex hη heq
  have hanti:=roll_reflects hθ hsig u n
  have hg:=roll_gauge he ha hbb hs ht' heq u n
  have hg':=cross_gauge he ha hb hF hanti hg
  refine ⟨inferInstance,Nat.not_dvd_of_pos_of_lt (by decide) h₂,
    Nat.not_dvd_of_pos_of_lt hN hN',⟨δ₀ i,v,hf'.1,hf'.2,hv,hsig⟩,haxis.toHand,hg,?_⟩
  rintro d (rfl|rfl)
  · refine ⟨return_inside he ha,halfAddress n _,?_,half_twice n _,Q.unbeam_mid u H _⟩
    exact Eq.mpr (congrArg (fun y:G₂→Address n (height (r₀ i)) =>
      Axis y (halfAddress n (height (r₀ i))) ζ) hg) haxis
  · refine ⟨return_inside he hb,halfAddress n _,?_,half_twice n _,Q.unbeam_mid u H _⟩
    exact Eq.mpr (congrArg (fun y:G₂→Address n (height (r₀ i)) =>
      Axis y (halfAddress n (height (r₀ i))) ζ) hg') (haxis.minus (half_twice n _))

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end

/-- No freestanding field specialisation is required. -/
theorem ReciprocalSums.DescentCohomology.Shore.lens_residue {R:Type} [CommRing R] [IsDomain R]
    {t:R} (ht:Prime t) :
    ∃(C:Type) (_:CommRing C) (_:IsLocalRing C) (κ:R→+*IsLocalRing.ResidueField C),
      κ t=0 := by
  let J:Ideal R:=Ideal.span {t}
  let : J.IsPrime:=Ideal.isPrime_span_singleton_of_prime ht
  refine ⟨Localization.AtPrime J, inferInstance, inferInstance,
    algebraMap R J.ResidueField, ?_⟩
  exact Ideal.algebraMap_residueField_eq_zero.mpr (Ideal.subset_span (Set.mem_singleton _))
