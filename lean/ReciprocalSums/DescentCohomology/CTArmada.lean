import ReciprocalSums.DescentCohomology.CTMast

/-! Fixed sign and centre through a cofinal moving sequence.
The filled-in values away from the filter do not enter any conclusion.
The order killing a putative torsion point is chosen before the prime;
neither a uniform local division hypothesis nor an ordinary order is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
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

open ReciprocalSums.EllipticCurves.Tower.Binary.Port (align Aligned)
variable {F₁ F₂:cutField χ→+*k₂} {α₀:AA ≃ₐ[cutField χ] Ω (cutField χ)} {a₀:GI}

variable {τ:Γ ℚ} {g:Tate ((ordinary m).HSel χ)}
    {E:(((cutField χ).fixingSubgroup)→*Digit (height r))→Prop}
    {ξ:cutGroup χ→*Digit (height r)} {Y:I (height r)→Geom (m:k₂)}
    {c₁:I (height r)→O} {sm:Sample K ε m}
    {hN:1<N} {b':ℕ→ℤ} {Λ:ℂ→+Points (m:ℂ)} {shift₀:ℂ}


variable {r₀:ℕ→ℕ} [∀i,Fact (r₀ i).Prime] {w₀:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    {E₀:∀i,(((cutField χ).fixingSubgroup)→*Digit (height (r₀ i)))→Prop}
    {η:∀i,cutGroup χ→*Digit (height (r₀ i))} {c₀:∀i,I (height (r₀ i))→O}
    {Y₀:∀i,I (height (r₀ i))→Geom (m:k₂)} {W₀:ℕ→Sheet O}

open IntermediateField in
theorem reverse_place {x:GI} (hx:χ x≠1) (F:cutField χ→+*k₂) :
    ∃F':cutField χ→+*k₂,F≠F':=by
  let j:cutField χ→+*cutField χ:={
    toFun:=fun y=>⟨x y.val,by
      apply (mem_fixedField_iff _ _).mpr
      intro w hw
      have hw':χ w=1:=hw
      have hw'':x⁻¹*w*x∈cutGroup χ:=by
        change χ (x⁻¹*w*x)=1
        rw [map_mul,map_mul,map_inv,hw',mul_one,inv_mul_cancel]
      have e:=(mem_fixedField_iff _ _).mp y.property _ hw''
      have f:=congrArg x e
      rw [←AlgEquiv.mul_apply x (x⁻¹*w*x),←mul_assoc,←mul_assoc,mul_inv_cancel,one_mul,
        AlgEquiv.mul_apply] at f
      exact f⟩
    map_zero':=Subtype.ext (map_zero x)
    map_one':=Subtype.ext (map_one x)
    map_add':=fun y z=>Subtype.ext (map_add x y.val z.val)
    map_mul':=fun y z=>Subtype.ext (map_mul x y.val z.val)}
  refine ⟨F.comp j,?_⟩
  intro he
  apply hx
  change x∈cutGroup χ
  rw [←cut_fixing]
  refine (mem_fixingSubgroup_iff _ _).mpr fun y hy=>?_
  let z:cutField χ:=⟨y,hy⟩
  have h:j z=z:=F.injective (congrArg (fun g:cutField χ→+*k₂=>g z) he.symm)
  exact congrArg Subtype.val h

def Returns (m:ℚ) (hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ) (a₀:GI) (g₀:G₂)
    (v:ℕ→Unram.L) (Z:Points (m:K₂)→+K₂) (r:ℕ) [Fact r.Prime]
    (E:(((cutField χ).fixingSubgroup)→*Digit (height r))→Prop)
    (ξ:cutGroup χ→*Digit (height r)) (c:I (height r)→O) (Q:Points m)
    (φ:((cutField χ).fixingSubgroup)→*Digit (height r)) (V:I (height r)→Geom m) : Prop :=
  (∃s,Signed r s φ) ∧ E φ ∧
  (∀(t:((cutField χ).fixingSubgroup)) (t':cutGroup χ),t.val=t'.val→φ t=ξ t') ∧
  (∀t:cutGroup χ,∀j,act m t.val (V j)=V (j+(ξ t).toAdd)) ∧
  Billed (m:=m) g₀ (v (height r)) (height r) (branchMap hs a₀ ξ) Z
    (branchAt m a₀ ∘ V) (fun j=>(c j:k₂)) ∧
  (∑j,V j)=(pointTrace m r-2) • ReciprocalSums.Selmer.base m Q

theorem Crew.together {Q:Points m}
    (ha:χ b₀=χ a₀)
    (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hπ:Reverse X.o X.πN π₀) (hp:Param J m hN b' Λ shift₀)
    (hclean:Hilbert.ClearAt J N p) (hb:Allow N b') (hr:Tendsto r₀ U₀ atTop)
    (hQ:ReciprocalSums.Selmer.base m Q=oldTrace π₀ X.o X.R (read ιc J m))
    (hc:∀ᶠ i in U₀,Crew sm δ θ (r₀ i) d X J ιc π₀ G z u D b₀ g₀ v Z τ hs g n (w₀ i)
      (E₀ i) (η i) (Y₀ i) (c₀ i) (W₀ i)) :
    ∃(φ:∀i,((cutField χ).fixingSubgroup)→*Digit (height (r₀ i)))
      (V:∀i,I (height (r₀ i))→Geom m),
      ∀ᶠ i in U₀,Returns m hs a₀ g₀ v Z (r₀ i) (E₀ i) (η i) (c₀ i) Q (φ i) (V i):=by
  let P:=fun i=>Returns m hs a₀ g₀ v Z (r₀ i) (E₀ i) (η i) (c₀ i) Q
  have hh:∀ᶠ i in U₀,∃φ V,P i φ V:=by
    filter_upwards [hc,hr.eventually (eventually_gt_atTop N)] with i hi hi'
    have hcop:(r₀ i).Coprime N:=(Fact.out:Nat.Prime (r₀ i)).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (NeZero.pos N) hi')
    obtain ⟨φ,V,hφ,hE,hη,hV,hb',ht⟩:=Crew.centre_data ha ho hχ hπ hp hclean hb hcop hi
    rw [←hQ] at ht
    exact ⟨φ,V,hφ,hE,hη,hV,hb',ht⟩
  have hh' (i:ℕ):∃φ V,(∃φ V,P i φ V)→P i φ V:=by
    by_cases h:∃φ V,P i φ V
    · obtain ⟨φ,V,h'⟩:=h
      exact ⟨φ,V,fun _=>h'⟩
    exact ⟨1,0,fun x=>False.elim (h x)⟩
  choose φ V h using hh'
  exact ⟨φ,V,hh.mono h⟩

theorem Returns.killed {Q:Points m}
    {φ:∀i,((cutField χ).fixingSubgroup)→*Digit (height (r₀ i))}
    {V:∀i,I (height (r₀ i))→Geom m}
    (hv:∀ᶠ i in U₀,Returns m hs a₀ g₀ v Z (r₀ i) (E₀ i) (η i) (c₀ i) Q (φ i) (V i))
    (ht:IsOfFinAddOrder Q) :
    ∃a w:ℕ,Odd a ∧ ∀ᶠ i in U₀,a • ((2:ℕ)^w • ∑j,V i j)=0:=by
  obtain ⟨k,hk,hq⟩:=isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
  obtain ⟨w,a,ha,rfl⟩:=Nat.exists_eq_two_pow_mul_odd hk.ne'
  let j:Points m→+Geom m:=ReciprocalSums.Selmer.pointHom (ReciprocalSums.Selmer.ι ℚ) rfl
  have hx:(2^w*a:ℕ) • ReciprocalSums.Selmer.base m Q=0:=by
    change (2^w*a:ℕ) • j Q=0
    rw [←map_nsmul,hq,map_zero]
  refine ⟨a,w,ha,?_⟩
  filter_upwards [hv] with i hi
  rw [hi.2.2.2.2.2,←mul_smul,Nat.mul_comm a,smul_comm (2^w*a:ℕ),hx,smul_zero]

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end
