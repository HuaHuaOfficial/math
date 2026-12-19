import ReciprocalSums.LevelStructures.CrossKAllowance
import ReciprocalSums.Cohomology.CrossMLineage

/-! Record old and new good places on the *same* moving model. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ReciprocalSums.CrossPrime.Triad.Shore.Compare
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius Filter ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace
open ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.DescentCohomology.Shore
open ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent ReciprocalSums.TateModule ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Evaluation
open scoped Classical Topology
local notation "A₂" => PadicAlgCl 2
variable {α β:ℚ} {χ:Quad ℚ} {U:Axes (Geom α β)} {τ:Γ ℚ} {p:ℕ}
    {I H:Type} [Fintype H] {u:Ultrafilter I} {a q:I→ℕ} {J:I→Type} [∀i,AddCommGroup (J i)]
    {b:∀i,Γ ℚ→J i} {Z Z':∀i,Γ ℚ→J i→Geom α β} {ζ:A₂}
    {v:H→I→Derivative.Place χ} {x:I→Derivative.Place χ}
    {Good:∀i,(J i→Geom α β)→Prop}

theorem above {a L ℓ:ℕ} {g:Γ ℚ} (h:Auxiliary U χ τ p a L ℓ g) : a≤ℓ:=by
  have h₁:=(show a+1<2^(a+1) from Nat.lt_two_pow_self)
  have h₂:=Nat.le_of_dvd (show 0<ℓ+1 from Nat.succ_pos ℓ) h.minus
  omega

theorem step_places (S:Finset ℕ) (ha:Tendsto a (u:Filter I) atTop)
    (hp:Triad.Panel.Permit U τ p u a q b Good (Option H) (plusOne v x) Z')
    (he:∀ᶠ i in (u:Filter I),Triad.Panel.Link U (a i) (x i) (Z i) (Z' i))
    (e L₀:ℕ) :
    ∀ᶠ i in (u:Filter I),∃(B:ℕ) (Q:Ideal ZI) (_:Q.IsPrime) (_:CharP (ZI ⧸ Q) (x i).q),
      Auxiliary U χ τ p (a i) B (x i).q (x i).frob ∧ e≤a i ∧ L₀<(x i).q ∧
      (x i).q≠q i ∧ (x i).q∉allPlaces v i ∧ (x i).q∉S ∧
      (∀w:ZI,Ideal.Quotient.mk Q ((x i).frob • w)=(Ideal.Quotient.mk Q w)^(x i).q) ∧
      InQ Q ((x i).inertia⁻¹).val ∧
      allPlaces (plusOne v x) i=insert (x i).q (allPlaces v i) ∧
      (∀q'∈allPlaces v i,∃γ' t' B',Auxiliary U χ τ p t' B' q' γ' ∧ e≤t' ∧ L₀<q' ∧ q'≠q i ∧
        (∃x'∈squareList v,x' i=ReciprocalSums.EllipticCurves.TateImage.squareAt χ γ')) := by
  filter_upwards [hp.counted,hp.distinct,hp.disjoint,he,ha.eventually (eventually_ge_atTop e),
    ha.eventually (eventually_gt_atTop L₀),ha.eventually (eventually_gt_atTop (S.sup id))]
    with i hcount hneq huniq hlink hie hL hS
  obtain ⟨Q,hQ,hchar,hf,hσ,_⟩:=hlink.at_prime
  obtain ⟨B,hfresh⟩:=hcount none
  have haux:Auxiliary U χ τ p (a i) B (x i).q (x i).frob:=hfresh.toAuxiliary
  refine ⟨B,Q,hQ,hchar,haux,hie,hL.trans_le (above haux),hneq none,?_,?_,hf,hσ,?_,?_⟩
  · intro hin
    obtain ⟨j,_,hj⟩:=Finset.mem_image.mp hin
    have hbad:some j=(none:Option H):=huniq (show (plusOne v x (some j) i).q=(plusOne v x none i).q from hj)
    cases hbad
  · intro hs
    exact (not_le_of_gt (hS.trans_le (above haux))) (Finset.le_sup (f:=id) hs)
  · ext y
    simp only [allPlaces,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert]
    constructor
    · rintro ⟨(_|j),hj⟩
      · exact Or.inl hj.symm
      · exact Or.inr ⟨j,hj⟩
    · rintro (hy|⟨j,hj⟩)
      · exact ⟨none,hy.symm⟩
      · exact ⟨some j,hj⟩
  intro l hl
  obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hl
  obtain ⟨C,k⟩:=hcount (some j)
  exact ⟨(v j i).frob,a i,C,k.toAuxiliary,hie,hL.trans_le (above k.toAuxiliary),hneq (some j),
    atSquare χ (fun s=>(v j s).frob),Finset.mem_image_of_mem _ (Finset.mem_univ j),rfl⟩
end ReciprocalSums.CrossPrime.Triad.Shore.Compare
end
