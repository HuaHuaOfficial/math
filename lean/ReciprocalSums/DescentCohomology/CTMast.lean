import ReciprocalSums.DescentCohomology.CTHarbour
import ReciprocalSums.Descent.LocalPlaces

/-!
# Carry the real chosen dyadic embedding through the signed probe
The chosen local embedding need not be the canonical extension of
either place. We therefore translate the genuine table by a single
cut-group element; no new elliptic point or Fourier row is selected.
-/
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

theorem choose_aligned (α₀:AA ≃ₐ[cutField χ] Ω (cutField χ))
    (hf:F₁≠F₂) (z₀:GI) :
    ∃(F H:cutField χ→+*k₂) (y:GI), F≠H ∧ Aligned α₀ F y ∧ χ z₀=χ y:=by
  obtain ⟨a,ha⟩:=align α₀ F₁
  obtain ⟨b,hb⟩:=align α₀ F₂
  by_cases hz:χ z₀=χ a
  · exact ⟨F₁,F₂,a,hf,ha,hz⟩
  have hab:=ha.sign hb hf
  refine ⟨F₂,F₁,b,hf.symm,hb,?_⟩
  rcases Int.units_eq_one_or (χ a) with e|e
  · exact ((Int.units_eq_one_or _).resolve_left (e ▸ hz)).trans
      ((Int.units_eq_one_or _).resolve_left (e ▸ hab.symm)).symm
  exact ((Int.units_eq_one_or _).resolve_right (e ▸ hz)).trans
      ((Int.units_eq_one_or _).resolve_right (e ▸ hab.symm)).symm

theorem same_local (hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ) (hz:χ b₀=χ a₀)
    (ψ:cutGroup χ→*Digit h) :
    branchMap hs b₀ ψ=branchMap hs a₀ ψ:=by
  let y:cutGroup χ:=⟨a₀⁻¹*b₀,by change χ (a₀⁻¹*b₀)=1;rw [map_mul,map_inv,hz,inv_mul_cancel]⟩
  apply MonoidHom.ext
  intro σ
  have h:(⟨_,cut_send hs b₀ σ⟩:cutGroup χ)=y⁻¹*⟨_,cut_send hs a₀ σ⟩*y:=by
    apply Subtype.ext
    change send b₀ σ=(a₀⁻¹*b₀)⁻¹*send a₀ σ*(a₀⁻¹*b₀)
    unfold send
    group
  change ψ ⟨_,cut_send hs b₀ σ⟩=ψ ⟨_,cut_send hs a₀ σ⟩
  rw [h,map_mul,map_mul,map_inv,mul_comm (ψ y)⁻¹,mul_assoc,inv_mul_cancel,mul_one]

theorem translated_bill (hz:χ b₀=χ a₀)
    {V:I h→Geom m}
    (hV:∀u:cutGroup χ,∀j,act m u.val (V j)=V (j+(ψ u).toAdd))
    (hb:Billed (m:=m) g₀ (v h) h (branchMap hs b₀ ψ) Z
      (branchAt m b₀ ∘ V) (fun j=>(c j:k₂))) :
    ∃Y:I h→Geom m,(∀u:cutGroup χ,∀j,act m u.val (Y j)=Y (j+(ψ u).toAdd)) ∧
      Billed (m:=m) g₀ (v h) h (branchMap hs a₀ ψ) Z
        (branchAt m a₀ ∘ Y) (fun j=>(c j:k₂)) ∧ (∑j,Y j)=∑j,V j:=by
  let y:cutGroup χ:=⟨a₀⁻¹*b₀,by change χ (a₀⁻¹*b₀)=1;rw [map_mul,map_inv,hz,inv_mul_cancel]⟩
  let Y:I h→Geom m:=fun j=>V (j+(ψ y).toAdd)
  have hy:branchAt m b₀ ∘ V=branchAt m a₀ ∘ Y:=by
    funext j
    change branchAt m b₀ (V j)=branchAt m a₀ (V (j+(ψ y).toAdd))
    rw [←hV]
    change _=mapGeom (Rat.castHom k₂) m (act m a₀ (act m (a₀⁻¹*b₀) (V j)))
    rw [←act_mul,mul_inv_cancel_left]
    rfl
  rw [same_local hs hz ψ,hy] at hb
  refine ⟨Y,?_,hb,Equiv.sum_comp (Equiv.addRight (ψ y).toAdd) V⟩
  intro u j
  unfold Y
  rw [hV,add_right_comm]

variable {τ:Γ ℚ} {g:Tate ((ordinary m).HSel χ)}
    {E:(((cutField χ).fixingSubgroup)→*Digit (height r))→Prop}
    {ξ:cutGroup χ→*Digit (height r)} {Y:I (height r)→Geom (m:k₂)}
    {c₁:I (height r)→O} {sm:Sample K ε m}
    {hN:1<N} {b':ℕ→ℤ} {Λ:ℂ→+Points (m:ℂ)} {shift₀:ℂ}

theorem Crew.centre_data
    (ha:χ b₀=χ a₀)
    (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hπ:Reverse X.o X.πN π₀) (hp:Param J m hN b' Λ shift₀)
    (hclean:Hilbert.ClearAt J N p) (hb:Allow N b') (hr:r.Coprime N)
    (hc:Crew sm δ θ r d X J ιc π₀ G z u D b₀ g₀ v Z τ hs g n w E ξ Y c₁ F) :
    ∃(φ:((cutField χ).fixingSubgroup)→*Digit (height r)) (V:I (height r)→Geom m),
      (∃s,Signed r s φ) ∧ E φ ∧
      (∀(t:((cutField χ).fixingSubgroup)) (t':cutGroup χ),t.val=t'.val→φ t=ξ t') ∧
      (∀t:cutGroup χ,∀j,act m t.val (V j)=V (j+(ξ t).toAdd)) ∧
      Billed (m:=m) g₀ (v (height r)) (height r) (branchMap hs a₀ ξ) Z
        (branchAt m a₀ ∘ V) (fun j=>(c₁ j:k₂)) ∧
      (∑j,V j)=(pointTrace m r-2) • oldTrace π₀ X.o X.R (read ιc J m):=by
  obtain ⟨s,φ,_,hφ,hE,hξ,P,R,L,a,_,T,_,_,_,_,hF⟩:=hc
  let V:=Integral.pile (Angle.address L a) (Angle.pay ιc J m 1 X.o π₀ R P)
  have hV:∀t:cutGroup χ,∀j,act m t.val (V j)=V (j+(ξ t).toAdd):=
    Integral.pile_equivariant (ordinary m) ξ (Angle.address L a)
      (Angle.pay ιc J m 1 X.o π₀ R P) T.bare_translated
  obtain ⟨V',hV',hb',he⟩:=translated_bill (ψ:=ξ) (v:=v) (c:=c₁) ha hV hF.1.bill
  refine ⟨φ,V',⟨s,hφ⟩,hE,hξ,hV',hb',he.trans ?_⟩
  unfold V
  rw [Integral.pile_sum,Angle.base_sum,one_smul,
    Hilbert.old_eigen X.o (hπ.marker X.S) ho hχ sm.gates.1.ne' sm.gates.2.1.ne
      hp hclean ιc hb hr,Hilbert.independent X.o π₀ R X.R]

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end
