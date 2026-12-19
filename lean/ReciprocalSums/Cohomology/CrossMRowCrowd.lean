import ReciprocalSums.Cohomology.CrossMBill
import ReciprocalSums.GaloisActions.CrossGSilk
import ReciprocalSums.LocalConditions.Crowd

/-! Use one charged fibre on the same local Kummer board to pay for a genuine family. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ReciprocalSums.CrossPrime.Triad
namespace Braid
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.Frobenius (GI AA AbsoluteFrob ZI)
open ReciprocalSums.EllipticCurves.Center (cutGroup cutField)
open ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.EllipticCurves.Tower.Binary.Port (Aligned)
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Wave Hand Dial point neutral)
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary Filter
open ReciprocalSums.DescentCohomology.Pass.Lens (Address)
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.First ReciprocalSums.OnePlace
open ReciprocalSums.DescentCohomology.Radial (phase pin_count)
open ReciprocalSums.DescentCohomology.Braid (Motion roll roll_motion roll_actual roll_quiet)
open ReciprocalSums.CrossPrime.Triad.Radial
open ReciprocalSums.CrossPrime.Triad.Duo
open scoped Classical Topology
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2
local notation "C₂" => ℂ_[2]
local notation "O" => ℤ_[2]
variable {χ:Quad ℚ} {α β d:ℚ} {h e n k C C₀:ℕ} {S:Finset ℕ} {r l:ℕ} {ε:ℚ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) {F₁ F₂:cutField χ→+*k₂} {a₀ b₀:Γ ℚ}
    {p:ArithmeticFiber n} {Q:Lens p} {s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))}
    {a:Address n h→Q.space k} {b:Γ ℚ→Address n h}
    {P D:Address n h→Geom α β} {u t:G₂→Address n h}
    (M:Dial (Q.Index k) (Q.space k))
    {γ:ZMod (2^(n+1))→G₂} {ζ:A₂} {f:G₂} {x:Unram.L}
    {Z:Points (α:C₂) (β:C₂)→+C₂} {z:Q.space k}

section Subtract
open MulAction

lemma paid.minus_of {I K : Type} [Field K] [CharZero K] [AddCommGroup I] {α β:K}
    {H:Subgroup (Γ K)} {b:Γ K→I} {X Y:Γ K→I→Geom α β} {R R' T:Set (Γ K)}
    (hx:paid H b e X R) (hy:paid H b e Y R') (h₁:T⊆R) (h₂:T⊆R') :
    paid H b e (X-Y) T := by
  obtain ⟨x,hx,h₃⟩:=hx
  obtain ⟨y,hy,h₄⟩:=hy
  refine ⟨x-y,hx.sub hy,fun g hg hT=>?_⟩
  rw [Pi.sub_apply,h₃ g hg (h₁ hT),h₄ g hg (h₂ hT),slip,slip,slip,dot_sub]
  abel

theorem cleared.minus_zero {I:Type} [AddCommGroup I] {H:Subgroup GI}
    {b:GI→I} {X Y:GI→I→Geom α β} {q:ℕ} [Fact q.Prime] {d:GI}
    (hx:cleared H b e X 0 q d) (hy:cleared H b e Y 0 q d) :
    cleared H b e (X-Y) 0 q d := by
  have hh : restrictAt (vertex q) d (X-Y)=restrictAt (vertex q) d X-restrictAt (vertex q) d Y:=by
    funext g i
    simp only [restrictAt,Pi.sub_apply,map_sub]
  unfold cleared at hx hy ⊢
  rw [hh]
  rcases hx with hx|⟨Q,hQ,hc,hs,hx,hz⟩ <;> rcases hy with hy|⟨Q',hQ',hc',hs',hy,hz'⟩
  · exact Or.inl (hx.minus_of hy (Set.Subset.refl _) (Set.Subset.refl _))
  · exact Or.inr ⟨Q',hQ',hc',hs',hx.minus_of hy (Set.subset_univ _) (Set.Subset.refl _),hz'⟩
  · exact Or.inr ⟨Q,hQ,hc,hs,hx.minus_of hy (Set.Subset.refl _) (Set.subset_univ _),hz⟩
  · exact Or.inr ⟨Q,hQ,hc,hs,hx.minus_of hy (Set.Subset.refl _)
      (fun {g} hg=>ReciprocalSums.DescentCohomology.Weave.InQ_transfer (p:=q) (Q:=Q) (Q':=Q') (hs' g) hg),hz⟩

end Subtract

theorem discount_crowd {L L' L'':ℕ}
    (hα:α≠0) (hm:β≠0) (hl:α≠β)
    (D₀:Triad.Duo.Board (α:k₂) (β:k₂) u e)
    (hD₀:UnitRow α β γ ζ Z f x h u (halfAddress n h) a e D₀)
    (hv:Wave e a) (hu:Hand u)
    (Y:Fin L→Tape (α:cutField χ) (β:cutField χ) (Q.raised k))
    (hi:Function.Injective Y)
    (hx:∀l,Strict (α:cutField χ) (β:cutField χ) s v B F₂ (Q.raised k) e (Y l))
    (ho:∀l,∀c:Q.space k,∀p':ℕ,∀[Fact p'.Prime],p'≠2→∀z':GI,
      cleared (cutGroup χ) b e (strand A i α β a (Y l) c) 0 p' z')
    (φ:Fin L→Fin L')
    (hq:∀j j',φ j=φ j'→∃v₀ w,(hx j).atSite F₁-(hx j').atSite F₁=(Triad.Duo.Dial.source M) a v₀ D₀+
      point (rotor (show (α:k₂)≠0 from ReciprocalSums.EllipticCurves.place_ne_zero dyad hα) (show (β:k₂)≠0 from ReciprocalSums.EllipticCurves.place_ne_zero dyad hm) (show (α:k₂)≠(β:k₂) from (ReciprocalSums.EllipticCurves.placeMap dyad).injective.ne hl) hv hu) w)
    (hL':0<L') (hc:L''*L'≤L):
    Crowd A M hα hm hl i F₁ F₂ s v B a b u γ ζ f x Z e L'':=by
  let : Nonempty (Fin L'):=⟨⟨0,hL'⟩⟩
  obtain ⟨q,hqf⟩:=Fintype.exists_le_card_fiber_of_mul_le_card φ
    (n:=L'') (by rw [Fintype.card_fin,Fintype.card_fin,mul_comm];exact hc)
  let U:=Finset.univ.filter fun l=>φ l=q
  have hu':Fintype.card (Fin L'')≤Fintype.card (↥U):=by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact hqf
  obtain ⟨j⟩:=Function.Embedding.nonempty_of_card_le hu'
  by_cases h0:L''=0
  · subst L''
    exact ⟨hv,hu,D₀,hD₀,0,by intro l; exact Fin.elim0 l,fun l=>Fin.elim0 l⟩
  let j₀:=j ⟨0,Nat.pos_of_ne_zero h0⟩
  refine ⟨hv,hu,D₀,hD₀,fun l=>Y (j l).val-Y j₀.val,?_,?_⟩
  · intro l l' he
    exact j.injective (Subtype.ext (hi (sub_left_inj.mp he)))
  intro l
  have hφ:φ (j l).val=φ j₀.val:=
    (Finset.mem_filter.mp (j l).property).2.trans (Finset.mem_filter.mp j₀.property).2.symm
  refine ⟨(hx _).difference (hx _),?_,?_⟩
  · have eq : ((hx (j l).val).difference (hx j₀.val)).atSite F₁=
        (hx (j l).val).atSite F₁-(hx j₀.val).atSite F₁:=by
      funext g
      apply AddMonoidHom.ext
      intro c
      apply Subtype.ext
      simp only [Pi.sub_apply,AddMonoidHom.sub_apply,Strict.atSite_apply,map_sub]; rfl
    rw [eq]
    exact hq _ _ hφ
  intro c q' hq' hn z'
  rw [strand_sub]
  exact (ho _ c q' hn z').minus_zero (ho _ c q' hn z')

theorem discount_card (e c C' ν K r D i:ℕ)
    (hr:r≤K) (hz:K*D≤ν*D+i) (hν:(K-r)*D≤ν*D) :
    (2:ℕ)^(e*(ν*D+(K-r)*D)+c) * 2^((e+1)*(r*D-i)+C') ≤
      2^(e*(2*(ν*D))+(c+C'+r*D)):=
  ReciprocalSums.DescentCohomology.Braid.discount_card e c C' ν K r D i hr hz hν
end Braid
end ReciprocalSums.CrossPrime.Triad

end
