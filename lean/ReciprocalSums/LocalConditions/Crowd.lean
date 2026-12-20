import ReciprocalSums.PrincipalSeries.Bill
import ReciprocalSums.LocalConditions.Inertia

/-! Subtract a single representative of a large price fibre.  At the odd
places the two inertia witnesses need not be the same prime: transfer the
inertia restriction first.  Zero stays in the fibre, so no +1 loss. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius Filter
open ReciprocalSums.DescentCohomology.Pass.Lens (Address)
open ReciprocalSums.WeilPairing ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.DescentCohomology.Wire
open ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.DescentCohomology.Repair ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.DescentCohomology.Ink (I)
open scoped Classical Topology
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2
local notation "C₂" => ℂ_[2]

variable {χ:Quad ℚ} {m d:ℚ} {h e n k C C₀:ℕ} {S:Finset ℕ} {r l:ℕ} {ε:ℚ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:Anchor χ ρ) {F₁ F₂:cutField χ→+*k₂} {a₀ b₀:Γ ℚ}
    {p:ArithmeticFiber n} {Q:Lens p} {s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))}
    {a:Address n h→Q.space k} {b:Γ ℚ→Address n h}
    {P D:Address n h→Geom m} {u t:G₂→Address n h}
    (M:Dial (Q.Index k) (Q.space k))
    {γ:ZMod (2^(n+1))→G₂} {ζ:A₂} {f:G₂} {x:Unram.L}
    {Z:Points (m:C₂)→+C₂} {z:Q.space k}


open ReciprocalSums.DescentCohomology.First

section Subtract
open MulAction

lemma paid.minus_of {I K : Type} [Field K] [CharZero K] [AddCommGroup I] {m:K}
    {H:Subgroup (Γ K)} {b:Γ K→I} {X Y:Γ K→I→Geom m} {R R' T:Set (Γ K)}
    (hx:paid H b e X R) (hy:paid H b e Y R') (h₁:T⊆R) (h₂:T⊆R') :
    paid H b e (X-Y) T := by
  obtain ⟨x,hx,h₃⟩:=hx
  obtain ⟨y,hy,h₄⟩:=hy
  refine ⟨x-y,hx.sub hy,fun g hg hT=>?_⟩
  rw [Pi.sub_apply,h₃ g hg (h₁ hT),h₄ g hg (h₂ hT),slip,slip,slip,dot_sub]
  abel

theorem cleared.minus_zero {I:Type} [AddCommGroup I] {H:Subgroup GI}
    {b:GI→I} {X Y:GI→I→Geom m} {q:ℕ} [Fact q.Prime] {d:GI}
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
      (fun {g} hg=>Weave.InQ_transfer (p:=q) (Q:=Q) (Q':=Q') (hs' g) hg),hz⟩

end Subtract

theorem discount_crowd {L L' L'':ℕ}
    (hm:m≠0) (hl:m≠1)
    (D₀:Board (m:k₂) u e)
    (hD₀:UnitRow m γ ζ Z f x h u (halfAddress n h) a e D₀)
    (hv:Wave e a) (hu:Hand u)
    (Y:Fin L→Tape (m:cutField χ) (Q.raised k))
    (hi:Function.Injective Y)
    (hx:∀l,Strict (m:cutField χ) s v B F₂ (Q.raised k) e (Y l))
    (ho:∀l,∀c:Q.space k,∀p':ℕ,∀[Fact p'.Prime],p'≠2→∀z':GI,
      cleared (cutGroup χ) b e (strand A i m a (Y l) c) 0 p' z')
    (φ:Fin L→Fin L')
    (hq:∀j j',φ j=φ j'→∃v₀ w,(hx j).atSite F₁-(hx j').atSite F₁=M.source a v₀ D₀+
      point (rotor (show (m:k₂)≠0 from place_ne_zero dyad hm) (show (m:k₂)≠1 from place_ne_one dyad hl) hv hu) w)
    (hL':0<L') (hc:L''*L'≤L):
    Crowd A M hm hl i F₁ F₂ s v B a b u γ ζ f x Z e L'':=by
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
      2^(e*(2*(ν*D))+(c+C'+r*D)):=by
  have hK:K*D=(K-r)*D+r*D:=by rw [←Nat.add_mul,Nat.sub_add_cancel hr]
  have h:ν*D+(K-r)*D+(r*D-i)≤2*(ν*D):=by omega
  have hh:=Nat.mul_le_mul_left e h
  rw [Nat.mul_add] at hh
  rw [←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.add_mul,one_mul]
  omega

end ReciprocalSums.DescentCohomology.Braid
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ReciprocalSums.DescentCohomology.Pass.Lens
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal Module
open scoped Classical
variable {n K:ℕ} {p:ArithmeticFiber n} (L:Lens p)

/-- Read both widths in the same quotient. No choice of a second signal is made. -/
theorem discount_width (hp:Prime p)
    (φ:PowerSeries (Store n)→+*L.space K)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (L.raised K) g)
    (h0:∀f,φ f=0 ↔ (L.test:PowerSeries (Store n))^K∣f)
    (Z:PowerSeries (Store n))
    (hz:algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) Z≠0):
    let D:=2^n*L.test.natDegree
    let ν:=multiplicity p (algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) Z)
    K*D≤ν*D+imageRank (φ Z) ∧
    ∀r:ℕ,r≤K→(AdjoinRoot.mk (L.raised K) L.test)^r * φ Z=0→ (K-r)*D≤ν*D := by
  intro D ν
  constructor
  · have hh:=L.signal_rank hp φ hφ h0 Z hz 0
    rw [pow_zero,one_mul,←Nat.mul_assoc,mul_comm (2^n*L.test.natDegree)] at hh
    change (K-ν)*D ≤ imageRank (φ Z) at hh
    calc
      K*D ≤ (ν+(K-ν))*D := Nat.mul_le_mul_right D (by omega)
      _ ≤ ν*D+imageRank (φ Z) := by rw [Nat.add_mul];exact Nat.add_le_add (le_refl _) hh
  intro r hr he
  obtain ⟨h₁,h₂,_⟩:=fiber_arithmetic two_adic_irreducible n
  let ψ:PowerSeries (Store n)→+*ArithmeticFiber n:=algebraMap _ _
  let t:=ψ (L.test:PowerSeries (Store n))
  have ht:t≠0:=by
    intro h
    have hd:t∣p:=L.identifies.dvd
    rw [h,zero_dvd_iff] at hd
    exact hp.ne_zero hd
  rw [←hφ,←map_pow,←map_mul] at he
  have hd:=map_dvd ψ ((h0 _).mp he)
  rw [map_pow,map_mul,map_pow] at hd
  change t^K∣t^r*ψ Z at hd
  rw [show t^K=t^r*t^(K-r) by rw [←pow_add,Nat.add_sub_of_le hr]] at hd
  have hh:= (mul_dvd_mul_iff_left (pow_ne_zero _ ht)).mp hd
  have hν:K-r≤ν:=(FiniteMultiplicity.of_prime_left hp hz).le_multiplicity_of_pow_dvd
    ((L.identifies.pow_pow (n:=K-r)).symm.dvd.trans hh)
  exact Nat.mul_le_mul_right D hν

end ReciprocalSums.DescentCohomology.Pass.Lens
end
