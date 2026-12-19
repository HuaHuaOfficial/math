import ReciprocalSums.GaloisActions.CrossGODPrice
import ReciprocalSums.GaloisActions.CrossGCrossLift
/-! Both genuine rows at the same ordinary odd branch. The high rings and
address coefficients of the two rows need not be equal. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ReciprocalSums.CrossPrime.Triad.Braid.OddDeck
open ReciprocalSums.Selmer (Γ Ω Quad Cuts)
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Tame ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.EllipticCurves.Horizontal Finset
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius ReciprocalSums.OnePlace Filter
open Geometry ReciprocalSums.DescentCohomology.Repair ReciprocalSums.EllipticCurves.Tower.Binary.Compass ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair ReciprocalSums.WeilPairing.Descent MulAction
open ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.TateModule
open ReciprocalSums.DescentCohomology.Braid (Motion subPlace roll)
open ReciprocalSums.DescentCohomology.Braid.OddDeck (odd_back)
open scoped Classical Topology Pointwise ReciprocalSums.EllipticCurves.Center.System
variable {χ:Quad ℚ} {α β:ℚ} {e K:ℕ} {S:Finset ℕ} {q:ℕ} [Fact q.Prime]
    {I:Type} [AddCommGroup I] {b:GI→I} {U:Axes (Geom α β)} {τ:GI}
    {P Q:I→Geom α β} {Z:GI→I→Geom α β}


local notation "O" => ℤ_[2]
variable {V J:Type} [Fintype J] [CommRing V] [Algebra O V]
    {a:I→V} {X Y:GI→V→+Geom α β} {C:ℕ}

theorem at_branch (sm:RadicalFrame α β) (hS:∀p∈S,p.Prime ∧ ¬p∣2)
    (hC:OddDeck.table_floor sm hS ≤ C) (d:Base α β U χ τ) (hb:Motion (cutGroup χ) b)
    (ho:¬q∣2) (hgood:q∉S→¬q∣Geometry.bad α β) (z:GI)
    (F:Ideal ZI) [F.IsPrime] [CharP (ZI ⧸ F) q] {j:AA→+*PadicAlgCl q} (H:ReciprocalSums.WeilPairing.FixedOdd.Branch q z F j)
    (hv:q∈S→∀g,atVertex q z g∈cutGroup χ)
    (hz:∀g∈subPlace (cutGroup χ) q z,InQ F (atVertex q z g)→b (atVertex q z g)=0)
    (hy:TwistedDescent χ b e P Q Z) (hfix:Fixed χ q P) :
    paid (subPlace (cutGroup χ) q z) (b ∘ atVertex q z) e
      (restrictAt (vertex q) z ((2:ℕ)^C • Z))
      {g | InQ F (atVertex q z g)}:=by
  by_cases h:q∈S
  · exact OddDeck.fixed_table sm hS hC d hb h z F H (hv h) (fun g=>hz g (hv h g)) hy hfix
  rw [restrict_times]
  apply paid.times
  apply paid.of_zero
  intro g hg hi
  funext i
  change Triad.place α β (vertex q) z (Z (atVertex q z g) i)=0
  rw [unramified sm d hb hy ho (hgood h) hfix (atVertex q z g) hg
    ⟨F,inferInstance,inferInstance,hi⟩ (hz _ hg hi),Pi.zero_apply,map_zero]

variable [Fintype I]

def Represents (χ:Quad ℚ) (b:GI→I) (e C:ℕ) (Z:GI→I→Geom α β) (X:GI→V→+Geom α β) : Prop :=
  ∀v:V,∃(f:I→ℕ) (w:Geom α β),(2:ℕ)^e • w=0 ∧ ∀g∈cutGroup χ,b g=0→
    X g v = (∑i,f i • ((2:ℕ)^C • Z g i)) - (G5.CTSk.act (stable α β) g w-w)

theorem Represents.of_lift {R:Type} [CommRing R]
    (T:R→+*V) (ht:Function.Surjective T)
    (f:R→I→ℕ) (w:R→+Geom α β) (hw:∀t,(2:ℕ)^e • w t=0)
    (h:∀g∈cutGroup χ,b g=0→∀t,X g (T t)=
      (∑j,f t j • ((2:ℕ)^C • Z g j)) - (G5.CTSk.act (stable α β) g (w t)-w t)):
    Represents χ b e C Z X:=by
  intro v
  obtain ⟨t,rfl⟩:=ht v
  exact ⟨f t,w t,hw t,fun g hg h0=>h g hg h0 t⟩

theorem Represents.mul_left (h:Represents χ b e C Z X) (u:V) :
    Represents χ b e C Z (fun g=>(X g).comp (AddMonoidHom.mulLeft u)) :=
  fun v=>h (u*v)

private theorem local_row {k : Type} [Field k] [CharZero k] {μ ν : k}
    {H : Subgroup (Γ k)} {L : Set (Γ k)} {b : Γ k → I} {Z : Γ k → I → Geom μ ν}
    (hb : ∀ g ∈ H, g ∈ L → b g = 0) (hz : paid H b e Z L)
    (f : I → ℕ) (w : Geom μ ν) (hw : (2:ℕ)^e • w = 0)
    (F : Γ k → Geom μ ν) (hF : ∀ g ∈ H, g ∈ L →
      F g = (∑ j, f j • Z g j) - (G5.CTSk.act (stable μ ν) g w - w)) :
    ∃ u : Geom μ ν, (2:ℕ)^e • u = 0 ∧ ∀ g ∈ H, g ∈ L → F g = G5.CTSk.act (stable μ ν) g u-u := by
  obtain ⟨u,hu,h⟩ := hz
  refine ⟨(∑ j, f j • u j)-w,?_,fun g hg hL => ?_⟩
  · rw [nsmul_sub,Weave.total_cost f u hu,hw,sub_self]
  have hj (j : I) : Z g j = G5.CTSk.actHom (stable μ ν) g (u j) - u j := by
    rw [h g hg hL,Braid.slip,Pi.sub_apply,Braid.dot,hb g hg hL,add_zero]
    rfl
  rw [hF g hg hL]
  change _=G5.CTSk.actHom (stable μ ν) g ((∑ j, f j • u j)-w)-((∑ j, f j • u j)-w)
  simp only [hj,nsmul_sub,sum_sub_distrib,map_sub,map_sum,map_nsmul]
  change (∑ j, f j • G5.CTSk.actHom (stable μ ν) g (u j))-(∑ j, f j • u j) - (G5.CTSk.actHom (stable μ ν) g w-w)=_
  abel

theorem on_sheet (M:Dial J V) (ha:Wave e a)
    {c:GI→I} (hx:Weave.Thread (cutGroup χ) a c e X)
    (z:GI) (L:Set (Γ ℚ_[q]))
    (hb:∀g∈subPlace (cutGroup χ) q z,g∈L→b (atVertex q z g)=0)
    (hc:∀g∈subPlace (cutGroup χ) q z,g∈L→c (atVertex q z g)=0)
    (hz:paid (subPlace (cutGroup χ) q z) (b ∘ atVertex q z) e
      (restrictAt (vertex q) z ((2:ℕ)^C • Z)) L)
    (h:Represents χ b e C Z X) :
    Weave.paid (subPlace (cutGroup χ) q z) a (c ∘ atVertex q z) e
      (Weave.restrictAt (vertex q) z X) L:=by
  let ψ:=Triad.place α β (vertex q) z
  apply Weave.basis_paid M ha (hx.at_place (vertex q) z) hc
  intro v
  obtain ⟨f,w,hw,hf⟩:=h v
  refine local_row hb hz f (ψ w) ?_ (fun g=>Weave.restrictAt (vertex q) z X g v) ?_
  · exact (map_nsmul ψ ((2:ℕ)^e) w).symm.trans ((congrArg ψ hw).trans (map_zero ψ))
  intro g hg hL
  change Triad.place α β (vertex q) z (X (atVertex q z g) v) = _
  rw [hf (atVertex q z g) hg (hb g hg hL),map_sub,map_sum,map_sub]
  simp only [map_nsmul]
  erw [Triad.place_act (vertex q) z g,restrict_times]
  rfl

theorem twin (M:Dial J V) (ha:Wave e a)
    (sm:RadicalFrame α β) (hS:∀p∈S,p.Prime ∧ ¬p∣2)
    (hC:OddDeck.table_floor sm hS ≤ C) (d:Base α β U χ τ) (hb:Motion (cutGroup χ) b)
    (ho:¬q∣2) (hgood:q∉S→¬q∣Geometry.bad α β) (z:GI)
    (hv:q∈S→∀g,atVertex q z g∈cutGroup χ)
    (hzero:∀g∈cutGroup χ,AtInertia q g→b g=0)
    (hx:Weave.Thread (cutGroup χ) a b e X)
    (hy:Weave.Thread (cutGroup χ) a (-b) e Y)
    (hX:TwistedDescent χ b e P Q Z) (hf:Fixed χ q P) (hXZ:Represents χ b e C Z X)
    {P' Q':I→Geom α β} {Z':GI→I→Geom α β}
    (hY:TwistedDescent χ b e P' Q' Z') (hf':Fixed χ q P') (hYZ:Represents χ b e C Z' Y) :
    Weave.cleared (cutGroup χ) a b e X Y q z:=by
  obtain ⟨F,hF,hq,j,H⟩:=ReciprocalSums.WeilPairing.FixedOdd.branch (r:=q) z
  let L:Set (Γ ℚ_[q]):={g|InQ F (atVertex q z g)}
  have hz (g:Γ ℚ_[q]) (hg:g∈subPlace (cutGroup χ) q z) (hL:g∈L) :
      b (atVertex q z g)=0:= hzero _ hg ⟨F,hF,hq,hL⟩
  have hn (g:Γ ℚ_[q]) (hg:g∈subPlace (cutGroup χ) q z) (hL:g∈L) :
      (-b) (atVertex q z g)=0:= by rw [Pi.neg_apply,hz _ hg hL,neg_zero]
  have H₁:=at_branch sm hS hC d hb ho hgood z F H hv hz hX hf
  have H₂:=at_branch sm hS hC d hb ho hgood z F H hv hz hY hf'
  exact Or.inr ⟨F,hF,hq,H.stable,on_sheet M ha hx z L hz hz H₁ hXZ,
    on_sheet M ha hy z L hz hn H₂ hYZ⟩

end ReciprocalSums.CrossPrime.Triad.Braid.OddDeck
end
