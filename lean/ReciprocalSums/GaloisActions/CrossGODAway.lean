import ReciprocalSums.GaloisActions.CrossGODTwin
import ReciprocalSums.GaloisActions.CrossGCross
import ReciprocalSums.LocalConditions.Against
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ReciprocalSums.CrossPrime.Triad.Braid.OddDeck
open ReciprocalSums.Selmer (Γ Ω Quad Cuts)
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Tame ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.EllipticCurves.Horizontal Finset
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius ReciprocalSums.OnePlace Filter
open Geometry ReciprocalSums.DescentCohomology.Repair ReciprocalSums.EllipticCurves.Tower.Binary.Compass ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair ReciprocalSums.WeilPairing.Descent MulAction
open ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.TateModule
open ReciprocalSums.DescentCohomology.Braid (Motion subPlace roll)
open ReciprocalSums.DescentCohomology.Braid.OddDeck (odd_back)
open scoped Classical Topology Pointwise ReciprocalSums.EllipticCurves.Center.System
variable {χ:Quad ℚ} {α β:ℚ} {e K:ℕ} {S:Finset ℕ} {q:ℕ} [Fact q.Prime]
    {U:Axes (Geom α β)} {τ:GI}

local notation "O" => ℤ_[2]
variable {V J:Type} [Fintype J] [CommRing V] [Algebra O V]
    {X Y:GI→V→+Geom α β} {C:ℕ}

section Costs
variable {I:Type} [AddCommGroup I] [Fintype I] {b:GI→I} {Z:GI→I→Geom α β}

theorem Represents.times (h:Represents χ b e C Z X) (t:ℕ) :
    Represents χ b e C Z (t • X):=by
  intro v
  obtain ⟨f,w,hw,hf⟩:=h v
  refine ⟨fun j=>t*f j,t • w,by rw [nat_comm,hw,smul_zero],?_⟩
  intro g hg h0
  rw [Pi.smul_apply,AddMonoidHom.nsmul_apply,hf g hg h0,nsmul_sub,nsmul_sub,nat_sum]
  simp only [mul_smul]
  have ht: G5.CTSk.act (stable α β) g (t • w)=t • G5.CTSk.act (stable α β) g w := map_nsmul (G5.CTSk.actHom (stable α β) g) t w
  rw [ht]

theorem Represents.cover (h:Represents χ b e 0 Z X) (c:ℕ) :
    Represents χ b e c Z ((2:ℕ)^c • X):=by
  intro v
  obtain ⟨f,w,hw,hf⟩:=h v
  refine ⟨f,(2:ℕ)^c • w,by rw [nat_comm,hw,smul_zero],?_⟩
  intro g hg h0
  rw [Pi.smul_apply,AddMonoidHom.nsmul_apply,hf g hg h0,nsmul_sub,nsmul_sub,nat_sum]
  have hmul (j:I): (2:ℕ)^c • f j • Z g j=f j • (2:ℕ)^c • Z g j:=
    nat_comm ((2:ℕ)^c) (f j) _
  simp only [pow_zero,one_smul,hmul]
  have ht: G5.CTSk.act (stable α β) g ((2:ℕ)^c • w)=((2:ℕ)^c) • G5.CTSk.act (stable α β) g w := map_nsmul (G5.CTSk.actHom (stable α β) g) ((2:ℕ)^c) w
  rw [ht]

theorem Represents.of_row {R:Type} [CommRing R] [Algebra O R]
    (T:R→+*V) (ht:Function.Surjective T) {a:I→R} (ha:Wave e a)
    (f:R→I→ℕ) (w:R→+Geom α β) (hw:∀v,(2:ℕ)^e • w v=0)
    (h:∀g:cutGroup χ,∀v:R,X g.val (T v)=
      (∑j,f v j • Z g.val j) - (G5.CTSk.act (stable α β) g.val (w (a (b g.val)*v))-w v)):
    Represents χ (-b) e 0 Z X:=by
  apply Represents.of_lift T ht f w hw
  intro g hg h0 v
  rw [Pi.neg_apply,neg_eq_zero] at h0
  have h1:=h ⟨g,hg⟩ v
  change X g (T v)=(∑j,f v j • Z g j) - (G5.CTSk.act (stable α β) g (w (a (b g)*v))-w v) at h1
  rw [h0,ha.origin,one_mul] at h1
  simpa only [pow_zero,one_smul] using h1

end Costs

theorem reversed_split {r : ℕ} {n : ℕ} {θ : cutGroup χ →* ReciprocalSums.OnePlace.Dyadic}
    {t : cutGroup χ} {ψ : cutGroup χ →* Digit (ReciprocalSums.RayClassGroups.height r)} (u : Oˣ)
    (hθ : Visible (cutGroup χ) S θ) (hψ : Signed r t ψ)
    {a:Address n (ReciprocalSums.RayClassGroups.height r)→V} {b:GI→Address n (ReciprocalSums.RayClassGroups.height r)}
    {P Q:Address n (ReciprocalSums.RayClassGroups.height r)→Geom α β} {Z:GI→Address n (ReciprocalSums.RayClassGroups.height r)→Geom α β}
    (M:Dial J V) (ha:Wave e a)
    (sm:RadicalFrame α β) (hS:∀p∈S,p.Prime ∧ ¬p∣2)
    (hC:OddDeck.table_floor sm hS ≤ C) (d:Base α β U χ τ) (hb:Motion (cutGroup χ) b)
    (heb:b=roll θ r ψ u n) (ho:q≠2) (hn:¬q∣r) (hgood:q∉S→¬q∣Geometry.bad α β) (z:GI)
    (hx:Weave.Thread (cutGroup χ) a b e X)
    (hy:Weave.Thread (cutGroup χ) a (-b) e Y)
    (hX:TwistedDescent χ (-b) e P Q Z) (hf:Fixed χ q P) (hXZ:Represents χ (-b) e C Z X)
    {P' Q':Address n (ReciprocalSums.RayClassGroups.height r)→Geom α β} {Z':GI→Address n (ReciprocalSums.RayClassGroups.height r)→Geom α β}
    (hY:TwistedDescent χ (-b) e P' Q' Z') (hf':Fixed χ q P') (hYZ:Represents χ (-b) e C Z' Y)
    (hα:α≠0) (hm:β≠0) (hl:α≠β) :
    Split (subPlace (cutGroup χ) q z) (2^e)
      (localValue (vertex q) z (Weave.cup M hα hm hl e a b X Y)) := by
  have h2:¬q∣2:=mt (Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) Nat.prime_two).mp ho
  subst b
  let b:=roll θ r ψ u n
  have hv : q∈S→∀g,atVertex q z g∈cutGroup χ :=
    fun h=>ReciprocalSums.WeilPairing.FixedOdd.old_vertex (Center.cut_open χ) hθ h z
  apply Weave.cleared.total M hα hm hl ha hb hx hy (Center.cut_open χ) ho z
  obtain ⟨F,hF,hq,j,H⟩:=ReciprocalSums.WeilPairing.FixedOdd.branch (r:=q) z
  let L:Set (Γ ℚ_[q]):={g|InQ F (atVertex q z g)}
  have hz (g:Γ ℚ_[q]) (hg:g∈subPlace (cutGroup χ) q z) (hL:g∈L) :
      b (atVertex q z g)=0:=cold_table hθ hψ h2 hn z F u n g hg hL
  have hz' (g:Γ ℚ_[q]) (hg:g∈subPlace (cutGroup χ) q z) (hL:g∈L) :
      (-b) (atVertex q z g)=0:= by rw [Pi.neg_apply,hz _ hg hL,neg_zero]
  have H₁:=at_branch sm hS hC d (ReciprocalSums.DescentCohomology.Weave.negative hb) h2 hgood z F H hv hz' hX hf
  have H₂:=at_branch sm hS hC d (ReciprocalSums.DescentCohomology.Weave.negative hb) h2 hgood z F H hv hz' hY hf'
  exact Or.inr ⟨F,hF,hq,H.stable,on_sheet M ha hx z L hz' hz H₁ hXZ,
    on_sheet M ha hy z L hz' hz' H₂ hYZ⟩

theorem away {r ℓ : ℕ} [hr:Fact r.Prime] (old:Finset ℕ) {n : ℕ} {θ : cutGroup χ →* ReciprocalSums.OnePlace.Dyadic}
    {t : cutGroup χ} {ψ : cutGroup χ →* Digit (ReciprocalSums.RayClassGroups.height r)} (u : Oˣ)
    (hθ : Visible (cutGroup χ) S θ) (hψ : Signed r t ψ)
    {a:Address n (ReciprocalSums.RayClassGroups.height r)→V} {b:GI→Address n (ReciprocalSums.RayClassGroups.height r)}
    {P Q:Address n (ReciprocalSums.RayClassGroups.height r)→Geom α β} {Z:GI→Address n (ReciprocalSums.RayClassGroups.height r)→Geom α β}
    (M:Dial J V) (ha:Wave e a)
    (sm:RadicalFrame α β) (hS:∀p∈S,p.Prime ∧ ¬p∣2)
    (hC:OddDeck.table_floor sm hS ≤ C) (d:Base α β U χ τ) (hb:Motion (cutGroup χ) b)
    (heb:b=roll θ r ψ u n) (hgood:∀q:ℕ,∀[Fact q.Prime],q≠2→q∉S→¬q∣Geometry.bad α β)
    (hx:Weave.Thread (cutGroup χ) a b e X)
    (hy:Weave.Thread (cutGroup χ) a (-b) e Y)
    (hX:TwistedDescent χ (-b) e P Q Z) (hf:∀q:ℕ,∀[Fact q.Prime],q≠2→q≠r→q≠ℓ→q∉old→Fixed χ q P) (hXZ:Represents χ (-b) e C Z X)
    {P' Q':Address n (ReciprocalSums.RayClassGroups.height r)→Geom α β} {Z':GI→Address n (ReciprocalSums.RayClassGroups.height r)→Geom α β}
    (hY:TwistedDescent χ (-b) e P' Q' Z') (hf':∀q:ℕ,∀[Fact q.Prime],q≠2→q≠r→q≠ℓ→q∉old→Fixed χ q P') (hYZ:Represents χ (-b) e C Z' Y)
    (hα:α≠0) (hm:β≠0) (hl:α≠β) :
    ∀q:ℕ,∀[Fact q.Prime],q≠2→q≠ℓ→q∉insert r old→∀z:GI,
    Split (decomp (cutGroup χ) (site q) z) (2^e)
      (localValue (site q) z (Weave.cup M hα hm hl e a b X Y)) := by
  intro q hq ho hℓ hold z
  have hqr:q≠r:=fun h=>hold (Finset.mem_insert.mpr (Or.inl h))
  have hq':q∉old:=fun h=>hold (Finset.mem_insert.mpr (Or.inr h))
  have hnr:¬q∣r:=mt (Nat.prime_dvd_prime_iff_eq hq.out hr.out).mp hqr
  exact reversed_split u hθ hψ M ha sm hS hC d hb heb ho hnr (hgood q ho) z hx hy
    hX (hf q ho hqr hℓ hq') hXZ hY (hf' q ho hqr hℓ hq') hYZ hα hm hl

end ReciprocalSums.CrossPrime.Triad.Braid.OddDeck
end
