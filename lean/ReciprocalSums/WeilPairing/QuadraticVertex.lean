import ReciprocalSums.WeilPairing.Tame
import ReciprocalSums.WeilPairing.Full
import ReciprocalSums.Frobenius.InertiaRoots
import ReciprocalSums.QuadraticOrders.Sample

/-! Every decomposition group above a prime whose arithmetic Frobenii
all lie in the same open normal subgroup lies in that subgroup. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ReciprocalSums.WeilPairing.FixedOdd
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical Topology
variable {p:ℕ} [hp:Fact p.Prime]
local notation "G" => Γ ℚ_[p]
variable {b a:GI} {Q R:Ideal ZI} {i j:AA→+*PadicAlgCl p}
variable {H:Subgroup GI} {S:Finset ℕ} {θ:H→*ReciprocalSums.OnePlace.Dyadic}
  {d h r:ℕ} {ψ:H→*ReciprocalSums.OnePlace.Digit h} {u:H}
open ReciprocalSums.Primary Ideal MulAction NumberField Filter
open ReciprocalSums.EllipticCurves.Center (cutGroup cut_open)
open scoped Pointwise

theorem closed_at_vertex [H.Normal] (oh:IsOpen (H:Set GI))
    (hf:∀x:GI,AbsoluteFrob p x→x∈H) (b:GI) (g:G) : atVertex p b g∈H:=by
  obtain ⟨Q,hQ,hc,i,E⟩:=branch (r:=p) b
  letI:=hQ
  letI:=hc
  obtain ⟨f,hf'⟩:=E.source
  let q:G→*(GI ⧸ H):=(QuotientGroup.mk' H).comp (atVertex p b).toMonoidHom
  have hq:Loc q:=by
    intro x
    exact ((atVertex p b).continuous.tendsto x).eventually (mk_near oh (atVertex p b x))
  obtain ⟨t,j,ht,h⟩:=prime_frob (p:=p) (atVertex p b).toMonoidHom
    (atVertex p b).continuous Q E.stable f hf' q hq g
  have hf₁:q f=1:=(QuotientGroup.eq_one_iff _).mpr (hf (atVertex p b f) ⟨Q,hQ,hc,hf'⟩)
  have htf:q (t*f)=1:=by
    change (QuotientGroup.mk' H) (atVertex p b (t*f))=1
    apply (QuotientGroup.eq_one_iff _).mpr
    apply hf
    refine ⟨Q,hQ,hc,?_⟩
    intro x
    change Ideal.Quotient.mk Q (atVertex p b (t*f) • x)=_
    rw [map_mul,mul_smul]
    exact (ht _).trans (hf' x)
  have ht₁:q t=1:=by simpa only [map_mul,hf₁,mul_one] using htf
  apply (QuotientGroup.eq_one_iff _).mp
  change q g=1
  rw [h,ht₁,hf₁,one_pow,one_mul]

theorem old_vertex [H.Normal] (oh:IsOpen (H:Set GI))
    (hθ:Visible H S θ) (hs:p∈S) (b:GI) (g:G) : atVertex p b g∈H:=
  closed_at_vertex oh (hθ.2.2.2.2.2 p hs).1 b g

theorem old_zero [Q.IsPrime] [CharP (ZI ⧸ Q) p]
    (ho:¬p∣2) (hr:¬p∣r) (hθ:Visible H S θ) (hψ:ReciprocalSums.RayClassGroups.Signed r u ψ)
    {g:G} (hg:InQ Q (atVertex p b g)) (h:atVertex p b g∈H) :
    θ ⟨atVertex p b g,h⟩=1 ∧ ψ ⟨atVertex p b g,h⟩=1:=by
  refine ⟨hθ.2.2.2.1 _ ⟨h,p,hp.out,ho,Q,inferInstance,inferInstance,hg⟩,
    hψ.2.2.1 _ ⟨Q,inferInstance,?_,hg⟩⟩
  rw [←Ideal.Quotient.eq_zero_iff_mem,map_natCast,CharP.cast_eq_zero_iff _ p]
  exact hr

end ReciprocalSums.WeilPairing.FixedOdd
end

/-! One actual Frobenius suffices at the moving prime because the
same rational quadratic cut is unramified there. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ReciprocalSums.WeilPairing.FixedOdd
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical Topology
variable {p:ℕ} [hp:Fact p.Prime]
local notation "G" => Γ ℚ_[p]
variable {b a:GI} {Q R:Ideal ZI} {i j:AA→+*PadicAlgCl p}
variable {H:Subgroup GI} {S:Finset ℕ} {θ:H→*ReciprocalSums.OnePlace.Dyadic}
  {d h r:ℕ} {ψ:H→*ReciprocalSums.OnePlace.Digit h} {u:H}
open ReciprocalSums.Primary Ideal MulAction NumberField Filter
open ReciprocalSums.EllipticCurves.Center (cutGroup cut_open)
open scoped Pointwise
variable {χ:Quad ℚ} {N:ℕ}

theorem cut_inertia (hχ:Cuts (-(N:ℚ)) χ)
    (ho:¬p∣2) (hd:¬p∣N) {t:GI} (ht:AtInertia p t) : t∈cutGroup χ:=by
  obtain ⟨δ,hδ⟩:=ZI_pow (p:=2) (-(N:ZI))
  rw [←ReciprocalSums.Primary.cut_base hχ hδ]
  change t • δ=δ
  exact ht.root ho hd ⟨-δ,by rw [mul_neg,←sq,hδ,neg_neg]⟩
    (by rw [hδ,smul_neg,i_nat])

theorem propagate_frob [hn:H.Normal] (hi:∀t:GI,AtInertia p t→t∈H)
    {x:H} (hx:AbsoluteFrob p x.val) (y:GI) (hy:AbsoluteFrob p y) : y∈H:=by
  obtain ⟨P,hP,hp',h₁⟩:=hx
  obtain ⟨Q,hQ,hq,h₂⟩:=hy
  obtain ⟨v,hv⟩:=ReciprocalSums.RayClassGroups.conjugate_prime (P:=P) (Q:=Q) (p:=p)
  let w:=v*x.val*v⁻¹
  have hw (z:ZI) : Ideal.Quotient.mk Q (w • z)=Ideal.Quotient.mk Q z ^p:=by
    unfold w
    rw [←hv,←map_pow,Ideal.Quotient.eq,mem_pointwise_smul_iff_inv_smul_mem,
       smul_sub,mul_smul,mul_smul,inv_smul_smul,i_pow,←Ideal.Quotient.eq,map_pow]
    exact h₁ _
  have ht:y*w⁻¹∈H:=by
    apply hi
    refine ⟨Q,hQ,hq,?_⟩
    intro z
    rw [mul_smul,h₂,←hw,smul_inv_smul]
  have hz:w∈H:=hn.conj_mem _ x.property _
  simpa only [mul_assoc,inv_mul_cancel,mul_one] using H.mul_mem ht hz

theorem moving_vertex (hχ:Cuts (-(N:ℚ)) χ)
    (ho:¬p∣2) (hd:¬p∣N) {x:cutGroup χ} (hx:AbsoluteFrob p x.val)
    (b:GI) (g:G) : atVertex p b g∈cutGroup χ:=
  closed_at_vertex (cut_open χ) (propagate_frob (fun _ ht=>cut_inertia hχ ho hd ht) hx) b g

end ReciprocalSums.WeilPairing.FixedOdd
end
