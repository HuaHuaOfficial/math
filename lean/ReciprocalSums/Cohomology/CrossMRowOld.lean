import ReciprocalSums.Cohomology.CrossMRowGather
import ReciprocalSums.DescentConditions.CrossDWeaver
import ReciprocalSums.LocalConditions.Old

set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Weave
open ReciprocalSums.DescentCohomology.Weave (TraceAt block)
open ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace NumberField ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.TameLine
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.WeilPairing (Symbols)
open ReciprocalSums.WeilPairing.Descent (Split)
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Dial Wave)
open ReciprocalSums.EllipticCurves.Tower.Binary.Compass
open MulAction Filter IntermediateField Ideal
open scoped Classical Topology Pointwise
local notation "O" => ℤ_[2]
variable {χ:Quad ℚ} {p e:ℕ} [Fact p.Prime] {Q:Ideal ZI}
    [Q.IsPrime] [CharP (ZI ⧸ Q) p] {γ:GI}

variable {α β:ℚ} {I R J:Type} [AddCommGroup I] [CommRing R] [Algebra O R]
    [Fintype J] (M:Dial J R) (hα:α≠0) (hm:β≠0) (hl:α≠β)
    {a:I→R} {b:GI→I} {X Y:GI→R→+Geom α β}

/-- The new row has zero old Frobenius value even after reversing its
address by the *new* conjugator ξx. -/
theorem Thread.reverse_old {ξx:GI} (hξx:ξx∉cutGroup χ) (hγ:γ∉cutGroup χ)
    (ha:Wave e a) (hb:ReciprocalSums.DescentCohomology.Braid.Motion (cutGroup χ) b)
    (hy:Thread (cutGroup χ) a b e Y) (hφ:b (γ^2)=0)
    (hfy:∀P:Geom α β,(2:ℕ)^e • P=0→G5.CTSk.act (stable α β) (γ^2) P=P)
    (hy₀:∀v,Y (γ^2) v=0) (v w:R) :
    shiftBy v (against ξx Y) (γ^2) w=0 := by
  let u:=ξx*γ⁻¹
  have hu:u∈cutGroup χ:=by
    have ea:χ ξx= -1:=(Int.units_eq_one_or (χ ξx)).resolve_left hξx
    have eg:χ γ= -1:=(Int.units_eq_one_or (χ γ)).resolve_left hγ
    change χ (ξx*γ⁻¹)=1
    rw [map_mul,map_inv,ea,eg]
    decide
  have hi:=(cutGroup χ).inv_mem hu
  have hγ₂:γ^2∈cutGroup χ:=(ReciprocalSums.EllipticCurves.TateImage.squareAt χ γ).property
  have he:Y (γ^2*u⁻¹)=Y u⁻¹:=by
    apply AddMonoidHom.ext
    intro t
    rw [hy.at_zero ha hb hγ₂ hi hφ,hy₀,zero_add,hfy _ (hy.apt _ hi _)]
  rw [shiftBy_at,against_at,show ξx*γ^2*ξx⁻¹=u*(γ^2*u⁻¹) by unfold u;rw [pow_two];group,
    hy.law _ hu _ ((cutGroup χ).mul_mem hγ₂ hi),he,←hy.law _ hu _ hi,mul_inv_cancel,
    hy.identity ha hb,G5.CTSk.act_zero]

/-- Two transverse rows are allowed. Their arithmetic Frobenius values
must vanish but nothing is required about their inertia values. -/
theorem orthogonal_old (ht:TraceAt p Q χ γ) (ho:¬p∣2)
    (ha:Wave e a) (hb:ReciprocalSums.DescentCohomology.Braid.Motion (cutGroup χ) b)
    (hx:Thread (cutGroup χ) a b e X) (hy:Thread (cutGroup χ) a (-b) e Y)
    (hφ:b (γ^2)=0) (hquiet:∀g,InQ Q g→b g=0)
    (hfy:∀P:Geom α β,(2:ℕ)^e • P=0→G5.CTSk.act (stable α β) (γ^2) P=P)
    (hfix:∀g,InQ Q g→∀P:Geom α β,(2:ℕ)^e • P=0→G5.CTSk.act (stable α β) g P=P)
    (hx₀:∀v,X (γ^2) v=0) (hy₀:∀v,Y (γ^2) v=0) (z:GI) :
    Split (decomp (cutGroup χ) (site p) z) (2^e)
      (localValue (site p) z (cup M hα hm hl e a b ((2:ℕ) • X) Y)) := by
  have hγ₂:γ^2∈cutGroup χ:=(ReciprocalSums.EllipticCurves.TateImage.squareAt χ γ).property
  have hz (g:GI) (hg:g∈block Q χ) : b g=0:=by
    obtain ⟨t,hi,he⟩:=ht.hit hb.near
      (fun u hu=>by rw [hb.plus _ hu.2 _ hγ₂,hφ,add_zero]) hg
    exact he.symm.trans (hquiet _ hi)
  have hr (g:GI) (hg:g∈block Q χ) (P:Geom α β) (hP:(2:ℕ)^e • P=0) :
      G5.CTSk.act (stable α β) g P=P := by
    obtain ⟨t,hi,he⟩:=ht.hit (Bank.loc_act P)
      (fun u _=>by
        change G5.CTSk.act (stable α β) (u * γ^2) P = G5.CTSk.act (stable α β) u P
        rw [G5.CTSk.act_mul,hfy _ hP]) hg
    exact he.symm.trans (hfix _ hi _ hP)
  have hs (g:GI) (hg:g∈block Q χ) {t:I} (ht:t=0)
      {Z:R→+Geom α β} (hc:∀v,(2:ℕ)^e • Z v=0) : step α β (a t) g Z=Z:=by
    apply AddMonoidHom.ext
    intro v
    rw [step_at,ht,ha.origin,one_mul,hr g hg _ (hc _)]
  let c:=cup M hα hm hl e a b X Y
  have he (g:GI) (hg:g∈block Q χ) (x:GI) (hx':x∈cutGroup χ) :
      c g x=line M hα hm hl e (X g) (Y x):=by
    unfold c cup
    rw [hs g hg (neg_eq_zero.mpr (hz _ hg)) (hy.apt _ hx')]
  have hc:=cycle M hα hm hl ha hb hx hy
  have h0:Split (block Q χ) (2^e) (fun g x=>c g x^2):=by
    apply ht.split_square (c:=c) ho hc
    · intro g hg x hxx y hyy
      rw [he _ hg _ ((cutGroup χ).mul_mem hxx.2 hyy.2),he _ hg _ hxx.2,he _ hg _ hyy.2,
        hy.law _ hxx.2 _ hyy.2,Pi.neg_apply,hs x hxx (neg_eq_zero.mpr (hz _ hxx)) (hy.apt _ hyy.2)]
      exact line_right M hα hm hl (hx.apt _ hg.2) (hy.apt _ hxx.2) (hy.apt _ hyy.2)
    · intro g hg x hxx y hyy
      rw [he _ ((block Q χ).mul_mem hxx hyy) _ hg.2,he _ hxx _ hg.2,he _ hyy _ hg.2,
        hx.law _ hxx.2 _ hyy.2,hs x hxx (hz _ hxx) (hx.apt _ hyy.2)]
      exact line_left M hα hm hl (hx.apt _ hxx.2) (hx.apt _ hyy.2) (hy.apt _ hg.2)
    · intro g hg
      have hγ':γ^2∈block Q χ:=⟨(stabilizer GI Q).pow_mem
        (ReciprocalSums.DescentCohomology.Weave.Previous.stable_frob (p:=p) Q ht.res) 2,hγ₂⟩
      rw [he _ hg _ hγ₂,he _ hγ' _ hg.2]
      unfold line
      constructor
      · exact Finset.prod_eq_one fun j _=>by rw [hy₀,pairing,Symbols.at_null]; rfl
      exact Finset.prod_eq_one fun j _=>by
        rw [hx₀,pairing_flip,pairing,Symbols.at_null]
        exact inv_one
  refine ReciprocalSums.DescentCohomology.Weave.Previous.all_places (p:=p) Q (cycle M hα hm hl ha hb (hx.multiplied 2) hy)
    (ReciprocalSums.DescentCohomology.Weave.Previous.stable_frob (p:=p) Q ht.res) ht.outside ?_ z
  obtain ⟨d,hd,hv⟩:=h0
  exact ⟨d,hd,fun g hg=>⟨(hv g hg).1,fun x hxx=>
    (cup_nsmul M hα hm hl hx hy hg.2 hxx.2 2).trans ((hv _ hg).2 x hxx)⟩⟩

end ReciprocalSums.CrossPrime.Triad.Weave
end
