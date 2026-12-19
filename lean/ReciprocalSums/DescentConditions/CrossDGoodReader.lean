import ReciprocalSums.DescentConditions.CrossDAtPlace

/-! A rank-one readout for the exact good Euler factor. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ReciprocalSums.CrossPrime.Triad.FixedOdd
open ReciprocalSums.EllipticCurves ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.Selmer (Γ Ω ι)
open ReciprocalSums.EllipticCurves.Tower OddBound ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.OnePlace Filter MulAction
open ReciprocalSums.WeilPairing.FixedOdd (Chosen Branch skewImage skewImage_mem multiplicative_factor additive_factor pre_apply good_factor)
open scoped Classical Topology Pointwise

open ReciprocalSums.WeilPairing.FixedOdd (small_off rotation rotation_retain angle_probe discriminant_depth)
local notation "O" => ℤ_[2]
section
variable {K:Type} [Field K] [CharZero K] {α β:K}
variable (U:Axes (Geom α β))
theorem rotation_separates {f:Γ K} {c:ℕ} {r s:O}
    (hd:digits c (rotation (rho U f) r s)≠0)
    {e:ℕ} (x:Vect α β e) (h:probe U e r s x=0)
    (h':probe U e r s (vectors α β e f x)=0) : (2:ℕ)^c • x=0:=by
  obtain ⟨a,b,rfl⟩:=stage_onto U e x
  rw [probe_stage] at h
  rw [stage_act,probe_stage] at h'
  obtain ⟨ha,hb⟩:=rotation_retain (rho U f) e r s a b h h'
  obtain ⟨u,hu⟩:=small_off hd
  rw [←stage_mul,←stage_zero U e,stage_iff,Nat.cast_pow,Nat.cast_ofNat,hu]
  constructor
  · rw [mul_comm _ u,mul_assoc,map_mul,ha,mul_zero,map_zero]
  rw [mul_comm _ u,mul_assoc,map_mul,hb,mul_zero,map_zero]

end

variable {p e:ℕ} [hp:Fact p.Prime] {α β:ℚ}
variable {b:GI} {Q:Ideal ZI} [hQ:Q.IsPrime] [hC:CharP (ZI ⧸ Q) p] {f t:Γ ℚ_[p]}
include hQ hC in
theorem good_probe (s:RadicalFrame α β) (h₂:2<p) (ho:¬p∣Geometry.bad α β)
    (hf:Chosen p b Q f) (ht:InQ Q (atVertex p b t))
    {c:ℕ} (hc:ReciprocalSums.TateModule.digits c ((p:O)*((Series.pointTrace (E α β) p:O)^2-4*(p:O)))≠0)
    (U:Axes (Geom (α:ℚ_[p]) (β:ℚ_[p]))) :
    ∃r u:O,digits c (rotation (rho U f) r u)≠0:=by
  obtain ⟨hα,hm,hl⟩:=sample_at (p:=p) s
  have hd:=(both_det U hα hm hl h₂.ne' hf ht).1
  apply angle_probe _ hc hd
  have hx:=exact_local s b f ⟨Q,hQ,hC,hf⟩ h₂ ho (stage U c 1 0)
  have he:=congrArg (probe U c 1 0) hx
  rw [map_add,map_sub,map_zsmul,map_nsmul,map_zero] at he
  simp only [stage_act,probe_stage,mul_one,mul_zero,zero_mul,one_mul,
    add_zero,map_one,zsmul_eq_mul,nsmul_eq_mul] at he
  exact he

theorem probe_test (U:Axes (Geom (α:ℚ_[p]) (β:ℚ_[p]))) (ho:Odd p)
    {c:ℕ} {r u:O} (hc:digits c (rotation (rho U f) r u)≠0)
    {B:Type} [CommRing B] {w:B} (v:B→+Vect (α:ℚ_[p]) (β:ℚ_[p]) e)
    (hs:∀x,vectors (α:ℚ_[p]) (β:ℚ_[p]) e f (v (w*x))=p • v x)
    (h:∀x,probe U e r u (v x)=0) : (2:ℕ)^c • v=0:=by
  apply AddMonoidHom.ext
  intro x
  have hv:(2:ℕ)^c • v (w*x)=0:=by
    apply rotation_separates U hc _ (h _)
    rw [hs,map_nsmul,h,smul_zero]
  have hh:p • ((2:ℕ)^c • v x)=0:=by rw [smul_comm,←hs,←map_nsmul,hv,map_zero]
  have hk:(2:ℕ)^e • ((2:ℕ)^c • v x)=0:=Subtype.ext ((2:ℕ)^c • v x).property
  have hd:=Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hh)
    (addOrderOf_dvd_of_nsmul_eq_zero hk)
  rw [((Nat.coprime_two_right.mpr ho).pow_right e).gcd_eq_one] at hd
  rw [AddMonoidHom.nsmul_apply,AddMonoidHom.zero_apply]
  simpa only [one_smul] using (addOrderOf_dvd_iff_nsmul_eq_zero.mp hd)


variable {B:Type} [CommRing B]
variable {R:Γ ℚ_[p]→*AddMonoid.End (B→+Vect (α:ℚ_[p]) (β:ℚ_[p]) e)}
include hQ hC in
theorem good_reader (s:RadicalFrame α β) (h₂:2<p) (ho:¬p∣Geometry.bad α β)
    (hf:Chosen p b Q f) (ht:InQ Q (atVertex p b t))
    {c:ℕ} (hc:ReciprocalSums.TateModule.digits c ((p:O)*((Series.pointTrace (E α β) p:O)^2-4*(p:O)))≠0)
    (U:Axes (Geom (α:ℚ_[p]) (β:ℚ_[p]))) (w:B)
    (ha:∀v y,R f v y=vectors _ _ e f (v (w*y)))
    (hi:∀v y,R t v y=vectors _ _ e t (v y)) :
    Nonempty (Reader R f t c (Pulse.goodEuler α β p w)):=by
  obtain ⟨r,u,hc'⟩:=good_probe s h₂ ho hf ht hc U
  have hT (v:B→+Vect (α:ℚ_[p]) (β:ℚ_[p]) e):R t v=v:=by
    apply AddMonoidHom.ext
    intro y
    rw [hi]
    exact exact_inertia s b t ⟨Q,hQ,hC,ht⟩ h₂ ho _
  have he (x:Vect (α:ℚ_[p]) (β:ℚ_[p]) e):(2:ℕ)^e • x=0:=Subtype.ext x.property
  have hodd:=hp.out.odd_of_ne_two h₂.ne'
  refine ⟨⟨probe U e r u,?_,?_⟩⟩
  · intro v hv x
    have h₀:=good_factor hodd he ha hT (exact_local s b f ⟨Q,hQ,hC,hf⟩ h₂ ho) hv
    have hx:v (Pulse.goodEuler α β p w*x)=0:=DFunLike.congr_fun h₀ x
    rw [hx,map_zero]
  intro v hv hzero
  obtain ⟨u',hu⟩:=(skewImage_mem R t).mp hv
  rw [hT,sub_self,eq_comm,sub_eq_zero] at hu
  have hs (x:B):vectors (α:ℚ_[p]) (β:ℚ_[p]) e f (v (w*x))=p • v x:=by
    rw [←ha v x,hu,AddMonoidHom.nsmul_apply]
  rw [probe_test U hodd hc' v hs hzero]
  exact (skewImage R t).zero_mem

theorem good_all (s:RadicalFrame α β) (h₂:2<p) (hd:¬p∣Geometry.bad α β) :
    Readable α β p:=by
  obtain ⟨hα,hm,hl⟩:=sample_at (p:=p) s
  obtain ⟨c,hc⟩:=discriminant_depth hp.out h₂.ne' (Series.pointTrace (E α β) p)
  obtain ⟨U⟩:=bare_axes hα hm hl
  refine ⟨c,?_⟩
  intro b Q hQ hc' i f t y e B rB R H hf ht _ _ w hF hi
  rw [Pulse.localEuler,if_neg hd]
  exact good_reader s h₂ hd hf ht hc U w hF hi

end ReciprocalSums.CrossPrime.Triad.FixedOdd
end
