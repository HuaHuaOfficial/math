import ReciprocalSums.CMForms.CMNative

/-! Every q-new edge pulls back to a sublattice between
qH and H with a single nonzero direction.  No choice of marking, no
condition on the 2-part of N, and no use of an Artin reciprocity law. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
open AxisPair Tate Velu ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Norm
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors
variable {A:Type} [CommRing A] {r n N q k:ℕ} {F:Form r N}
  {o:Oriented A F} {π:A→+*ZMod N} {H J:AddSubgroup A}
  {ιc:AA→+*ℂ} {M:Model} {m:ℚ} {L D:PeriodPair} {T S:Tables ιc N}
  {c:ℂ} {χ:Quad ℚ}

structure Branch (q:ℕ) (H J:AddSubgroup A) : Prop where
  le : J ≤ H
  inc : ∀ x∈H,(q:A)*x∈J
  single : ∃ v∈J,(∀ x∈H,v≠(q:A)*x) ∧
    ∀ y∈J,∃ i:ℤ,∃ x∈H,y=(i:A)*v+(q:A)*x

def retake (o:Oriented A F) (L:PeriodPair) (c:ℂ) : AddSubgroup A where
  carrier := {x | o.i x/c∈L.lattice}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq,map_add,add_div]
    exact L.lattice.add_mem hx hy
  zero_mem' := by simp
  neg_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq,map_neg,neg_div]
    exact L.lattice.neg_mem hx

theorem Grid.read (t:Grid o H c L) (hc:c≠0) (x:A) :
    o.i x/c∈L.lattice ↔ x∈H := by
  rw [t _,mul_div_cancel₀ _ hc]
  exact ⟨fun ⟨y,hy,h⟩ => o.inj h ▸ hy,fun hx=>⟨x,hx,rfl⟩⟩

variable [Fact q.Prime]

theorem Grid.opening (t:Grid o H c L) (hc:c≠0)
    (C : Cover L D (ZMod q)) :
    Grid o (retake o D (q*c)) (q*c) D := by
  have hqc : (q:ℂ)*c≠0 := mul_ne_zero (by exact_mod_cast (Fact.out:q.Prime).ne_zero) hc
  intro z
  constructor
  · intro hz
    have h₀ := mult_period C hz
    rw [nsmul_eq_mul] at h₀
    obtain ⟨x,_,hx⟩ := (t _).mp h₀
    have he : (q:ℂ)*c*z=o.i x := by rw [←hx];ring
    refine ⟨x,?_,he⟩
    change o.i x/(q*c)∈D.lattice
    rwa [show o.i x/(q*c)=z from (div_eq_iff hqc).mpr (he.symm.trans (mul_comm _ _))]
  rintro ⟨x,hx,hz⟩
  change o.i x/(q*c)∈D.lattice at hx
  rwa [show o.i x/(q*c)=z from (div_eq_iff hqc).mpr (hz.symm.trans (mul_comm _ _))] at hx

theorem Grid.branch (t:Grid o H c L) (hc:c≠0) (t':Grid o J (q*c) D)
    (C : Cover L D (ZMod q)) : Branch q H J := by
  have hq : (q:ℂ)≠0 := by exact_mod_cast (Fact.out:q.Prime).ne_zero
  have hqc := mul_ne_zero hq hc
  refine ⟨?_,?_,?_⟩
  · intro x hx
    apply (t.read hc x).mp
    have hh := mult_period C ((t'.read hqc x).mpr hx)
    rw [nsmul_eq_mul,show (q:ℂ)*(o.i x/(q*c))=o.i x/c by field_simp] at hh
    exact hh
  · intro x hx
    apply (t'.read hqc _).mp
    rw [map_mul,map_natCast,show (q:ℂ)*o.i x/(q*c)=o.i x/c by field_simp]
    exact C.le ((t.read hc _).mpr hx)
  obtain ⟨v,hv,he⟩ := (t' _).mp (C.mem 1)
  refine ⟨v,hv,?_,?_⟩
  · intro x hx h
    subst v
    rw [map_mul,map_natCast,mul_assoc] at he
    exact one_ne_zero (C.sep _ ((t _).mpr ⟨x,hx,mul_left_cancel₀ hq he⟩))
  intro y hy
  let z := o.i y/(q*c)
  have hz : z∈D.lattice := (t'.read hqc y).mpr hy
  obtain ⟨i,hi⟩ := C.all z hz
  have hn := C.nrep i.val 1
  rw [nsmul_eq_mul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val] at hn
  have hd := L.lattice.sub_mem hi hn
  rw [sub_sub_sub_cancel_right] at hd
  obtain ⟨x,hx,hx'⟩ := (t _).mp hd
  refine ⟨i.val,x,hx,o.inj ?_⟩
  rw [map_add,map_mul,map_intCast,map_mul,map_natCast,←he,←hx']
  have hez : (q:ℂ)*c*z=o.i y := mul_div_cancel₀ _ hqc
  push_cast
  linear_combination -hez

theorem combine {x:ℂ} (hn:¬q∣N)
    (hqx:(q:ℂ)*x∈D.lattice) (hnx:(N:ℂ)*x∈D.lattice) : x∈D.lattice := by
  obtain ⟨a,b,he⟩ := ((Fact.out:q.Prime).coprime_iff_not_dvd.mpr hn).isCoprime
  have h := D.lattice.add_mem (D.lattice.toAddSubgroup.zsmul_mem hqx a)
    (D.lattice.toAddSubgroup.zsmul_mem hnx b)
  rw [zsmul_eq_mul,zsmul_eq_mul,←mul_assoc,←mul_assoc,←add_mul] at h
  have ht : (a:ℂ)*q+(b:ℂ)*N=1 := by exact_mod_cast he
  rwa [ht,one_mul] at h

theorem Native.extend (h:Native o π T c H) (e:Edge q T S)
    (hn:¬q∣N) (t:Grid o J (q*c) S.src) : Native o π S (q*c) J := by
  have hq : (q:ℂ)≠0 := by exact_mod_cast (Fact.out:q.Prime).ne_zero
  have hqc := mul_ne_zero hq h.nz
  have d := h.top.branch h.nz t e.cover
  refine ⟨hqc,t,?_,?_⟩
  · intro z
    constructor
    · intro hz
      obtain ⟨i,hi⟩ := S.cover.all z hz
      rw [←e.same] at hi
      obtain ⟨x,hx,hx'⟩ := (t _).mp hi
      obtain ⟨y,hy,hy'⟩ := (h.bot _).mp (T.cover.mem i)
      refine ⟨(N:A)*x+(q:A)*y,⟨?_,?_⟩,?_⟩
      · apply J.add_mem _ (d.inc _ hy.1)
        rw [←nsmul_eq_mul]
        exact J.nsmul_mem hx _
      · change π ((N:A)*x+(q:A)*y)=0
        rw [map_add,map_mul,map_natCast,ZMod.natCast_self,zero_mul,map_mul,
          show π y=0 from hy.2,mul_zero,zero_add]
      rw [map_add,map_mul,map_natCast,map_mul,map_natCast]
      linear_combination (N:ℂ)*hx' + (q:ℂ)*hy'
    rintro ⟨x,hx,hx'⟩
    apply combine (q:=q) hn
    · have hz : (q:ℂ)*z∈T.tgt.lattice :=
        (h.bot _).mpr ⟨x,⟨d.le hx.1,hx.2⟩,by rw [←hx'];ring⟩
      obtain ⟨i,hi⟩ := T.cover.all _ hz
      rw [e.same] at hi
      simpa only [sub_add_cancel] using
        S.tgt.lattice.add_mem (S.cover.le (e.cover.le hi)) (S.cover.mem i)
    · exact S.cover.le ((t _).mpr ⟨x,hx.1,by rw [←hx'];ring⟩)
  obtain ⟨k,hk,hk'⟩ := h.index
  refine ⟨q*k,Nat.mul_pos (Fact.out:q.Prime).pos hk,fun x=>?_⟩
  rw [Nat.cast_mul,mul_assoc]
  exact d.inc _ (hk' x)

theorem Native.adjacent (h:Native o π T c H) (e:Edge q T S)
    (hn:¬q∣N) : ∃ J:AddSubgroup A,Branch q H J ∧ Native o π S (q*c) J := by
  have t := h.top.opening h.nz e.cover
  exact ⟨_,h.top.branch h.nz t e.cover,h.extend e hn t⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end

/-! Conversely the submodule test suffices.  The generator
is read in the actual q-torsion plane of T.top, not introduced as a
permutation of the q+1 choices. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
open AxisPair Tate Velu ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Norm
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors
variable {A:Type} [CommRing A] {r n N q k:ℕ} {F:Form r N}
  {o:Oriented A F} {π:A→+*ZMod N} {H J:AddSubgroup A}
  {ιc:AA→+*ℂ} {M:Model} {m:ℚ} {L D:PeriodPair} {T S:Tables ιc N}
  {c:ℂ} {χ:Quad ℚ}

open ReciprocalSums.ComplexMultiplication.Analytic.Frame

theorem Grid.lattice {P:PeriodPair} (t:Grid o H c L) (s:Grid o H c P) :
    L.lattice=P.lattice := by
  ext z
  exact (t _).trans (s _).symm

theorem Grid.under (t:Grid o H c L) (hc:c≠0) (s:Grid o J c L) :
    H=J := by
  ext x
  exact (t.read hc x).symm.trans (s.read hc x)

variable [NeZero N]

theorem Native.same (h:Native o π T c H) {u:ℂ} (h':Native o π S u H) :
    js T=js S := h.pin.symm.trans h'.pin

theorem Native.same_value (h:Native o π T c H) {u:ℂ} (h':Native o π S u H)
    (M:Model) (m:ℚ) : image M m T=image M m S := by
  rw [←h.actual,←h'.actual]

variable [Fact q.Prime]

omit [NeZero N] in
theorem on_line {a b:ℂ} (B:ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L a b) {s:ℂ}
    (hs:s∉L.lattice) (hqs:(q:ℂ)*s∈L.lattice) :
    ∃l:Option (ZMod q),Lift L (neighbour L l) s := by
  have hq := (Fact.out:q.Prime).pos
  have ht : q • s∈L.lattice := by rw [nsmul_eq_mul];exact hqs
  let v : grid L := ⟨s,q,hq,ht⟩
  obtain ⟨d,hd⟩ := B.enumerate (n:=q) v ht
  have hn : d≠0 := by
    intro h
    rw [h,map_zero] at hd
    exact hs ((B.D.zero ιc B.eq v).mp hd.symm)
  obtain ⟨u,hu⟩ := direction_scale hn
  refine ⟨direction d,as_lift (B.coverRay (direction d)) u.ne_zero ?_⟩
  apply (B.D.residue ιc B.eq v (repRay L (direction d) u)).mp
  rw [table_ray,←hd]
  change B.entry q d=B.entry q (ray q (direction d) (u:ZMod q))
  apply congrArg (B.entry q)
  calc
    d = (u:ZMod q).val • ray q (direction d) 1 := hu
    _ = _ := by rw [←map_nsmul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]

omit [NeZero N] in
theorem Branch.to_grid (d:Branch q H J) (t:Grid o H c L) (hc:c≠0)
    {a b:ℂ} (B:ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L a b) :
    ∃l:Option (ZMod q),Grid o J (q*c) (neighbour L l) := by
  have hq : (q:ℂ)≠0 := Nat.cast_ne_zero.mpr (Fact.out:q.Prime).ne_zero
  have hqc := mul_ne_zero hq hc
  obtain ⟨v,hv,hv',hv''⟩ := d.single
  let s := o.i v/(q*c)
  have hvs : (q:ℂ)*c*s=o.i v := mul_div_cancel₀ _ hqc
  have hs : s∉L.lattice := by
    intro h
    obtain ⟨x,hx,he⟩ := (t _).mp h
    apply hv' x hx
    apply o.inj
    rw [map_mul,map_natCast,←hvs,←he,mul_assoc]
  have hqs : (q:ℂ)*s∈L.lattice := (t _).mpr ⟨v,d.le hv,by rw [←hvs];ring⟩
  obtain ⟨l,hl⟩ := on_line B hs hqs
  refine ⟨l,fun z => ?_⟩
  rw [hl z]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨x,hx,hx'⟩ := (t _).mp hi
    refine ⟨(i:A)*v+(q:A)*x,?_,?_⟩
    · rw [←zsmul_eq_mul]
      exact J.add_mem (J.zsmul_mem hv _) (d.inc _ hx)
    rw [map_add,map_mul,map_intCast,map_mul,map_natCast]
    linear_combination (i:ℂ)*hvs+(q:ℂ)*hx'
  rintro ⟨y,hy,hy'⟩
  obtain ⟨i,x,hx,rfl⟩ := hv'' _ hy
  rw [map_add,map_mul,map_intCast,map_mul,map_natCast] at hy'
  refine ⟨i,(t _).mpr ⟨x,hx,?_⟩⟩
  apply mul_left_cancel₀ hq
  linear_combination hy' - (i:ℂ)*hvs

omit [NeZero N] in
theorem Native.next (h:Native o π T c H) (hq:2<q) (hn:¬q∣N) (d:Branch q H J) :
    ∃ S:Tables ιc N,Nonempty (Edge q T S) ∧ Native o π S (q*c) J := by
  obtain ⟨l,ht⟩ := d.to_grid h.top h.nz T.top
  exact ⟨_,⟨edge T hq hn l⟩,h.extend (edge T hq hn l) hn ht⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end
