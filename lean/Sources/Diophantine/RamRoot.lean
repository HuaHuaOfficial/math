import DotsRamConjugate

/-! The edge immediately before the horizontal base is the reverse
dyadic edge, not the first genuine vertical edge. -/
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate.DyadicMarker
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open AstraQuadraticOrder Ideal IsUltrametricDist
local notation "K₂" => ℂ_[2]
variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Fintype (ClassGroup A)] {p N : ℕ} {π : A →+* ZMod N} {f : Form p N}
    (S : DyadicAt p π) (o : Oriented A f)
    [Ring.HasFiniteQuotients A] [Fact p.Prime]
    {L : AddSubgroup A}


omit [IsDedekindDomain A] [CharZero A] [Fintype (ClassGroup A)] [Ring.HasFiniteQuotients A] in
private theorem half_odd (h:OddSpan L) (z:A) (hz:2*z∈L) : z∈L := by
  obtain ⟨_,⟨k,rfl⟩,ht⟩ := h
  have hv := L.sub_mem (ht z) (L.nsmul_mem hz k)
  rw [nsmul_eq_mul] at hv
  convert hv using 1
  push_cast;ring

theorem previous (hd:2∣N) (hm:p%8=7) (h:OddSpan L) {k:ℕ} {y:A}
    (he:dyadic (1-S.ω)^(k+1)=span {y}) (hz:o.i y ≠ 0)
    (hr:∀x:A,y*x∈L ↔ x∈L) :
    Dcut o L (Right o S.e) k*(o.i y)^12 = 4096*Dcut o L (Left S.e) 1 := by
  have hi : span {(2:A)} * dyadic (1-S.ω)^k = span {y} * dyadic S.ω := by
    rw [←he,←dyadic_mul (omega_even hm S.root S.half),pow_succ]
    ac_rfl
  have hl (a:A) : a∈cut L (Left S.e) 1 ↔ a∈L ∧ a∈dyadic S.ω := by
    have h₀ := S.place 1
    rw [pow_one] at h₀
    rw [h₀]
    rfl
  have ha : scale 2 ((cut L (Right o S.e) k).map o.i.toAddMonoidHom) =
      scale (o.i y) ((cut L (Left S.e) 1).map o.i.toAddMonoidHom) := by
    ext z
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      obtain ⟨hL,hx⟩ := (right_mem S o (L:=L) hd hm k x).mp hx
      have hv : 2*x∈span {y} * dyadic S.ω := by
        rw [←hi]
        exact mem_span_singleton_mul.mpr ⟨x,hx,rfl⟩
      obtain ⟨w,hw,hq⟩ := mem_span_singleton_mul.mp hv
      refine ⟨_,⟨w,(hl _).mpr ⟨(hr w).mp ?_,hw⟩,rfl⟩,?_⟩
      · rw [hq,two_mul];exact L.add_mem hL hL
      change o.i y*o.i w=2*o.i x
      rw [←map_mul,hq,map_mul,map_ofNat]
    rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    obtain ⟨hL,hx⟩ := (hl x).mp hx
    have hv : y*x∈span {(2:A)} * dyadic (1-S.ω)^k := by
      rw [hi]
      exact mem_span_singleton_mul.mpr ⟨x,hx,rfl⟩
    obtain ⟨w,hw,hq⟩ := mem_span_singleton_mul.mp hv
    refine ⟨_,⟨w,(right_mem S o (L:=L) hd hm k w).mpr ⟨half_odd h w ?_,hw⟩,rfl⟩,?_⟩
    · rw [hq]; exact (hr x).mpr hL
    change 2*o.i w=o.i y*o.i x
    rw [←map_mul,←hq,map_mul,map_ofNat]
  have hy := Delta_homogeneous _ hz ((cut L (Left S.e) 1).map o.i.toAddMonoidHom)
  have h₂ := Delta_homogeneous 2 (by norm_num) ((cut L (Right o S.e) k).map o.i.toAddMonoidHom)
  rw [ha] at h₂
  unfold Dcut
  rw [←h₂,←hy]
  ring

theorem follow {x:ℕ→K₂} {c:ℤ→K₂} (hc:Wire.Centre c)
    (hz:c 0=(x 0)⁻¹) (hs:∀i, x (i+1)^2=x i*((x i+48)*x (i+1)+4096))
    {k:ℕ} (he:x (k+1)=x 0) : ∀i, i≤k+1 → x i*c i=1 := by
  have hu : ‖x 0‖=1 := by
    have h := hc.norm 0
    rw [hz,norm_inv] at h
    simpa using congrArg Inv.inv h
  have high (i:ℕ) (hi:i≤k+1) : 1 ≤ ‖x i‖ := by
    by_contra! hh
    have low (j:ℕ) (hj:i≤j) : ‖x j‖<1 := by
      induction j,hj using Nat.le_induction with
      | base => exact hh
      | succ t _ ih => exact below (hs _) ih
    exact (low _ hi).ne (by rw [he,hu])
  intro i
  induction i with
  | zero =>
    intro _
    rw [Nat.cast_zero,hz,mul_inv_cancel₀ (norm_ne_zero_iff.mp (by rw [hu];norm_num))]
  | succ i ih =>
    intro hi
    have h := ih (by omega)
    have ht := congrFun hc.law (i:ℤ)
    change c i^2=c ((i:ℤ)+1)*(1+(48+4096*c ((i:ℤ)+1))*c i) at ht
    rw [Nat.cast_succ]
    let d := c ((i:ℤ)+1)
    have hd : ‖d‖=1 := hc.norm _
    have ht' : x i*d*(x i+48+4096*d)=1 := by
      unfold d
      linear_combination -(x i)^2*ht + (x i*c i+1-c ((i:ℤ)+1)*(48+4096*c ((i:ℤ)+1))*x i)*h
    have hf : (x (i+1)*d-1)*(x (i+1)+4096*x i*d)=0 := by
      linear_combination d * hs i + x (i+1)*ht'
    rcases mul_eq_zero.mp hf with h'|h'
    · exact sub_eq_zero.mp h'
    have hi' : ‖x i‖=1 := by
      have hn := congrArg (fun z:K₂=>‖z‖) h
      simpa only [norm_mul,hc.norm,mul_one,norm_one] using hn
    have hv := high _ hi
    rw [eq_neg_of_add_eq_zero_left h',norm_neg,norm_mul,norm_mul,hi',hd,Tate.dyadic_norm] at hv
    norm_num at hv

theorem back_edge (hd:2∣N) (hm:p%8=7) (h:OddSpan L) {σ:ℂ→+*K₂}
    {c:ℤ→K₂} (hc:Wire.Centre c) (hz:c 0=(σ (Jcut o L (Right o S.e) 0))⁻¹) :
    c (-1) = σ (Jcut o L (Left S.e) 0/4096) := by
  let b := σ (Jcut o L (Left S.e) 0/4096)
  by_contra hne
  have hε : 0 < ‖c (-1) - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨t,ht,g⟩ := (Wire.mem.mp hc.good).1 _ (half_pos hε)
  obtain ⟨w,hw,hL⟩ := odd_return S h
  obtain ⟨m,hp,hp'⟩ := period S o hd hm h
  obtain ⟨a,Y,hY⟩ := OddSpan.frame o S.e h hd
  let d := Fintype.card (ClassGroup A)*m
  let r := w*t.toNat
  let D := Dcut o L (Right o S.e)
  let x := fun i:ℕ=>σ (Jcut o L (Right o S.e) i)
  have hD : 0 < d*r := Nat.mul_pos (Nat.mul_pos Fintype.card_pos hp)
    (Nat.mul_pos hw (by omega))
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hD.ne'
  change d*r=k+1 at hk
  let y := S.y^(m*r)
  have hy : S.y ≠ 0 := right_ne_zero_of_mul
    (show S.α*S.y≠0 from by rw [S.norm];exact pow_ne_zero _ (by norm_num))
  have fy : o.i y ≠ 0 :=
    fun e => pow_ne_zero _ hy (o.inj (e.trans (map_zero _).symm))
  have hs (i:ℕ) : D (k+1+i)*(o.i y)^12=D i := by
    rw [←hk];exact hp' r i
  have hs0 : D (k+1)*(o.i y)^12=D 0 := hs 0
  have he : x (k+1)=x 0 := by
    apply congrArg σ
    change D (k+1)/D (k+1+1)=D 0/D 1
    rw [←hs0,←hs 1,mul_div_mul_right _ _ (pow_ne_zero 12 fy)]
  have hR : dyadic (1-S.ω)^(k+1)=span {y} := by
    rw [←hk]
    unfold d y
    rw [mul_assoc,pow_mul,S.dual,span_singleton_pow]
  have hL' (x:A) : y*x∈L ↔ x∈L := by
    unfold y r
    rw [show m*(w*t.toNat)=w*(m*t.toNat) by ac_rfl]
    exact hL _ _
  have ht' : (x k)⁻¹=b := by
    unfold b x
    rw [←map_inv₀]
    apply congrArg σ
    rw [Jcut,inv_div]
    change D (k+1)/D k=_
    rw [← mul_div_mul_right _ _ (pow_ne_zero 12 fy),hs0]
    have hp'' : D k*(o.i y)^12 = 4096*Dcut o L (Left S.e) 1 :=
      previous S o hd hm h hR fy hL'
    have h₀ : D 0=Dcut o L (Left S.e) 0 := by
      unfold D Dcut
      rw [cut_zero,cut_zero]
    rw [hp'',h₀,Jcut,div_div,mul_comm (4096:ℂ)]
  have hub := follow (x:=x) hc hz (fun i=>(hY.forward.next i).map σ) he k (by omega)
  have hprev : c (k:ℤ)=b := by rw [←ht']; exact eq_inv_of_mul_eq_one_right hub
  have hmod : -1 ≡ (k:ℤ) [ZMOD t] := by
    apply Int.modEq_iff_dvd.mpr
    rw [sub_neg_eq_add,←Nat.cast_one (R:=ℤ),←Nat.cast_add,←hk]
    refine ⟨↑(d*w:ℕ),?_⟩
    unfold r
    rw [←mul_assoc,Nat.cast_mul,Int.toNat_of_nonneg ht.le,mul_comm]
  have hh := g _ _ hmod
  rw [hprev] at hh
  exact (half_lt_self hε).not_ge hh

theorem primary (hd:2∣N) (hm:p%8=7) (h:OddSpan L) {σ:ℂ→+*K₂}
    {c:ℤ→K₂} (hc:Wire.Centre c) (hz:c 0=(σ (Jcut o L (Right o S.e) 0))⁻¹)
    {u:ℤ_[2]} (hu:IsUnit u) : σ (Seed o L S.e u 1) ≠ c (-1) := by
  obtain ⟨a,Y,hY⟩ := OddSpan.frame o S.e h hd
  have he := back_edge S o hd hm h hc hz
  have hf : c (-1)*σ (Seed o L S.e u 1)= -c 0 := by
    rw [he,hz,Seed,←map_mul,(hY.tripod hu).2,map_neg,map_inv₀]
  intro eq
  rw [eq,←sq] at hf
  have ht := congrFun hc.law (-1)
  change c (-1)^2=c ((-1:ℤ)+1)*(1+(48+4096*c ((-1:ℤ)+1))*c (-1)) at ht
  rw [neg_add_cancel,hf] at ht
  have hv : c 0*(-1)=c 0*(1+(48+4096*c 0)*c (-1)) := by rwa [mul_neg_one]
  have h₀ : c 0≠0 := norm_ne_zero_iff.mp (by rw [hc.norm];norm_num)
  have h₂ : (2:K₂) = -(48+4096*c 0)*c (-1) := by
    linear_combination -(mul_left_cancel₀ h₀ hv)
  have ha : ‖(2:K₂)‖≤1/4 := by
    rw [h₂,norm_mul,hc.norm,mul_one,norm_neg]
    apply add_norm_le (forty_norm.trans (by norm_num))
    rw [norm_mul,hc.norm,Tate.dyadic_norm]
    norm_num
  rw [two_norm] at ha
  norm_num at ha

end DotsCurve.Center.Receiver.CM.Tate.DyadicMarker
#print axioms DotsCurve.Center.Receiver.CM.Tate.DyadicMarker.previous
#print axioms DotsCurve.Center.Receiver.CM.Tate.DyadicMarker.back_edge
#print axioms DotsCurve.Center.Receiver.CM.Tate.DyadicMarker.primary

end

/-! Coherent primitive roots for actual vertical branches. -/
set_option maxHeartbeats 1500000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate.Wire
open scoped Classical Topology
open IsUltrametricDist Filter
local notation "K₂" => ℂ_[2]
local notation "D" => ℤ → K₂

open Polynomial hiding coeffs
local notation "Poly" => Polynomial D

variable {ζ:K₂}
theorem close_root {n:ℕ} (h:ζ^(2^n:ℕ)=1) : ‖ζ-1‖<1 := by
  induction n generalizing ζ with
  | zero => simp at h; simp [h]
  | succ n ih =>
    have he : (ζ^2)^(2^n:ℕ)=1 := by rw [←pow_mul,←pow_succ',h]
    have h₁ : ‖ζ‖=1 := by
      have ht := congrArg (fun z:K₂=>‖z‖) h
      rw [norm_pow,norm_one] at ht
      exact (pow_left_inj₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
        (by positivity : (2:ℕ)^(n+1)≠0)).mp (ht.trans (one_pow _).symm)
    have hf : ‖ζ-1‖ ≤ 1 := by
      rw [sub_eq_add_neg]; exact add_norm_le h₁.le (by simp)
    by_contra! hh
    have hn := (ih he)
    have hu : ‖(ζ-1)^2‖<1 := by
      rw [show (ζ-1)^2=(ζ^2-1)+(-2)*(ζ-1) by ring]
      refine (norm_add_le_max _ _).trans_lt (max_lt hn ?_)
      rw [norm_mul,norm_neg,two_norm]
      exact (mul_le_of_le_one_right (by norm_num : (0:ℝ)≤1/2) hf).trans_lt (by norm_num)
    rw [norm_pow,le_antisymm hf hh,one_pow] at hu
    exact lt_irrefl _ hu

theorem radius {n:ℕ} (h:ζ^(2^n:ℕ)= -1) : ‖ζ-1‖^(2^n:ℕ) = 1/2 := by
  induction n generalizing ζ with
  | zero =>
    simp only [pow_zero,pow_one] at h ⊢
    rw [h,show (-1:K₂)-1= -2 by norm_num,norm_neg,two_norm]
  | succ n ih =>
    have he : (ζ^2)^(2^n:ℕ)= -1 := by rw [←pow_mul,←pow_succ',h]
    have hr := ih he
    have hh : ‖ζ^2-1‖<1 := close_root (n:=n+1) (by rw [pow_succ (2:ℕ) n,pow_mul,he];norm_num)
    have hl : (1:ℝ)/2 ≤ ‖ζ^2-1‖ := hr.symm.trans_le
      (pow_le_of_le_one (norm_nonneg _) hh.le (by positivity))
    have hz : ‖(2:K₂)‖<‖ζ-1‖ := by
      by_contra! hs
      rw [two_norm] at hs
      have hk : ‖ζ+1‖≤1/2 := by
        rw [show ζ+1=ζ-1+2 by ring]
        exact add_norm_le hs two_norm.le
      rw [show ζ^2-1=(ζ-1)*(ζ+1) by ring,norm_mul] at hl
      have := hl.trans (mul_le_mul hs hk (norm_nonneg _) (by norm_num))
      norm_num at this
    rw [show ζ^2-1=(ζ-1)*(ζ+1) by ring,norm_mul,show ζ+1=ζ-1+2 by ring,
      norm_add_eq_max_of_norm_ne_norm hz.ne',max_eq_left hz.le] at hr
    rw [pow_succ',pow_mul,sq]
    exact hr

variable {c t:D} {P:ℕ→Poly}
private theorem either_lift {a b d z:K₂}
    (ha:a^2=d*(1+(48+4096*d)*a)) (hb:b^2=d*(1+(48+4096*d)*b))
    (hz:z^2=d*((48+4096*d)*z+1)) (hn:a≠b) : z=a ∨ z=b := by
  have h : (z-a)*(z-b)*(a-b)=0 := by
    linear_combination -(z-b)*ha + (z-a)*hb + (a-b)*hz
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hn)) with h|h
  · exact Or.inl (sub_eq_zero.mp h)
  exact Or.inr (sub_eq_zero.mp h)

structure Arc (P:ℕ→Poly) (x η:ℕ→K₂) : Prop where
  head : η 0=1
  up : ∀ n, η (n+1)^2=η n
  minus : ∀ n, η (n+1)^(2^n:ℕ)= -1
  formula : ∀ n, x n=view P (-↑n) (η n-1)

variable {x η:ℕ→K₂}

theorem Arc.pow (h:Arc P x η) (n:ℕ) : η n^(2^n:ℕ)=1 := by
  cases n with
  | zero => simp [h.head]
  | succ n => rw [pow_succ,pow_mul,h.minus];norm_num

theorem Arc.close (h:Arc P x η) (n:ℕ) : ‖η n - 1‖<1 :=
  close_root (h.pow _)

theorem Train.arc (h:Train c t P) (ht:∀i,‖t i‖=1)
    (hz:x 0=c 0) (hn:x 1≠c (-1))
    (hs:∀n:ℕ,x (n+1)^2=x n*((48+4096*x n)*x (n+1)+1)) :
    ∃ η, Arc P x η := by
  let Good := fun n:ℕ=>{w:K₂ // w^(2^n:ℕ)=1 ∧ x n=view P (-↑n) (w-1)}
  have lift (n:ℕ) (g:Good n) : ∃ w:Good (n+1), w.val^2=g.val := by
    obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq g.val (by decide : (0:ℕ)<2)
    have hz' : b≠0 := by
      intro e
      have he := g.property.1
      rw [← hb,e] at he
      simp at he
    have hp {z:K₂} (he:z^2=g.val) : z^(2^(n+1):ℕ)=1 := by
      rw [pow_succ',pow_mul,he]
      exact g.property.1
    let i := -((n+1:ℕ):ℤ)
    let v := fun z:K₂=>view P i (z-1)
    have law {z:K₂} (he:z^2=g.val) :
        v z^2=x n*(1+(48+4096*x n)*v z) := by
      have hq := h.equation i (close_root (hp he))
      dsimp only at hq
      rw [show i+1= -(n:ℤ) by unfold i;omega, show 2*(z-1)+(z-1)^2=g.val-1 by
        linear_combination he] at hq
      rw [g.property.2]
      exact hq
    have hnb : (-b)^2=g.val := by rw [neg_sq,hb]
    have ne : v b≠v (-b) := by
      intro ee
      have hv : ‖v b-v (-b)‖=‖(b-1)-(-b-1)‖ :=
        h.norm ht i (close_root (hp hb)) (close_root (hp hnb))
      rw [ee,sub_self,norm_zero,eq_comm,norm_eq_zero] at hv
      apply hz'
      linear_combination (1/2:K₂)*hv
    rcases either_lift (law hb) (law hnb) (hs n) ne with he|he
    · exact ⟨⟨b,hp hb,he⟩,hb⟩
    exact ⟨⟨-b,hp hnb,he⟩,hnb⟩
  choose nextG hG using lift
  let r (n:ℕ):Good n := Nat.rec (motive:=Good)
    (⟨1,by simp,by simpa only [sub_self,h.begins,Nat.cast_zero,neg_zero] using hz⟩ : Good 0)
    nextG n
  let η := fun n=>(r n).val
  have up (n:ℕ) : η (n+1)^2=η n := hG n (r n)
  have formula (n:ℕ) : x n=view P (-↑n) (η n-1) := (r n).property.2
  refine ⟨η,rfl,up,?_,formula⟩
  intro n
  induction n with
  | zero =>
    rw [pow_zero,pow_one]
    have h₁ : η 1^2=1^2 := by rw [one_pow];exact up 0
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h₁ with he|he
    · exfalso
      apply hn
      simpa only [he,sub_self,h.begins,Nat.cast_one] using formula 1
    exact he
  | succ n ih =>
    rw [pow_succ',pow_mul,up,ih]

end DotsCurve.Center.Receiver.CM.Tate.Wire
#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.radius
#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.Train.arc

end

set_option maxHeartbeats 1200000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate.DyadicMarker
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open AstraQuadraticOrder Ideal IsUltrametricDist
local notation "K₂" => ℂ_[2]
variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Fintype (ClassGroup A)] {p N : ℕ} {π : A →+* ZMod N} {f : Form p N}
    (S : DyadicAt p π) (o : Oriented A f)
    [Ring.HasFiniteQuotients A] [Fact p.Prime]
    {L : AddSubgroup A}


open Wire

theorem ordinary_arc (hd:2∣N) (hm:p%8=7) (h:OddSpan L)
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    (σ:ℂ→+*K₂) (hσ:∀a,σ (o.i a)=incl (S.e a)) :
    ∃ (P:ℕ→Polynomial (ℤ→K₂)) (c t:ℤ→K₂), Centre c ∧
      c 0=(σ (Jcut o L (Right o S.e) 0))⁻¹ ∧ (∀i,‖t i‖=1) ∧ Train c t P ∧
      ∀ u:ℤ_[2]ˣ, ∃ η, Arc P (fun i=>σ (Seed o L S.e u i)) η := by
  obtain ⟨P,c,t,hc,he,ht,hP⟩ := Wire.conjugate (odd_marked S o hσ hd hm h)
  obtain ⟨a,Y,hY⟩ := OddSpan.frame o S.e h hd
  refine ⟨P,c,t,hc,he,ht,hP,fun u=>?_⟩
  apply hP.arc ht
  · rw [Seed,map_inv₀,he]
  · exact primary S o hd hm h hc he u.isUnit
  exact fun n=>hY.law u.isUnit n σ

end DotsCurve.Center.Receiver.CM.Tate.DyadicMarker
#print axioms DotsCurve.Center.Receiver.CM.Tate.DyadicMarker.ordinary_arc
