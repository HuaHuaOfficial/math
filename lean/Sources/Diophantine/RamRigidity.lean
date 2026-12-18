import DotsRamSlices
import DotsCMOneAction
import DotsGeometricReduction
/-! Rigidity at a true two-adic inertia element for arbitrary odd-index
additive CM lattices, including nonmaximal orders. -/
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


private theorem one_step {a b c d : K₂}
    (hb : ‖b‖=1) (hc : ‖c‖=1) (hd : ‖d‖=1)
    (hs : b^2=a*((a+48)*b+4096))
    (ht : d^2=c*((c+48)*d+4096)) :
    ‖b-d‖ ≤ ‖a-c‖ * max ‖a-c‖ (1/2) := by
  have he : (b-d)*(b*d+4096*c) =
      (a-c)*((a-c+2*c+48)*b*d+4096*d) := by
    linear_combination d*hs - b*ht
  have hu : ‖b*d+4096*c‖=1 := by
    have hn : ‖4096*c‖ < ‖b*d‖ := by
      rw [norm_mul,norm_mul,hb,hc,hd,Tate.dyadic_norm]
      norm_num
    rw [norm_add_eq_max_of_norm_ne_norm hn.ne',max_eq_left hn.le,norm_mul,hb,hd,mul_one]
  have hb' : ‖b-d‖ = ‖(b-d)*(b*d+4096*c)‖ := by rw [norm_mul,hu,mul_one]
  rw [hb',he,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply add_norm_le
  · rw [norm_mul,norm_mul,hb,hd,mul_one,mul_one]
    apply add_norm_le
    · exact add_norm_le (le_max_left _ _) (by rw [norm_mul,two_norm,hc,mul_one];exact le_max_right _ _)
    exact le_trans (by linarith [forty_norm] : ‖(48:K₂)‖ ≤ 1/2) (le_max_right _ _)
  rw [norm_mul,hd,mul_one,Tate.dyadic_norm]
  exact le_trans (by norm_num : (1:ℝ)/4096 ≤ 1/2) (le_max_right _ _)

theorem Fingerprint.rigid {p q : ℕ}
    {a b : K₂} (ha : Fingerprint p a) (hb : Fingerprint q b)
    (hm : ‖a-b‖<1) : a=b := by
  obtain ⟨m,x,hx,h₀,hx₁,sx,px,_⟩ := ha
  obtain ⟨n,y,hy,g₀,hy₁,sy,py,_⟩ := hb
  let f := fun i : ℕ => ‖x i-y i‖
  have hd (i : ℕ) : f (i+1) ≤ f i * max (f i) (1/2) :=
    one_step (hx₁ _) (hy₁ _) (hy₁ _) (sx i) (sy i)
  have h1 : f 0 < 1 := by simpa only [f,h₀,g₀] using hm
  have hn (i:ℕ) : 0 ≤ f i := norm_nonneg _
  have h2 (i:ℕ) : f i ≤ f 0 := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      exact (hd i).trans ((mul_le_of_le_one_right (hn i)
        (max_le (ih.trans h1.le) (by norm_num))).trans ih)
  have hp₀ : f (m*n)=f 0 := by
    unfold f
    rw [px,mul_comm m n,py]
  have hz : f 0 = 0 := by
    by_contra hg
    have h3 := (hd 0).trans_lt (mul_lt_of_lt_one_right
      (lt_of_le_of_ne (hn 0) (Ne.symm hg)) (max_lt h1 (by norm_num)))
    have h4 (i:ℕ) : f (i+1)<f 0 := by
      induction i with
      | zero => exact h3
      | succ i ih => exact (hd (i+1)).trans_lt ((mul_le_of_le_one_right (hn _)
          (max_le (h2 _ |>.trans h1.le) (by norm_num))).trans_lt ih)
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hx hy).ne'
    rw [hk] at hp₀
    exact (h4 k).ne hp₀
  rw [←h₀,←g₀]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

open Return AxisPair.PrincipalTest
theorem turn_eq (hd:2∣N) (hm:p%8=7) (h:OddSpan L) :
    ∃ k:ℕ, ∃ w:ℂ, w≠0 ∧ ∀ t:ℕ, ((cut L (Right o S.e) (k+1+t)).map
      o.i.toAddMonoidHom)=scale w ((cut L (Right o S.e) t).map o.i.toAddMonoidHom) := by
  obtain ⟨d,hp,hL⟩ := odd_return S h
  let r := 1
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.mul_pos (Nat.mul_pos Fintype.card_pos hp) (show 0<r by decide) :
      0 < Fintype.card (ClassGroup A)*d*r).ne'
  have ny : S.y ≠ 0 := right_ne_zero_of_mul
    (show S.α*S.y≠0 from by rw [S.norm];exact pow_ne_zero _ (by norm_num))
  refine ⟨k,o.i (S.y^(d*r)),fun e => pow_ne_zero _ ny
    (o.inj (e.trans (map_zero _).symm)),?_⟩
  intro t
  have he : dyadic (1-S.ω)^(k+1+t) =
      span {S.y^(d*r)} * dyadic (1-S.ω)^t := by
    rw [Nat.succ_eq_add_one] at hk
    rw [←hk,pow_add,mul_assoc,pow_mul,S.dual,span_singleton_pow]
  have hz : ((cut L (Right o S.e) (k+1+t)).map
      o.i.toAddMonoidHom)=scale (o.i (S.y^(d*r))) ((cut L (Right o S.e) t).map
      o.i.toAddMonoidHom) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      change x∈cut L (Right o S.e) (k+1+t) at hx
      rw [right_mem S o hd hm,he] at hx
      obtain ⟨a,ha,rfl⟩ := mem_span_singleton_mul.mp hx.2
      exact ⟨_,⟨a,(right_mem S o (L:=L) hd hm t a).mpr ⟨(hL r a).mp hx.1,ha⟩,rfl⟩,(map_mul o.i _ _).symm⟩
    rintro ⟨z,⟨x,hx,rfl⟩,rfl⟩
    change x∈cut L (Right o S.e) t at hx
    rw [right_mem S o hd hm] at hx
    refine ⟨S.y^(d*r)*x,?_,map_mul o.i _ _⟩
    apply (right_mem S o (L:=L) hd hm _ _).mpr
    rw [he]
    exact ⟨(hL r _).mpr hx.1,mem_span_singleton_mul.mpr ⟨x,hx.2,rfl⟩⟩
  exact hz

theorem horizontal_j (hd:2∣N) (hm:p%8=7) (h:OddSpan L) :
    let z := Jcut o L (Right o S.e) 0
    invJ o L=(z+256)^3/z^2 := by
  obtain ⟨k,w,hw,ht⟩ := turn_eq S o hd hm h
  obtain ⟨a,Y,hY⟩ := OddSpan.frame o S.e h hd
  let D := Dcut o L (Right o S.e)
  let J := Jcut o L (Right o S.e)
  have hn (i:ℕ) : D i≠0 := hY.forward.nonzero _
  have hn' (i:ℕ) : J i≠0 := div_ne_zero (hn _) (hn _)
  have hh (t:ℕ) : D (k+1+t)*w^12=D t := by
    unfold D Dcut; rw [ht];exact Delta_homogeneous _ hw _
  have hj : J (k+1)=J 0 := by
    change D (k+1)/D (k+1+1)=D 0/D 1
    rw [←hh 0,←hh 1,add_zero,mul_div_mul_right _ _ (pow_ne_zero 12 hw)]
  have h1 := ht 0
  rw [add_zero,cut_zero] at h1
  have he : J (k+1)^2=J k*((J k+48)*J (k+1)+4096) := hY.forward.next k
  have eta : cusp (L.map o.i.toAddMonoidHom)=J k/(J k+16)^3 := by
    rw [←cusp_scale _ hw,←h1]
    exact hY.forward.detect k
  change (cusp _)⁻¹=(J 0+256)^3/J 0^2
  rw [eta,inv_div,←hj]
  have h₁ := hn' k
  have h₂ := hn' (k+1)
  rw [div_eq_div_iff h₁ (pow_ne_zero _ h₂)]
  linear_combination (4096-J k*J (k+1))*he

private theorem active {u z:K₂} (hz:‖z‖=1) (he:u=(z+256)^3/z^2) :
    ‖u‖=1 ∧ ‖u-z‖<1 := by
  have ht : ‖(256:K₂)‖<1 := by
    rw [show (256:K₂)=2^8 by norm_num,norm_pow,two_norm];norm_num
  have h₁ : ‖z+256‖=1 := by
    rw [norm_add_eq_max_of_norm_ne_norm (show ‖z‖≠‖(256:K₂)‖ by rw [hz];exact ht.ne'),
      hz,max_eq_left ht.le]
  have hn : z≠0 := norm_ne_zero_iff.mp (by rw [hz];norm_num)
  have hs : u-z=256*((z+256)^2+(z+256)*z+z^2)/z^2 := by
    rw [he];field_simp; ring
  refine ⟨by rw [he,norm_div,norm_pow,norm_pow,hz,h₁,one_pow,one_pow,div_one],?_⟩
  rw [hs,norm_div,norm_pow,hz,one_pow,div_one,norm_mul]
  apply lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) _) ht
  exact add_norm_le (add_norm_le (by rw [norm_pow,h₁,one_pow])
    (by rw [norm_mul,h₁,hz,one_mul])) (by rw [norm_pow,hz,one_pow])

variable [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]

theorem j_unit {σ:ℂ→+*K₂} (hσ:∀a, σ (o.i a)=incl (S.e a))
    (hd:2∣N) (hm:p%8=7) (h:OddSpan L) :
    ‖σ (invJ o L)‖=1 ∧ ‖σ (invJ o L)-σ (Jcut o L (Right o S.e) 0)‖<1 := by
  refine active ?_ ?_
  · obtain ⟨_,x,_,he,hx,_⟩ := odd_marked S o hσ hd hm h
    exact he ▸ hx 0
  rw [horizontal_j S o hd hm h,map_div₀,map_pow,map_add,map_pow,map_ofNat]

theorem j_unique {σ τ:ℂ→+*K₂} (hσ:∀a, σ (o.i a)=incl (S.e a))
    (hτ:∀a, τ (o.i a)=incl (S.e a))
    (hd:2∣N) (hm:p%8=7) (h:OddSpan L)
    (he:‖σ (invJ o L)-τ (invJ o L)‖<1) : σ (invJ o L)=τ (invJ o L) := by
  let z := Jcut o L (Right o S.e) 0
  have x := (j_unit S o hσ hd hm h).2
  have y := (j_unit S o hτ hd hm h).2
  have hz : ‖σ z-τ z‖<1 := by
    rw [norm_sub_rev] at x
    rw [←sub_add_sub_cancel (σ z) (σ (invJ o L)) (τ z)]
    refine (norm_add_le_max _ _).trans_lt (max_lt x ?_)
    rw [←sub_add_sub_cancel (σ (invJ o L)) (τ (invJ o L)) (τ z)]
    exact (norm_add_le_max _ _).trans_lt (max_lt he y)
  have eq := (odd_marked S o hσ hd hm h).rigid (odd_marked S o hτ hd hm h) hz
  simp only [horizontal_j S o hd hm h,map_div₀,map_pow,map_add,map_ofNat,eq]

open G5.AstraFrob AstraSelmer DotsCurve.Good DotsCurve.Derivative

variable {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k} {g:GI} {ιc:AA→+*ℂ}
 
private theorem at_place (e:AA→+*K₂) (hr:∀a:ZI, ρ a=0 ↔ ‖e (algebraMap ZI AA a)‖<1)
    (hg:Inertia ρ g) {x:AA} (hx:‖e x‖=1) (hy:‖e (g x)‖=1) :
    ‖e x-e (g x)‖<1 := by
  have small (z:AA) (hs:z∈store ρ) : ‖e z-e (g z)‖<1 := by
    obtain ⟨w,hw⟩ := mem_store.mp hs
    have hh : Sp ρ (g z) w := hw.transfer (RingHom.id k) hg
    have h₀ : Sp ρ (z+ -g z) 0 := by simpa only [add_neg_cancel] using hw.add hh.neg
    obtain ⟨a,b,hb,he,ha⟩ := h₀
    have hl : 1≤‖e (algebraMap ZI AA b)‖ := le_of_not_gt (mt (hr b).mpr hb)
    have hu : ‖e (algebraMap ZI AA a)‖<1 := (hr _).mp (by rw [ha,mul_zero])
    change ‖e (algebraMap ZI AA a)‖ < 1 at hu
    rw [he,map_mul,map_add,map_neg,norm_mul] at hu
    rw [sub_eq_add_neg]
    exact (le_mul_of_one_le_left (norm_nonneg _) hl).trans_lt hu
  rcases valuation (ℓ:=2) ρ x with h|h
  · exact small _ h
  have ht := small _ h
  have h₁ : e x≠0 := norm_ne_zero_iff.mp (by rw [hx];norm_num)
  have h₂ : e (g x)≠0 := norm_ne_zero_iff.mp (by rw [hy];norm_num)
  rw [map_inv₀,map_inv₀,map_inv₀,
      show (e x)⁻¹-(e (g x))⁻¹=(e (g x)-e x)/(e x*e (g x)) by field_simp,
      norm_div,norm_mul,hx,hy,mul_one,div_one,norm_sub_rev] at ht
  exact ht

open Cardinal in
private theorem second_embedding {χ:Quad ℚ} (hχ:Cuts (-(p:ℚ)) χ)
    (w:cutGroup χ) (ιc:AA→+*ℂ) {σ:ℂ→+*K₂} (hσ:∀a,σ (o.i a)=incl (S.e a)) :
    ∃τ:ℂ→+*K₂, (∀x:AA,τ (ιc x)=σ (ιc (w.val x))) ∧ ∀a,τ (o.i a)=incl (S.e a) := by
  let : Countable AA := mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ AA).trans (max_le mk_le_aleph0 le_rfl))
  let η := (σ.comp ιc).comp w.val.toRingHom
  obtain ⟨τ,hτ⟩ := extend_embedding ιc η ιc.injective η.injective
  have h : ∀x:AA, τ (ιc x)=σ (ιc (w.val x)) := hτ
  refine ⟨τ,h,?_⟩
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (ι ℚ (-(p:ℚ))) (by decide : (0:ℕ)<2)
  have ht : w.val r=r := by
    rw [hχ.action hr,show χ w.val=1 from w.property,AstraSelmer.sign_one,one_mul]
  have ha := h r
  rw [ht] at ha
  have hs : (ιc r)^2=(2*o.i o.root+f.b)^2 := by
    rw [←map_pow,hr,map_neg,map_natCast,map_neg,map_natCast]
    simpa [map_ofNat] using (congrArg o.i o.discr).symm
  have hb : τ (o.i o.root)=σ (o.i o.root) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h1 | h1
    · simp only [h1,map_add,map_mul,map_ofNat,map_natCast] at ha
      linear_combination ha/2
    simp only [h1,map_neg,map_add,map_mul,map_ofNat,map_natCast] at ha
    linear_combination -ha/2
  intro a
  rw [←hσ a]
  obtain ⟨u,v,rfl⟩ := o.coords a
  simp only [map_add,map_mul,map_intCast,hb]

theorem inertia_fixed {χ:Quad ℚ} (hχ:Cuts (-(p:ℚ)) χ)
    {σ:ℂ→+*K₂} (hσ:∀a,σ (o.i a)=incl (S.e a))
    (hr:∀a:ZI,ρ a=0 ↔ ‖σ (ιc (algebraMap ZI AA a))‖<1)
    (w:cutGroup χ) (hg:Inertia ρ w.val)
    (hd:2∣N) (hm:p%8=7) (h:OddSpan L)
    (hj:ιc (coordJ ιc o L)=invJ o L) :
    w.val (coordJ ιc o L)=coordJ ιc o L := by
  obtain ⟨τ,he,hτ⟩ := second_embedding S o hχ w ιc hσ
  have hx := (j_unit S o hσ hd hm h).1
  have hy := (j_unit S o hτ hd hm h).1
  rw [←hj] at hx hy
  rw [he] at hy
  have hq := at_place (σ.comp ιc) hr hg (x:=coordJ ιc o L) hx hy
  change ‖σ (ιc (coordJ ιc o L))-σ (ιc (w.val (coordJ ιc o L)))‖<1 at hq
  rw [←he,hj] at hq
  apply ιc.injective
  apply σ.injective
  rw [←he,hj]
  exact (j_unique S o hσ hτ hd hm h hq).symm

end DotsCurve.Center.Receiver.CM.Tate.DyadicMarker
#print axioms DotsCurve.Center.Receiver.CM.Tate.DyadicMarker.Fingerprint.rigid
#print axioms DotsCurve.Center.Receiver.CM.Tate.DyadicMarker.horizontal_j
#print axioms DotsCurve.Center.Receiver.CM.Tate.DyadicMarker.j_unique
#print axioms DotsCurve.Center.Receiver.CM.Tate.DyadicMarker.inertia_fixed
