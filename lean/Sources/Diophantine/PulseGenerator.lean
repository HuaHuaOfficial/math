import DotsPulseOddBound
import AstraQuadratic

/-! CP2394–2424. Preserve the prescribed finite quotient and both
Kummer rays simultaneously. A topologically odd element fixes every
radical of dyadic degree over the fixed field, not just the squares. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace DotsCT.Tame
open DotsCurve.Tower Filter DotsCT.Repair
open AstraSelmer (Γ Ω Quad eigenvector sign_one sign_neg_one)
open scoped Classical Topology
open Multiplicative MulAction InfiniteGalois

variable {K:Type} [Field K] [CharZero K] {Q:Type} [Group Q]

omit [CharZero K] in
theorem odd_stays {x:Ω K} {g:Γ K} {m n:ℕ} (hm:g (x^(2^m))=x^(2^m))
    (hn:Odd n) (hg:(g^n) x=x) : g x=x:=by
  induction m generalizing x with
  | zero => simpa using hm
  | succ m ih =>
    have ht:g (x^2)=x^2:=by
      apply ih
      · rwa [←pow_mul,←pow_succ']
      rw [map_pow,hg]
    rw [map_pow,sq_eq_sq_iff_eq_or_eq_neg] at ht
    rcases ht with h|h
    · exact h
    obtain ⟨k,rfl⟩:=hn
    have hh:(g^2) x=x:=by rw [sq,AlgEquiv.mul_apply,h,map_neg,h,neg_neg]
    have hs:∀i:ℕ,((g^2)^i) x=x:=by
      intro i
      induction i with
      | zero => rw [pow_zero];rfl
      | succ i hi => rw [pow_succ,AlgEquiv.mul_apply,hh,hi]
    rw [pow_succ',pow_mul,AlgEquiv.mul_apply,hs] at hg
    exact hg

theorem take_root (v:Γ K→*Sign) (hv:v∈voices (Γ K)) (m:ℕ) :
    ∃x:Ω K,x≠0 ∧ ∀g:Γ K,
      g (x^(2^m))=(if v g=1 then x^(2^m) else -(x^(2^m))) := by
  let χ:Quad K:={
    toMonoidHom:=speaker.toMonoidHom.comp v
    continuous_toFun:=by
      apply continuous_iff_continuousAt.mpr
      intro x
      have h:ContinuousAt (fun _:Γ K=>speaker (v x)) x:=continuousAt_const
      apply h.congr
      filter_upwards [hv x] with y hy
      exact congrArg speaker hy.symm }
  obtain ⟨z,hz,he⟩:=eigenvector χ
  obtain ⟨x,hx⟩:=IsAlgClosed.exists_pow_nat_eq z (show 0<2^m by positivity)
  refine ⟨x,?_,fun g=>?_⟩
  · intro e
    rw [e,zero_pow (show 2^m≠0 by positivity)] at hx
    exact hz hx.symm
  rw [hx,he]
  change AstraSelmer.sign (Ω K) (speaker (v g))*z=_
  by_cases h:v g=1
  · rw [ite_eq_left h,h,map_one,sign_one,one_mul]
  rw [ite_eq_right h,show speaker (v g)= -1 by exact ite_eq_right h,sign_neg_one,neg_one_mul]

def Radical (K:Type) [Field K] (z:Ω K) : Prop :=
  ∃m:ℕ,∀g:Γ K,g (z^(2^m))=z^(2^m)

omit [CharZero K] in
theorem from_sign {v:Γ K→*Sign} {x:Ω K} {m:ℕ}
    (hx:∀g:Γ K,g (x^(2^m))=(if v g=1 then x^(2^m) else -(x^(2^m)))):Radical K x:=by
  refine ⟨m+1,fun g=>?_⟩
  rw [pow_succ,pow_mul,map_pow,hx]
  split <;> simp

theorem radical_fix {z:Ω K} (hz:Radical K z) : TopOdd (Γ K)⊆stabilizer (Γ K) z:=by
  obtain ⟨m,hm⟩:=hz
  intro g hg
  have op:IsOpen (stabilizer (Γ K) z:Set (Γ K)):=stabilizer_isOpen_of_isIntegral (K:=K) z
  obtain ⟨d,hd,h⟩:=odd_nhds hg (op.mem_nhds (stabilizer (Γ K) z).one_mem)
  exact odd_stays (hm g) hd h

theorem preserve_pair (q:Γ K→*Q) (hq:Loc q) (hp:IsPGroup 2 Q)
    {x y:Ω K} (hx:Radical K x) (hy:Radical K y):
    ∃ (P:Type) (_:Group P) (_:Finite P) (u:Γ K→*P), Loc u ∧ IsPGroup 2 P ∧
      ∀g h:Γ K,u g=u h→q g=q h ∧ g x=h x ∧ g y=h y:=by
  let V:=q.ker ⊓ stabilizer (Γ K) x ⊓ stabilizer (Γ K) y
  have ho:IsOpen (V:Set (Γ K)):=by
    have h0:IsOpen (q.ker:Set (Γ K)):=by
      apply isOpen_iff_mem_nhds.mpr
      intro g hg
      filter_upwards [hq g] with t ht
      exact ht.trans hg
    exact (h0.inter (stabilizer_isOpen_of_isIntegral (K:=K) x)).inter
      (stabilizer_isOpen_of_isIntegral (K:=K) y)
  have hV:TopOdd (Γ K)⊆V:=fun _ hg=>⟨⟨odd_ker hq hp hg,radical_fix hx hg⟩,radical_fix hy hg⟩
  let B:OpenSubgroup (Γ K):=⟨V,ho⟩
  have :Subgroup.FiniteIndex V:=finite_open_core B
  have hu:IsOpen (V.normalCore:Set (Γ K)):=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (V.normalCore_isClosed B.isClosed)
  have hv:=odd_index V.normalCore hu (fun _ hg t=>hV (odd_conj hg t))
  let u:=QuotientGroup.mk' V.normalCore
  refine ⟨(Γ K) ⧸ V.normalCore,inferInstance,inferInstance,u,
    mk_near hu,IsPGroup.iff_card.mpr hv,?_⟩
  intro g h he
  have hw:h⁻¹*g∈V.normalCore:=(QuotientGroup.eq_one_iff _).mp
    (by change u _=1;rw [map_mul,map_inv,he,inv_mul_cancel])
  obtain ⟨⟨h₀,h₁⟩,h₂⟩:=V.normalCore_le hw
  change q (h⁻¹*g)=1 at h₀
  rw [map_mul,map_inv,inv_mul_eq_one] at h₀
  exact ⟨h₀.symm, (inv_smul_eq_iff.mp (show h⁻¹ • (g • x)=x by rw [←mul_smul];exact h₁)),
    (inv_smul_eq_iff.mp (show h⁻¹ • (g • y)=y by rw [←mul_smul];exact h₂))⟩

omit [CharZero K] in
theorem Spiral.ladder [Finite Q] (A:Spiral (Γ K)) (hr:RankTwo (Γ K))
    (q:Γ K→*Q) (hq:Loc q) (hp:IsPGroup 2 Q) :
    ∃ (t:Γ K) (d:ℕ),(∀g:Γ K,∃i j:ℕ,q g=q t^i*q A.f^j) ∧
      q (A.f*t)=q (t^d*A.f):=by
  obtain ⟨n,hn⟩:=A.eventually_constant q
  have h:=A.stable q hq hp hr (n:=n) (hn _ (Nat.le_succ n))
  obtain ⟨t,ht,gen⟩:=A.choose_turn h
  obtain ⟨d,hd⟩:=gen (A.f*t*A.f⁻¹) ((inferInstance:(A.H n).Normal).conj_mem _ ht _)
  refine ⟨t,d,?_,?_⟩
  · intro g
    obtain ⟨j,hj⟩:=A.coarse n g⁻¹
    obtain ⟨i,hi⟩:=gen _ ((A.H n).inv_mem hj)
    refine ⟨i,j,?_⟩
    rw [hi,mul_inv_rev,inv_inv,map_mul,map_inv,map_pow,inv_mul_cancel_right]
  rw [map_mul,map_mul,map_pow,hd,map_mul,map_mul,map_inv,inv_mul_cancel_right]

omit [CharZero K] in
theorem power_uniform {g:Γ K} {x:Ω K} (h:g x=x) (n:ℕ) : (g^n) x=x:=by
  induction n with
  | zero => rw [pow_zero];rfl
  | succ n ih => rw [pow_succ,AlgEquiv.mul_apply,h,ih]

theorem pair_visible [Finite Q] (A:Spiral (Γ K)) (hr:RankTwo (Γ K))
    (hq₀:Nat.card (voices (Γ K))=4) (m:ℕ)
    (q:Γ K→*Q) (hq:Loc q) (hp:IsPGroup 2 Q) :
    ∃(t:Γ K) (d:ℕ) (x y:Ω K),
      (∀g:Γ K,∃i j:ℕ,q g=q t^i*q A.f^j) ∧ q (A.f*t)=q (t^d*A.f) ∧
      x≠0 ∧ y≠0 ∧
      (A.f*t) x=(t^d*A.f) x ∧ (A.f*t) y=(t^d*A.f) y ∧
      A.f (x^(2^m))= -(x^(2^m)) ∧ A.f (y^(2^m))=y^(2^m) ∧
      t (y^(2^m))= -(y^(2^m)) ∧ t (x^(2^(m+1)))=x^(2^(m+1)):=by
  obtain ⟨a,ha,haf,s,hs⟩:=twin_voice hq₀ A.f
  obtain ⟨x,hx,ex⟩:=take_root (K:=K) (A.digit 1) (A.near 1) m
  obtain ⟨y,hy,ey⟩:=take_root (K:=K) a ha m
  have hfx:A.f (x^(2^m))= -(x^(2^m)):=by
    rw [ex,A.one,ite_eq_right (by decide : (ofAdd (1:ZMod (2^1)))≠1)]
  have hfy:A.f (y^(2^m))=y^(2^m):=by rw [ey,ite_eq_left haf]
  obtain ⟨P,hP,hfP,u,hu,hpu,h⟩:=preserve_pair q hq hp (from_sign ex) (from_sign ey)
  obtain ⟨t,d,gen,e⟩:=A.ladder hr u hu hpu
  have hh:=h _ _ e
  refine ⟨t,d,x,y,?_,hh.1,hx,hy,hh.2.1,hh.2.2,hfx,hfy,?_,?_⟩
  · intro g
    obtain ⟨i,j,hij⟩:=gen g
    refine ⟨i,j,?_⟩
    rw [←map_pow,←map_pow,←map_mul] at hij
    rw [←map_pow,←map_pow,←map_mul]
    exact (h _ _ hij).1
  · rw [ey]
    split
    · rename_i ht
      obtain ⟨i,j,hij⟩:=gen s
      rw [←map_pow,←map_pow,←map_mul] at hij
      have e':s (y^(2^m))=(t^i*A.f^j) (y^(2^m)):=by rw [map_pow,map_pow,(h _ _ hij).2.2]
      rw [AlgEquiv.mul_apply,power_uniform hfy,power_uniform (g:=t)
        (show t (y^(2^m))=y^(2^m) by rw [ey,ite_eq_left ht]),ey,ite_eq_right hs] at e'
      exact e'.symm
    · rfl
  rw [pow_succ,pow_mul,map_pow,ex]
  split <;> simp

#print axioms odd_stays
#print axioms take_root
#print axioms from_sign
#print axioms radical_fix
#print axioms preserve_pair
#print axioms Spiral.ladder
#print axioms power_uniform
#print axioms pair_visible
end DotsCT.Tame
end

/-! CP2425–2464. Two Kummer rays recover the correct slope in
the two-generator description of every finite binary quotient.
In particular, neither the orientation nor an unramified Artin
normalization is guessed. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace DotsCT.Tame
open DotsCurve.Tower Filter DotsCT.Repair
open AstraSelmer (Γ Ω squareEquiv)
open scoped Classical Topology
variable {K:Type} [Field K] [CharZero K] {Q:Type} [Group Q]
  {m d:ℕ} {f t:Γ K} {x y:Ω K}

theorem root_order {z:Ω K} (h:z^(2^m)= -1):IsPrimitiveRoot z (2^(m+1)):=by
  have he:z^(2^(m+1))=1:=by rw [pow_succ,pow_mul,h];norm_num
  have ho:orderOf z=2^(m+1):=by
    obtain ⟨n,hn,hn'⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one he)
    rcases lt_or_eq_of_le hn with a|a
    · have hv:orderOf z∣2^m:=by rw [hn'];exact pow_dvd_pow 2 (by omega)
      have hw:=orderOf_dvd_iff_pow_eq_one.mp hv
      rw [h] at hw
      norm_num at hw
    rw [hn',a]
  rw [←ho]
  exact IsPrimitiveRoot.orderOf _

theorem root_move (hy:y≠0) (ht:t (y^(2^m))= -(y^(2^m))) :
    IsPrimitiveRoot (t y/y) (2^(m+1)):=by
  apply root_order
  rw [div_pow,←map_pow,ht,neg_div,div_self (pow_ne_zero _ hy)]

theorem exponent_odd (hy:y≠0) (e:(f*t) y=(t^d*f) y)
    (hf:f (y^(2^m))=y^(2^m)) (ht:t (y^(2^m))= -(y^(2^m))) : Odd d:=by
  apply Nat.not_even_iff_odd.mp
  intro h
  obtain ⟨k,hk⟩:=even_iff_two_dvd.mp h
  have h₂:(t^2) (y^(2^m))=y^(2^m):=by rw [sq,AlgEquiv.mul_apply,ht,map_neg,ht,neg_neg]
  have hw:(f*t) (y^(2^m))=(t^d*f) (y^(2^m)):=by rw [map_pow,map_pow,e]
  rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,ht,map_neg,hf,hk,pow_mul,power_uniform h₂] at hw
  have hz:(2:Ω K)*y^(2^m)=0:=by linear_combination -hw
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hy) hz

theorem root_correct (hx:x≠0) (hy:y≠0) (e:(f*t) x=(t^d*f) x)
    (e':(f*t) y=(t^d*f) y)
    (hf:f (x^(2^m))= -(x^(2^m))) (hf':f (y^(2^m))=y^(2^m))
    (ht:t (y^(2^m))= -(y^(2^m))) (ht':t (x^(2^(m+1)))=x^(2^(m+1))) :
    ∀z:Ω K,z^(2^(m+1))=1→t z=z:=by
  have hd:=exponent_odd hy e' hf' ht
  have hz:=root_move hy ht
  have hv:(x/t x)^(2^(m+1))=1:=by
    rw [div_pow,←map_pow,ht',div_self (pow_ne_zero _ hx)]
  obtain ⟨i,_,hi⟩:=hz.eq_pow_of_pow_eq_one hv
  let w:=x*y^i
  have hw:w≠0:=mul_ne_zero hx (pow_ne_zero _ hy)
  have htw:t w=w:=by
    change t (x*y^i)=x*y^i
    rw [map_mul,map_pow,show t y=(t y/y)*y from (div_mul_cancel₀ _ hy).symm,
      mul_pow,hi,←mul_assoc,mul_comm (t x) (x/t x),div_mul_cancel₀ _ ((map_ne_zero t).mpr hx)]
  have hfw:f (w^(2^m))= -(w^(2^m)):=by
    unfold w
    rw [mul_pow,pow_right_comm y,map_mul,hf,map_pow,hf',neg_mul]
  have hh:=root_move hw hfw
  have htw':(f*t) w=(t^d*f) w:=by unfold w;rw [map_mul,map_mul,map_pow,map_pow,e,e']
  rw [AlgEquiv.mul_apply,htw,AlgEquiv.mul_apply] at htw'
  have ha:t (f w/w)=f w/w:=by
    apply odd_stays (m:=m+1) (by rw [hh.pow_eq_one,map_one]) hd
    rw [map_div₀,←htw',power_uniform htw]
  intro z h
  obtain ⟨j,_,hj⟩:=hh.eq_pow_of_pow_eq_one h
  rw [←hj,map_pow,ha]

theorem root_dilation (hy:y≠0) (e:(f*t) y=(t^d*f) y)
    (hf:f (y^(2^m))=y^(2^m)) (ht:t (y^(2^m))= -(y^(2^m)))
    (hs:∀z:Ω K,z^(2^(m+1))=1→t z=z):
    ∀z:Ω K,z^(2^(m+1))=1→f z=z^d:=by
  let ζ:=t y/y
  have hζ:=root_move hy ht
  have he:t y=ζ*y:=(div_mul_cancel₀ _ hy).symm
  have hζ':t ζ=ζ:=hs _ hζ.pow_eq_one
  have hpow (i:ℕ):(t^i) y=ζ^i*y:=by
    induction i with
    | zero=>rw [pow_zero,pow_zero,one_mul];rfl
    | succ i ih=>rw [pow_succ',AlgEquiv.mul_apply,ih,map_mul,map_pow,hζ',he,←mul_assoc,←pow_succ]
  have hμ:t (f y/y)=f y/y:=by
    apply hs
    rw [div_pow,←map_pow,pow_succ,pow_mul,map_pow,hf,div_self (pow_ne_zero _ (pow_ne_zero _ hy))]
  have hu:(t^d) (f y)=ζ^d*(f y):=by
    have h:=power_uniform hμ d
    rw [map_div₀,hpow] at h
    have h':=(div_eq_div_iff (show ζ^d*y≠0 by rw [←hpow];exact (map_ne_zero (t^d)).mpr hy) hy).mp h
    apply mul_right_cancel₀ hy
    rw [h'];ring
  rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,he,map_mul,hu] at e
  have ha:f ζ=ζ^d:=mul_right_cancel₀ ((map_ne_zero f).mpr hy) e
  intro z hz
  obtain ⟨i,_,hi⟩:=hζ.eq_pow_of_pow_eq_one hz
  change ζ^i=z at hi
  rw [←hi,map_pow,ha,pow_right_comm]

theorem local_generators (p:ℕ) [Fact p.Prime] (ho:p≠2)
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Finite Q]
    (q:Γ K→*Q) (hq:Loc q) (hp:IsPGroup 2 Q) (e:ℕ) :
    ∃(f t:Γ K) (d:ℕ), Odd d ∧
      (∀g:Γ K,∃i j:ℕ,q g=q t^i*q f^j) ∧
      q f*q t=q t^d*q f ∧
      ∀z:Ω K,z^(2^e)=1→f z=z^d ∧ t z=z:=by
  obtain ⟨A⟩:=true_spiral p K ho
  have hr:=true_rank p K ho
  have hq₀:Nat.card (voices (Γ K))=4:=by
    obtain ⟨u⟩:=voices_equiv (L:=K) (e:=MonoidHom.id (Γ K))
      continuous_id Function.bijective_id
    rw [Nat.card_congr u,←Nat.card_congr (squareEquiv K).toEquiv]
    exact DotsCurve.Tower.Binary.Branch.odd_count p K ho
  obtain ⟨t,d,x,y,gen,h,hx,hy,h₁,h₂,hfx,hfy,hty,htx⟩:=pair_visible A hr hq₀ e q hq hp
  rw [map_mul,map_mul,map_pow] at h
  refine ⟨A.f,t,d,exponent_odd hy h₂ hfy hty,gen,h,?_⟩
  have hs:=root_correct hx hy h₁ h₂ hfx hfy hty htx
  intro z hz
  have hz':z^(2^(e+1))=1:=by rw [pow_succ,pow_mul,hz,one_pow]
  exact ⟨root_dilation hy h₂ hfy hty hs z hz',hs z hz'⟩

#print axioms root_order
#print axioms root_move
#print axioms exponent_odd
#print axioms root_correct
#print axioms root_dilation
#print axioms local_generators
end DotsCT.Tame
end
