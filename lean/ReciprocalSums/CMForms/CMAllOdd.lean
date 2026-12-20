import ReciprocalSums.CMForms.CMSplitRow
import ReciprocalSums.KummerTheory.Fixed

/-! At an odd residual place a cyclic Landen chain consists
of units t and 1+t. Reversing the chain and inverting all the t's gives
the same recurrence, so a pole is ruled out by the same proof as a zero. -/
set_option autoImplicit false
set_option maxHeartbeats 480000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
open ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.CM
variable {K:Type} [Field K] {ρ:ZI→+*K} {x y:AA} {u:K} {d:ℕ}

def Jump (x y:AA) : Prop := y^2=x*(16*(1+x)*(1+y))

theorem Jump.reverse (hj:Jump x y) (hx:x≠0) (hy:y≠0) : Jump y⁻¹ x⁻¹ := by
  unfold Jump at *
  field_simp
  linear_combination hj

theorem sp_sixteen (ρ:ZI→+*K) : Sp ρ 16 16 := by
  have h:Sp ρ 2 2:=by simpa only [one_add_one_eq_two] using (Sp.one ρ).add (Sp.one ρ)
  have g:=h.mul h
  convert g.mul g using 1 <;>norm_num

variable {ℓ:ℕ} [Fact ℓ.Prime] [CharP K ℓ]

include ℓ

theorem Jump.finite (hj:Jump x y) (hy:y≠0) (hs:Sp ρ x u) :
    ∃v:K,Sp ρ y v ∧ v^2=u*(16*(1+u)*(1+v)) := by
  have hm:Sp ρ (x*(16*(1+x))) (u*(16*(1+u))) :=
    hs.mul ((sp_sixteen ρ).mul ((Sp.one ρ).add hs))
  have ht:∃v:K,Sp ρ y v := by
    rcases valuation (ℓ:=ℓ) ρ y with h|h
    · exact mem_store.mp h
    obtain ⟨v,hv⟩:=mem_store.mp h
    by_cases hb:v=0
    · subst v
      have he := (hm.mul ((Sp.one ρ).add hv)).mul hv
      have hh:x*(16*(1+x))*(1+y⁻¹)*y⁻¹=1:=by
        unfold Jump at hj
        field_simp
        linear_combination -hj
      rw [hh,mul_zero] at he
      exact (zero_ne_one (he.unique (Sp.one ρ))).elim
    exact ⟨v⁻¹,by simpa only [inv_inv] using hv.inv hb⟩
  obtain ⟨v,hv⟩:=ht
  refine ⟨v,hv,?_⟩
  have he := hv.mul hv
  unfold Jump at hj
  rw [←sq,←sq,hj] at he
  exact he.unique (hs.mul (((sp_sixteen ρ).mul ((Sp.one ρ).add hs)).mul ((Sp.one ρ).add hv)))

theorem Jump.drop (hj:Jump x y) (hy:y≠0) (hz:Sp ρ x 0) (h₁:(16:K)≠0) :
    Sp ρ y 0 ∧ Sp ρ (x/y) 0 := by
  obtain ⟨v,hs,he⟩:=hj.finite (ℓ:=ℓ) hy hz
  rw [zero_mul] at he
  have hv:v=0:=sq_eq_zero_iff.mp he
  subst v
  refine ⟨hs,?_⟩
  have hh:=((sp_sixteen ρ).mul ((Sp.one ρ).add hz)).mul ((Sp.one ρ).add hs)
  rw [add_zero,mul_one,mul_one] at hh
  have hq:=spDiv hs hh h₁
  rw [zero_div] at hq
  have hu:=UnitAt.ne (show UnitAt ρ (16*(1+x)*(1+y)) from ⟨16,h₁,hh⟩)
  have hb:x/y=y/(16*(1+x)*(1+y)) := by
    rw [div_eq_div_iff hy hu,←sq]
    exact hj.symm
  rwa [hb]

theorem no_cycle_zero (f:ℕ→AA) (hd:0<d) (hp:f d=f 0) (hn:∀i,f i≠0)
    (hj:∀i,i<d→Jump (f i) (f (i+1))) (h₁:(16:K)≠0) : ¬Sp ρ (f 0) 0 := by
  intro hz
  have hv (i:ℕ) (hi:i≤d) : Sp ρ (f i) 0 ∧ (0 < i → Sp ρ (f 0/f i) 0) := by
    induction i with
    | zero => exact ⟨hz,fun h=>False.elim (Nat.lt_irrefl _ h)⟩
    | succ i ih =>
      obtain ⟨hu,ht⟩:=ih (by omega)
      obtain ⟨hy,hq⟩:=(hj i hi).drop (ℓ:=ℓ) (hn _) hu h₁
      refine ⟨hy,fun _=>?_⟩
      by_cases hi':i=0
      · subst i; exact hq
      have he:=(ht (Nat.pos_of_ne_zero hi')).mul hq
      rwa [div_mul_div_cancel₀ (hn i),mul_zero] at he
  have hg:=(hv d le_rfl).2 hd
  rw [hp,div_self (hn 0)] at hg
  exact zero_ne_one (hg.unique (Sp.one ρ))

theorem cycle_units (f:ℕ→AA) (hd:0<d) (hp:f d=f 0) (hn:∀i,f i≠0)
    (hj:∀i,Jump (f i) (f (i+1))) (hℓ:2<ℓ) :
    UnitAt ρ (f 0) ∧ UnitAt ρ (1+f 0) := by
  have h₂:(2:K)≠0 := by
    simpa only [Nat.cast_ofNat] using
      (show ((2:ℕ):K)≠0 from fun he=>not_le.mpr hℓ (Nat.le_of_dvd (by decide : 0<2)
        ((CharP.cast_eq_zero_iff K ℓ 2).mp he)))
  have h₁:(16:K)≠0:=by rw [show (16:K)=2^4 by norm_num];exact pow_ne_zero _ h₂
  have hz : ¬Sp ρ (f 0) 0 :=no_cycle_zero (ℓ:=ℓ) f hd hp hn (fun i _=>hj i) h₁
  have hz' : ¬Sp ρ (f 0)⁻¹ 0:=by
    let g:=fun i:ℕ=>(f (d-i))⁻¹
    have hs:g d=g 0:=by simp only [g,tsub_self,tsub_zero,hp]
    have hv:∀i,i<d→Jump (g i) (g (i+1)):=by
      intro i hi
      have ht:=(hj (d-(i+1))).reverse (hn _) (hn _)
      rw [show d-(i+1)+1=d-i by omega] at ht
      exact ht
    simpa only [g,tsub_zero,hp] using
      (no_cycle_zero (ℓ:=ℓ) (ρ:=ρ) g hd hs (fun _=>inv_ne_zero (hn _)) hv h₁)
  have h₀:UnitAt ρ (f 0):=by
    rcases valuation (ℓ:=ℓ) ρ (f 0) with h|h
    · obtain ⟨v,hv⟩:=mem_store.mp h
      exact ⟨v,fun e=>hz (e ▸ hv),hv⟩
    obtain ⟨v,hv⟩:=mem_store.mp h
    exact ⟨v⁻¹,inv_ne_zero (fun e=>hz' (e ▸ hv)),
      by simpa only [inv_inv] using hv.inv (fun e=>hz' (e ▸ hv))⟩
  obtain ⟨u,hu,hx⟩:=h₀
  refine ⟨⟨u,hu,hx⟩,1+u,?_,(Sp.one ρ).add hx⟩
  intro hu'
  obtain ⟨v,hv,he⟩:=(hj 0).finite (ℓ:=ℓ) (hn _) hx
  rw [hu',mul_zero,zero_mul,mul_zero] at he
  have hv':v=0:=sq_eq_zero_iff.mp he
  subst v
  have hg (i:ℕ) (hi:i≤d-1) : Sp ρ (f (i+1)) 0 := by
    induction i with
    | zero => exact hv
    | succ i ih => exact ((hj (i+1)).drop (ℓ:=ℓ) (hn _) (ih (by omega)) h₁).1
  have hm:=hg (d-1) le_rfl
  rw [Nat.sub_add_cancel hd,hp] at hm
  exact hz hm

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end

/-! Use the actual oriented closed chain of the two split
axes at 2, not an arbitrary Legendre marking or a supplied good model. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
open Return Return.Landing ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Analytic.Transfer
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open scoped Classical nonZeroDivisors
variable {A:Type} [CommRing A] {p N k t:ℕ} {f:Form p N}
   {o:Oriented A f} {e:A→+*ℤ_[2]} {π:A→+*ZMod N} {χ:Quad ℚ}
   {I J P:Ideal A} {H:AddSubgroup A} {L:PeriodPair} {a b:ℂ}
   {ιc:AA→+*ℂ} {m:ℚ} {c d u v:A}
   {h:Principal o L} {B:ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L a b}
   {g:GI} {R:Motion h B (ιc.comp g.toRingHom)}

open ReciprocalSums.QuadraticOrders Ideal Lambda

theorem algebraic_value (ιc:AA→+*ℂ) (z:ℂ) (he:IsIntegral ℚ z) :
    ∃t:AA,ιc t=z:=by
  obtain ⟨p,hp,hz⟩:=he
  have hh:ιc.comp (algebraMap ℚ AA)=algebraMap ℚ ℂ:=Subsingleton.elim _ _
  change z∈ιc.range
  apply (IsAlgClosed.splits (p.map (algebraMap ℚ AA))).mem_range_of_isRoot
    (Polynomial.map_ne_zero hp.ne_zero)
  rw [Polynomial.map_map,hh,Polynomial.IsRoot,Polynomial.eval_map]
  exact hz

theorem clean_chain (ιc:AA→+*ℂ) (z:ℕ→ℂ) (h₀:∀n,z n≠0)
    (h₁:∀n,z n≠1) (h:∀n,WP.Link (WP.tr (z n)) (WP.tr (z (n+1))))
    {d:ℕ} (hd:0<d) (hp:z d=z 0) {β:AA} (he:ιc β=z 0)
    {ℓ:ℕ} [Fact ℓ.Prime] (hℓ:2<ℓ) {K:Type} [Field K] [CharP K ℓ]
    (ρ:ZI→+*K) : ReciprocalSums.EllipticCurves.CM.Clean ρ β := by
  have hv (n:ℕ) : WP.tr (z n)≠0:=div_ne_zero (h₀ _) (sub_ne_zero.mpr (h₁ _).symm)
  have hi (n:ℕ) : IsIntegral ℚ (WP.tr (z n)):=by
    induction n with
    | zero => exact WP.link_cycle (fun i=>WP.tr (z i)) h hd (congrArg WP.tr hp) (hv 0)
    | succ n ih => exact (h n).integral ℚ ih
  choose f hf using fun n=>algebraic_value ιc _ (hi n)
  have hj (i:ℕ) : Jump (f i) (f (i+1)):=by
    unfold Jump
    apply ιc.injective
    simp only [map_mul,map_pow,map_ofNat,map_add,map_one,hf]
    exact h i
  have hz:f d=f 0:=ιc.injective (by rw [hf,hf,hp])
  have hn (i:ℕ) : f i≠0:=fun e=>hv i (by rw [←hf,e,map_zero])
  obtain ⟨hs,ht⟩:=cycle_units (ρ:=ρ) f hd hz hn hj hℓ
  have ha:1-β≠0:=sub_ne_zero.mpr (fun e=>h₁ 0 (by rw [←he,←e,map_one]))
  have hb:f 0=β/(1-β):=ιc.injective (by rw [hf,map_div₀,map_sub,map_one,he,WP.tr])
  have hu:1+f 0=(1-β)⁻¹:=by rw [hb];field_simp;ring
  have hu':1-β=(1+f 0)⁻¹:=by rw [hu,inv_inv]
  have ht':ReciprocalSums.EllipticCurves.CM.UnitAt ρ (1-β):=by rw [hu'];exact ht.inv
  refine ⟨?_,ht'⟩
  have hs':=hs.mul ht'
  rwa [hb,div_mul_cancel₀ _ ha] at hs'

variable [IsDedekindDomain A] [Ring.HasFiniteQuotients A] [CharZero A]
    [Fact p.Prime] [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    [Fintype (ClassGroup A)]

theorem clean_frame (o:Oriented A f) (S:DyadicAt p π) (hm:p%8=7) (ιc:AA→+*ℂ) :
    ∃L:PeriodPair,∃a b:ℂ,Principal o L ∧ ∃B:ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L a b,
    ∀(ℓ:ℕ)[Fact ℓ.Prime],2<ℓ→∀(K:Type)[Field K][CharP K ℓ](ρ:ZI→+*K),
    ReciprocalSums.EllipticCurves.CM.Clean ρ B.μ:=by
  let I : (Ideal A)⁰ := 1
  let J := Dyadic.prime (1-S.ω)
  let W := dyadic S.ω
  let T := fun n : ℕ => I * J^n
  have hj : J.val⊔W=⊤ := (sup_comm _ _).trans (dyadic_sup _)
  have hw : J.val*W=span {(2:A)} :=
    (mul_comm _ _).trans (dyadic_mul (omega_even hm S.root S.half))
  obtain ⟨h₁,h₂⟩ := dyadic_norm (Fact.out : p.Prime) hm S.root S.half
  choose a ha using fun n => axis o (T n) J.val W h₂ h₁ hw
  choose b hb using fun n => axis o (T n) W J.val h₁ h₂ ((mul_comm _ _).trans hw)
  let f := fun n => WP.lam (lat o (T n)) (a n) (b n)
  have hn (n : ℕ) : WP.Link (WP.tr (f n)) (WP.tr (f (n+1))) := by
    have hT : T (n+1)=T n*J := by unfold T;rw [pow_succ,mul_assoc]
    unfold f
    rw [hT]
    exact next (ha n) (hb n) (hT ▸ ha (n+1)) (hT ▸ hb (n+1)) hj hw
  let d := Fintype.card (ClassGroup A)
  have hy : S.y≠0 :=
    right_ne_zero_of_mul (show S.α*S.y≠0 from by rw [S.norm];exact pow_ne_zero _ (by norm_num))
  have hi : T 0=I := by simp [T]
  have he : (T d).val=span {S.y}*(T 0).val := by
    rw [hi,mul_comm]
    change I.val * dyadic (1-S.ω)^d = _
    rw [S.dual]
  have hp : f d=f 0 := again (ha 0) (hb 0) (ha d) (hb d) hj hw hy he
  have h₀ (i:ℕ) : WP.Mark (lat o (T i)) (a i) (b i) := mk_mark (ha i) (hb i) hj hw
  have h₁ (i:ℕ) : f i≠0:=(h₀ i).nz
  have h₂ (i:ℕ) : f i≠1:=(h₀ i).no
  have hc := WP.cycle_lam (f:=f) hn Fintype.card_pos hp (h₁ 0) (h₂ 0)
  obtain ⟨B⟩:=ReciprocalSums.ComplexMultiplication.Analytic.realize ιc (h₀ 0) hc
  refine ⟨lat o (T 0),a 0,b 0,?_,B,fun _ _ hℓ _ _ _ ρ=>
    clean_chain ιc f h₁ h₂ hn Fintype.card_pos hp B.eq hℓ ρ⟩
  intro z
  rw [lat_iff o (T 0),hi]
  constructor
  · rintro ⟨x,_,hx⟩
    exact ⟨x,hx⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x,by change x∈(1:Ideal A);simp,rfl⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end
