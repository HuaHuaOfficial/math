import ReciprocalSums.Descent.QuadraticPairs.Grid
import ReciprocalSums.Arithmetic.HOne
import ReciprocalSums.Arithmetic.Coboundary

/-! The elementary odd-place Kummer test. We do not assume good reduction.
For the two pairs of close roots we first work on the kernel of two
quadratic signs.  Summing the two conjugates at each step costs just 4. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Odd
open ReciprocalSums.EllipticCurves ReciprocalSums.Diophantine.Cover ReciprocalSums.Selmer Filter Finset IsUltrametricDist WeierstrassCurve
open scoped Classical Topology
variable {p:ℕ} [hp:Fact p.Prime]
variable {a:(PadicAlgCl p)} {m:ℚ_[p]}
variable {P Q:Geom m} {U:Subgroup (Γ ℚ_[p])} {e:ℕ}

/-- No radius strictly between the two root distances. -/
def Exterior (x d:(PadicAlgCl p)) : Prop:=
  ¬(‖d‖<‖x‖ ∧ ‖x‖<1) ∧ ¬(1<‖x‖ ∧ ‖x‖<‖d‖)

theorem far {u v:(PadicAlgCl p)} (h:‖v‖<‖u‖) : ‖u-v‖=‖u‖:=by
  apply le_antisymm
  · have hh:=norm_add_le_max u (-v)
    rwa [←sub_eq_add_neg,norm_neg,max_eq_left h.le] at hh
  have hh:=norm_add_le_max (u-v) v
  rw [sub_add_cancel,le_max_iff] at hh
  exact hh.resolve_right (not_le.mpr h)

theorem safe_root {x y z d c a w:(PadicAlgCl p)} {g:(Γ ℚ_[p])} (ho:p≠2) (hg:Gentle (p:=p) g)
    (hw:w^2=c) (hn:‖d‖=‖c‖) (hc:c≠0) (ha:‖a‖=1)
    (hf:g w=w) (hx:g x=x) (hy:g y=y)
    (he:y^2=x*(x-a)*(x-d)) (hh:Exterior x d)
    (hz:z^2=adjusted c x) : g z=z:=by
  have hf':g (z^2)=z^2:=by
    rw [hz,adjusted,←hw]
    split
    · rw [map_pow,hf]
    exact hx
  suffices ∃v:(PadicAlgCl p),g v=v ∧ ‖v‖^2=‖z‖^2 by
    obtain ⟨v,hv,hn⟩:=this
    exact close_fix ho hg hv ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _)
      (by decide : (2:ℕ)≠0)).mp hn) hf'
  rw [←norm_pow z,hz,adjusted]
  split
  · exact ⟨w,hf,by rw [←norm_pow,hw]⟩
  rename_i hx'
  by_cases h₁:‖x‖=1
  · exact ⟨1,map_one _,by rw [norm_one,one_pow,h₁]⟩
  by_cases h₂:‖x‖=‖d‖
  · exact ⟨w,hf,by rw [←norm_pow,hw,←hn,h₂]⟩
  rcases lt_or_gt_of_ne h₁ with h|h
  · have hxd:‖x‖<‖d‖:=(not_lt.mp fun ht=>hh.1 ⟨ht,h⟩).lt_of_ne h₂
    refine ⟨y/w,by rw [map_div₀,hy,hf],?_⟩
    rw [norm_div,div_pow,←norm_pow,←norm_pow,hw,he,norm_mul,norm_mul,
      norm_sub_rev x a,far (h.trans_eq ha.symm),ha,norm_sub_rev x d,far hxd,hn,
      mul_one,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hc)]
  have hdx:‖d‖<‖x‖:=(not_lt.mp fun ht=>hh.2 ⟨h,ht⟩).lt_of_ne (Ne.symm h₂)
  refine ⟨y/x,by rw [map_div₀,hy,hx],?_⟩
  rw [norm_div,div_pow,←norm_pow,he,norm_mul,norm_mul,far (ha.trans_lt h),far hdx,
    ←sq,mul_comm (‖x‖^2),mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hx'))]

def Clear (m:ℚ_[p]) : Geom m→Prop
  | .zero=>True
  | .some u _ _=>Exterior u (ι ℚ_[p] m) ∧ Exterior (u-1) (ι ℚ_[p] m-1)

theorem clear_half {g:(Γ ℚ_[p])} (ho:p≠2) (hg:Gentle (p:=p) g) (hm:m≠0) (hl:m≠1)
    (hc:Clear m P) (hs:ReciprocalSums.Selmer.act m g P = P) (hd:Q+Q = P)
    {a b:(PadicAlgCl p)} (ha:a^2=ι ℚ_[p] m) (hb:b^2=1-ι ℚ_[p] m) (hga:g a=a) (hgb:g b=b) :
    ReciprocalSums.Selmer.act m g Q = Q:=by
  have hs':ReciprocalSums.Selmer.act m g (Q+Q)=Q+Q:=by rw [hd,hs]
  suffices g (roots Q).1=(roots Q).1 ∧ g (roots Q).2=(roots Q).2 by
    have r:=(roots_action_iff hm hl Q g hs' 1 1).mpr
      (by simp only [sign_one,one_mul];exact this)
    rw [geomTor,(torsion_eq_zero _ _).mpr ⟨rfl,rfl⟩,add_zero] at r
    exact r
  obtain ⟨h₁,h₂⟩:=roots_sq Q
  rw [hd] at h₁ h₂
  cases P with
  | zero =>
    have hn:=geom_fixed_of_two hm hl Q hd g
    exact Prod.mk.inj ((roots_act g Q).symm.trans (congrArg roots hn))
  | some x y hxy =>
    rw [act_some,Affine.Point.some.injEq] at hs
    have hy:=equation.mp hxy.1
    change Exterior x (ι ℚ_[p] m) ∧ Exterior (x-1) (ι ℚ_[p] m-1) at hc
    constructor
    · exact safe_root ho hg ha rfl (emb_zero hm) norm_one hga hs.1 hs.2 hy hc.1 h₁
    refine safe_root ho hg hb (norm_sub_rev _ _) (sub_ne_zero.mpr (emb_one hl).symm)
      (show ‖(-1:(PadicAlgCl p))‖=1 by rw [norm_neg,norm_one]) hgb
      (by rw [map_sub,hs.1,map_one]) hs.2 ?_ hc.2 h₂
    rw [hy]
    ring

def FixedAt (U:Subgroup (Γ ℚ_[p])) (P:Geom m):Prop:=∀ g : Γ ℚ_[p], g ∈ U → ReciprocalSums.Selmer.act m g P = P

def Lift (U:Subgroup (Γ ℚ_[p])) (e:ℕ) (P:Geom m):Prop:=
  ∃Q:Geom m,(2:ℕ)^e • Q = P ∧ FixedAt (p:=p) (m:=m) U Q

def cut (U:Subgroup (Γ ℚ_[p])) (a:(PadicAlgCl p)) : Subgroup (Γ ℚ_[p]):=U ⊓ MulAction.stabilizer (Γ ℚ_[p]) a

lemma FixedAt.smul (h:FixedAt (p:=p) (m:=m) U P) (l:ℕ):FixedAt (p:=p) (m:=m) U (l • P):=by
  intro g hg
  change ReciprocalSums.Selmer.actHom m g (l • P)=_
  rw [map_nsmul,show ReciprocalSums.Selmer.actHom m g P = P from h g hg]

theorem Lift.ascend (ha:∀ g:(Γ ℚ_[p]), g ∈ U → g (a^2)=a^2) (hs:FixedAt (p:=p) (m:=m) U P)
    (h:Lift (p:=p) (m:=m) (cut U a) e P):Lift (p:=p) (m:=m) U e ((2:ℕ) • P):=by
  obtain ⟨Q,hQ,hq⟩:=h
  by_cases he:∀ g:(Γ ℚ_[p]), g ∈ U → g a=a
  · refine ⟨(2:ℕ) • Q,by rw [smul_comm,hQ],?_⟩
    exact (show FixedAt (p:=p) (m:=m) U Q from fun g hg=>hq g ⟨hg,he g hg⟩).smul _
  push Not at he
  obtain ⟨t,ht,ht'⟩:=he
  have flip (g:(Γ ℚ_[p])) (hg:g∈U):g a=a ∨ g a= -a:=
    sq_eq_sq_iff_eq_or_eq_neg.mp ((map_pow g a 2).symm.trans (ha g hg))
  have hneg: t a= -a:=(flip t ht).resolve_left ht'
  have hg (z:(Γ ℚ_[p])) (hz:z∈U) (hv:z a= -a):ReciprocalSums.Selmer.act m z Q=ReciprocalSums.Selmer.act m t Q:=by
    have hfix:(t⁻¹*z) a=a:=by
      rw [AlgEquiv.mul_apply,hv,←hneg]
      exact t.symm_apply_apply _
    have hc:=hq _ ⟨U.mul_mem (U.inv_mem ht) hz,hfix⟩
    have hd:=congrArg (ReciprocalSums.Selmer.act m t) hc
    rwa [←act_mul,mul_inv_cancel_left] at hd
  refine ⟨Q+ReciprocalSums.Selmer.act m t Q,?_,?_⟩
  · change (2:ℕ)^e • (Q+ReciprocalSums.Selmer.actHom m t Q)=_
    rw [smul_add,←map_nsmul,hQ,show ReciprocalSums.Selmer.actHom m t P = P from hs t ht,two_smul]
  intro g hgu
  rw [act_add,←act_mul]
  rcases flip g hgu with hg'|hg'
  · rw [hq g ⟨hgu,hg'⟩,hg (g*t) (U.mul_mem hgu ht) (by
      rw [AlgEquiv.mul_apply,hneg,map_neg,hg'])]
  rw [hg g hgu hg',hq (g*t) ⟨U.mul_mem hgu ht,show (g*t) a=a by
    rw [AlgEquiv.mul_apply,hneg,map_neg,hg',neg_neg]⟩,add_comm]

def Smooth (m:ℚ_[p]) (R:Geom m→Prop) : Prop:=
  (∀P,R P→Clear m P) ∧ ∀P,R P→∃Q:Geom m,Q+Q = P ∧ R Q

theorem smooth_divide (ho:p≠2) (hm:m≠0) (hl:m≠1) (hu:∀ g:(Γ ℚ_[p]), g ∈ U → Gentle (p:=p) g)
    {R:Geom m→Prop} (hr:Smooth m R) (hs:FixedAt (p:=p) (m:=m) U P) (htop:R P) (e:ℕ):
    Lift (p:=p) (m:=m) U e ((4:ℕ) • P):=by
  obtain ⟨a,ha⟩:=IsAlgClosed.exists_pow_nat_eq (ι ℚ_[p] m) (show 0<(2:ℕ) by decide)
  obtain ⟨b,hb⟩:=IsAlgClosed.exists_pow_nat_eq (1-ι ℚ_[p] m) (show 0<(2:ℕ) by decide)
  let V:=cut U a
  let W:=cut V b
  have base:∀n:ℕ,∀T:Geom m,R T→FixedAt (p:=p) (m:=m) W T→Lift (p:=p) (m:=m) W n T:=by
    intro n
    induction n with
    | zero=>exact fun T _ h=>⟨T,by simp,h⟩
    | succ n ih=>
      intro T ht ht'
      obtain ⟨S,hS,hR⟩:=hr.2 T ht
      have hV:FixedAt (p:=p) (m:=m) W S:=fun g hg=>clear_half ho (hu g hg.1.1) hm hl
        (hr.1 T ht) (ht' g hg) hS ha hb hg.1.2 hg.2
      obtain ⟨Q,hQ,hq⟩:=ih S hR hV
      exact ⟨Q,by rw [pow_succ',mul_smul,hQ,two_smul,hS],hq⟩
  have hv:FixedAt (p:=p) (m:=m) V P:=fun g hg=>hs g hg.1
  have h₀:=base e P htop (fun g hg=>hv g hg.1)
  have h₁:=h₀.ascend (a:=b) (U:=V) (fun g _=>by rw [hb,map_sub,map_one,g.commutes]) hv
  have h₂:=h₁.ascend (a:=a) (U:=U) (fun g _=>by rw [ha,g.commutes]) (hs.smul _)
  rw [←mul_smul] at h₂
  exact h₂

end ReciprocalSums.EllipticCurves.Tower.Binary.Odd
end
