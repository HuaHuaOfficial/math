import ReciprocalSums.Descent.QuadraticForms.Bridge
import ReciprocalSums.Descent.QuadraticForms.Field

/-! One exceptional dyadic place, with its whole double coset but
not the conjugate place, is allowed. The finite index condition is
on the actual restriction of the cocycle to U×U. We never require
the chosen finite quotient to contain a decomposition subgroup. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.Selmer Filter IntermediateField NumberField Fibre
open scoped Classical Topology

variable {H:Subgroup G} {a:G} {c:Function2} {q r:G→Scalar}

theorem cup_global (ho:IsOpen (H:Set G)) [NumberField (fixedField H)]
    [IsTotallyComplex (fixedField H)] (h:DefectZero (fixedField H))
    (hq:IsBit H q) (hr:IsBit H r) (hv:Away (missing H a) H (Cup q r)) :
    SplitOn H (Cup q r):=by
  obtain ⟨x,hx⟩:=char_eigen ho hq
  obtain ⟨y,hy⟩:=char_eigen ho hr
  apply (cup_norm_iff ho hq hr hx hy).mpr
  apply (norm_entry_iff hx hy).mpr
  apply Fibre.hasse h (entry_ne hx) (entry_ne hy) (spot (localCopy H dyad a))
  · intro p _ hp v
    obtain ⟨b,hb⟩:=exhaust (site p) (head v)
    have he:¬missing H a (site p) b:=fun e=>hp
      (congrArg (fun t:Nat.Primes=>t.val) (Option.some.inj e.1))
    apply zero_iff.mpr
    have hm:=verify_copy ho hq hr hx hy hv (site p) b he
    rw [hb] at hm
    exact hm
  intro v hn
  obtain ⟨b,hb⟩:=exhaust dyad (head v)
  have he:¬missing H a dyad b:=by
    intro e
    have ht:=same_corner e
    rw [hb] at ht
    exact hn ((realized v).symm.trans ht)
  apply zero_iff.mpr
  have hm:=verify_copy ho hq hr hx hy hv dyad b he
  rw [hb] at hm
  exact hm

theorem climb {Q:Type} [Group Q] [Finite Q] (hp:∃l:ℕ,Nat.card Q=2^l)
    (k:ℕ) (a:G) (c:Function2) (H:Subgroup G) (ho:IsOpen (H:Set G))
    [NumberField (fixedField H)] [IsTotallyComplex (fixedField H)]
    (h:DefectZero (fixedField H)) (hc:ClassOn H c) (hv:Away (missing H a) H c)
    (β:H→*Q) (hl:Loc β) (hz:∀u v:H,β u=1→β v=1→c u.val v.val=0)
    (hk:measure a β<k) : SplitOn H c:=by
  induction k generalizing H with
  | zero => exact (Nat.not_lt_zero _ hk).elim
  | succ k ih =>
    by_cases hn:∃x:H,β x≠1
    · obtain ⟨q,hq,⟨s,hs,he⟩,ha,hd⟩:=diminish ho hl hp hn hv hz
      have hO:=cut_open ho hq
      have : FiniteDimensional ℚ (fixedField (cut hq)):=fixed_finite hO
      letI : NumberField (fixedField (cut hq)):=NumberField.of_module_finite ℚ _
      obtain ⟨hcomp,hh⟩:=advance ho hq hs he h
      letI : IsTotallyComplex (fixedField (cut hq)):=hcomp
      refine from_quadratic hq hs he hc hv ?_ (fun r hr hv'=>cup_global ho h hq hr hv')
      refine ih (cut hq) hO hh (hc.on_subgroup (subcut hq)) ha
        (down β (subcut hq)) (down_loc _ hl) ?_ (lt_of_lt_of_le hd (Nat.le_of_lt_succ hk))
      intro u v hu hv'
      exact hz (Subgroup.inclusion (subcut hq) u) (Subgroup.inclusion (subcut hq) v) hu hv'
    push Not at hn
    refine ⟨fun _=>0,fun _=>Eventually.of_forall fun _=>rfl,?_⟩
    intro u hu v hv'
    simpa using hz ⟨u,hu⟩ ⟨v,hv'⟩ (hn _) (hn _)

theorem binary_hasse {d:ℚ} {χ:Quad ℚ} (hd:d<0) (hχ:Cuts d χ) (a:G)
    (c:Function2) (hl:Loc (fun z:G×G=>c z.1 z.2))
    (hc:∀σ∈Center.cutGroup χ,∀τ∈Center.cutGroup χ,∀υ∈Center.cutGroup χ,
      c σ τ+c (σ*τ) υ=c τ υ+c σ (τ*υ))
    (hp:∃U:Subgroup (Center.cutGroup χ), IsOpen (U:Set (Center.cutGroup χ)) ∧
      U.Normal ∧ (∃k:ℕ,U.index=2^k) ∧ ∀σ∈U,∀τ∈U,c σ.val τ.val=0)
    (hv:Away (missing (Center.cutGroup χ) a) (Center.cutGroup χ) c) :
    SplitOn (Center.cutGroup χ) c:=by
  let H:=Center.cutGroup χ
  have ho:=Center.cut_open χ
  have : FiniteDimensional ℚ (fixedField H):=fixed_finite ho
  letI : NumberField (fixedField H):=NumberField.of_module_finite ℚ _
  obtain ⟨hcomp,h⟩:=start hd hχ
  letI : IsTotallyComplex (fixedField H):=hcomp
  obtain ⟨U,hU,hn,⟨k,hk⟩,hz⟩:=hp
  letI : U.Normal:=hn
  have hf:Nat.card (H ⧸ U)=2^k:=hk
  letI : Finite (H ⧸ U):=Nat.finite_of_card_ne_zero (hf.symm ▸ pow_ne_zero k (by decide))
  let β:H→*(H ⧸ U):=QuotientGroup.mk' U
  refine climb ⟨k,hf⟩ (measure a β+1) a c H ho h ⟨hl,hc⟩ hv β (digit_of_open U hU)
    ?_ (Nat.lt_succ_self _)
  exact fun u v hu hv'=>hz u ((QuotientGroup.eq_one_iff u).mp hu) v
    ((QuotientGroup.eq_one_iff v).mp hv')

end ReciprocalSums.EllipticCurves.Tower.Binary
