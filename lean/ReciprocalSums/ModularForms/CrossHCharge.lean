import ReciprocalSums.ModularForms.CrossHRation
import ReciprocalSums.PrincipalSeries.Bill

/-! A finite scalar test controls the loss in an arbitrary powered strict family. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
namespace Radial
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.CrossPrime.Triad.OddBound
open ReciprocalSums.Selmer (Γ Quad resGal)
open ReciprocalSums.ResidualRepresentations (outside)
open ReciprocalSums.EllipticCurves.Tower (Loc)
open Filter ReciprocalSums.DescentCohomology.First ReciprocalSums.DescentCohomology.Repair IntermediateField
open ReciprocalSums.Frobenius (AA)
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "O" => ℤ_[2]
open ReciprocalSums.DescentCohomology.Radial (speakers many_same)
section Compression
variable {K:Type} [Field K] [CharZero K] {α β:K} {e:ℕ}
    {V:Type} [CommRing V] [Algebra O V]

lemma fee_scalar (f:V→+Vect α β e) (c:O) (v:V) :
    f (c • v)=c • f v:=by
  let r:ℕ:=(PadicInt.toZModPow e c).val
  have h:c-(r:O)∈(Ideal.span {((2:ℕ):O)^e}:Ideal O):=by
    rw [←PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,map_natCast]
    exact sub_eq_zero.mpr (ZMod.natCast_zmod_val _).symm
  obtain ⟨t,ht⟩:=Ideal.mem_span_singleton.mp h
  rw [act_cap,←map_nsmul,←Nat.cast_smul_eq_nsmul (R:=O),←sub_eq_zero,←map_sub,
    ←sub_smul,show c-((PadicInt.toZModPow e c).val:O)=_ from ht,mul_smul,
    ←Nat.cast_pow,Nat.cast_smul_eq_nsmul,map_nsmul,stop]

def fee_linear (f:V→+Geom α β) (hf:∀x,(2:ℕ)^e • f x=0):V→ₗ[O]Vect α β e:=by
  let g:V→+Vect α β e:=
    { toFun:=fun x=>⟨f x,hf x⟩
      map_zero':=Subtype.ext (map_zero f)
      map_add':=fun x y=>Subtype.ext (map_add f x y) }
  exact { toFun:=g, map_add':=map_add g, map_smul':=fee_scalar g }

theorem fee_linear_inj (f g:V→+Geom α β) (hf:∀x,(2:ℕ)^e • f x=0)
    (hg:∀x,(2:ℕ)^e • g x=0) (h:fee_linear f hf=fee_linear g hg):f=g:=by
  apply AddMonoidHom.ext
  intro x
  exact congrArg Subtype.val (LinearMap.congr_fun h x)
end Compression

variable {n a k r e:ℕ} {S:Finset ℕ} {p:ArithmeticFiber n} {Q:Lens p}
    {K:IntermediateField ℚ AA} {α β:K} {F:K→+*ℚ_[2]}
    {ρ:Γ K→*K.fixingSubgroup} {s v:Γ K→ℕ} {ι J:Type}

def fixed_loss (Q:Lens p) (k:ℕ) (S:Finset ℕ) (α β:K) (a:ℕ):ℕ:=
  Nat.card (Vect α β a)^(Fintype.card (Q.Index k)*2^((S.card+1)*2))

theorem Strict.by_samples (hα:α≠0) (hm:β≠0) (hl:α≠β) (hk:0<k)
    {X:Tape α β (Q.raised k)}
    (hx:Strict α β s v (ReciprocalSums.ResidualRepresentations.outside ρ r S) F (Q.raised k) e X)
    {w:ScalarKer ρ r S F→Γ K}
    (hw:∀φ:ScalarKer ρ r S F,(∃g,φ.val g≠1)→φ.val (w φ)≠1)
    (h:∀φ,X (w φ)=0):X=0:=by
  by_contra hn
  obtain ⟨φ,ho,hs,he,hφ⟩:=hx.bit hα hm hl hk hn
  let f:ScalarKer ρ r S F:=⟨φ,ho,hs⟩
  exact hw f he (hφ _ (h f))

theorem charged_family [Fintype ι] [Fintype J] (hα:α≠0) (hm:β≠0) (hl:α≠β) (hk:0<k)
    (ht:Finite (ScalarKer ρ r S F))
    (hc:Nat.card (ScalarKer ρ r S F)≤2^((S.card+1)*2))
    {X:ι→Tape α β (Q.raised k)} (hi:Function.Injective X)
    (hx:∀i,Strict α β s v (ReciprocalSums.ResidualRepresentations.outside ρ r S) F (Q.raised k) e (X i))
    (q:ι→J) (hq:∀i j,q i=q j→(2:ℕ)^a • X i=(2:ℕ)^a • X j):
    Fintype.card ι≤Fintype.card J*2^fixed_loss Q k S α β a:=by
  letI:=Fintype.ofFinite (ScalarKer ρ r S F)
  letI:=finite_vectors hα hm hl a
  letI:=Fintype.ofFinite (Vect α β a)
  obtain ⟨w,hw⟩:=speakers ρ r S F
  obtain ⟨B⟩:=Q.register k
  choose f hf using fun z:Set.range q=>z.property
  let base:ι→ι:=fun i=>f ⟨q i,i,rfl⟩
  have hb (i:ι):q (base i)=q i:=hf ⟨q i,i,rfl⟩
  let Z:ι→Tape α β (Q.raised k):=fun i=>X i-X (base i)
  have hz (i:ι):Strict α β s v (ReciprocalSums.ResidualRepresentations.outside ρ r S) F (Q.raised k) e (Z i):=
    (hx i).difference (hx _)
  have hz' (i:ι) (g:Γ K) (x:Q.space k):(2:ℕ)^a • Z i g x=0:=by
    have h:(2:ℕ)^a • Z i=0:=by
      rw [show Z i=X i-X (base i) from rfl,smul_sub,hq (base i) i (hb i),sub_self]
    rw [←AddMonoidHom.nsmul_apply,←Pi.smul_apply,h];rfl
  let key (i:ι):J×(ScalarKer ρ r S F→Q.Index k→Vect α β a):=
    (q i,fun c l=>fee_linear (Z i (w c)) (hz' i (w c)) (B l))
  have hin:Function.Injective key:=by
    intro i j hij
    have he:q i=q j:=congrArg Prod.fst hij
    have he':base i=base j:=congrArg f (Subtype.ext he)
    have hZ:Z i=Z j:=by
      apply sub_eq_zero.mp
      apply ((hz i).difference (hz j)).by_samples hα hm hl hk hw
      intro c
      rw [Pi.sub_apply]
      apply sub_eq_zero.mpr
      apply fee_linear_inj _ _ (hz' i (w c)) (hz' j (w c))
      apply B.ext
      intro l
      exact congrFun (congrFun (congrArg Prod.snd hij) c) l
    apply hi
    have hX:=congrArg (· + X (base j)) hZ
    simpa only [Z,he',sub_add_cancel] using hX
  have hcard:=Fintype.card_le_of_injective key hin
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,←pow_mul] at hcard
  apply hcard.trans
  apply Nat.mul_le_mul_left
  have hc':Fintype.card (ScalarKer ρ r S F)≤2^((S.card+1)*2):=by
    rwa [←Nat.card_eq_fintype_card]
  apply le_trans (Nat.pow_le_pow_right (Fintype.card_pos (α:=Vect α β a))
    (Nat.mul_le_mul_left (Fintype.card (Q.Index k)) hc'))
  unfold fixed_loss
  rw [Nat.card_eq_fintype_card]
  exact Nat.lt_two_pow_self.le
theorem many_charged [Fintype ι] [Fintype J] (hα:α≠0) (hm:β≠0) (hl:α≠β) (hk:0<k)
    (ht:Finite (ScalarKer ρ r S F))
    (hc:Nat.card (ScalarKer ρ r S F)≤2^((S.card+1)*2))
    {X:ι→Tape α β (Q.raised k)} (hi:Function.Injective X)
    (hx:∀i,Strict α β s v (outside ρ r S) F (Q.raised k) e (X i))
    (q:ι→J) (t:ℕ)
    (h:Fintype.card J*t*2^fixed_loss Q k S α β a<Fintype.card ι):
    ∃j:J,∃z:Fin t→ι,(∀l,q (z l)=j) ∧
      Function.Injective (fun l=>(2:ℕ)^a • X (z l)):=by
  let f:=fun i=>(2:ℕ)^a • X i
  let P:=Set.range (fun i=>(q i,f i))
  letI:=Fintype.ofFinite P
  let b:ι→P:=fun i=>⟨_,i,rfl⟩
  have hb (i j:ι) (he:b i=b j):f i=f j:=congrArg (fun z:P=>z.val.2) he
  have hr:=charged_family (a:=a) hα hm hl hk ht hc hi hx b hb
  apply many_same q f t
  change Fintype.card J*t<Nat.card P
  rw [Nat.card_eq_fintype_card]
  exact lt_of_not_ge (fun hn=>h.not_ge (hr.trans (Nat.mul_le_mul_right _ hn)))


end Radial
end ReciprocalSums.CrossPrime.Triad

end
