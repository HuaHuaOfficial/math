import ReceiverDuoSource
import DotsPulseVault

/-! CP3923–3955. Finite index over the real primary quotient, with
no second copy of the Euler factor. Translate a scalar functional by
the duals of a separated set. All translates remain disjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace DotsCT.Pass
open DotsCurve.Tower.Binary.Duo Module Finset
open scoped Classical
local notation "O" => ℤ_[2]
variable {V:Type} [CommRing V] [Algebra O V]
    {J:Type} [Fintype J] (M:Dial J V) {e:ℕ}

def tune (e:ℕ) (v:V) : V→+ZMod (2^e):=
  AddMonoidHom.mk' (fun x=>PadicInt.toZModPow e (M.coeff (v*x))) (by
    intro x y
    rw [mul_add,map_add,map_add])

theorem any_scalar (f:V→+ZMod (2^e)) (c:O) (v:V) :
    f (c • v)=(PadicInt.toZModPow e c).val • f v:=by
  let n:ℕ:=(PadicInt.toZModPow e c).val
  have h:c-(n:O)∈(Ideal.span {((2:ℕ):O)^e}:Ideal O):=by
    rw [←PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,map_natCast]
    exact sub_eq_zero.mpr (ZMod.natCast_zmod_val _).symm
  obtain ⟨t,ht⟩:=Ideal.mem_span_singleton.mp h
  change f (c • v)=n • f v
  rw [←map_nsmul,←Nat.cast_smul_eq_nsmul (R:=O),←sub_eq_zero,←map_sub,←sub_smul,ht,
    mul_smul,←Nat.cast_pow,Nat.cast_smul_eq_nsmul,map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul]

theorem basis_test (b:Basis J O V) {f g:V→+ZMod (2^e)} (h:∀j,f (b j)=g (b j)):f=g:=by
  apply AddMonoidHom.ext
  intro x
  rw [←b.sum_repr x,map_sum,map_sum]
  exact Finset.sum_congr rfl fun j _=>by rw [any_scalar,any_scalar,h]

theorem perfect_tune {v:V} (h:∀x,tune M e v x=0): (2:V)^e∣v:=by
  have hh (i:J):(2:O)^e∣M.b.repr v i:=by
    rw [←Ideal.mem_span_singleton,show (2:O)=((2:ℕ):O) by norm_num,
      ←PadicInt.ker_toZModPow,RingHom.mem_ker,←M.coefficient]
    exact h _
  rw [←M.b.sum_repr v]
  refine Finset.dvd_sum fun j _=>?_
  obtain ⟨w,hw⟩:=hh j
  rw [hw,Algebra.smul_def,map_mul,map_pow,map_ofNat,mul_assoc]
  exact dvd_mul_right _ _

include M
theorem scalar_count (U:Finset V) (B:Finset (V→+ZMod (2^e))) (w:V)
    (hs:∀x∈U,∀y∈U,(2:V)^e∣(x-y)*w→x=y)
    (ht:∀f∈B,∀x,f (w*x)=0):
    U.card*B.card≤2^(e*Fintype.card J):=by
  let enc (z:U×B) (j:J):=(z.2.val+tune M e z.1.val) (M.b j)
  have hi:Function.Injective enc:=by
    rintro ⟨⟨u,hu⟩,⟨f,hf⟩⟩ ⟨⟨v,hv⟩,⟨g,hg⟩⟩ ht'
    have h:f+tune M e u=g+tune M e v:=basis_test M.b (congrFun ht')
    have huv:u=v:=by
      apply hs u hu v hv
      apply perfect_tune M
      intro x
      have hh:=DFunLike.congr_fun h (w*x)
      rw [AddMonoidHom.add_apply,AddMonoidHom.add_apply,ht _ hf,ht _ hg,zero_add,zero_add] at hh
      change PadicInt.toZModPow e (M.coeff ((u-v)*w*x))=0
      rw [mul_assoc,sub_mul,map_sub,map_sub,sub_eq_zero]
      exact hh
    subst v
    have hfg:f=g:=add_right_cancel h
    subst g
    rfl
  have hr:=Fintype.card_le_of_injective enc hi
  rwa [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_fun,ZMod.card,
      ←pow_mul] at hr

theorem label_count {w:V} {r c:ℕ} (hr:r≤Fintype.card J)
    (U:Finset V) (hU:2^((e-c)*r)≤U.card)
    (hs:∀x∈U,∀y∈U,(2:V)^e∣(x-y)*w→x=y)
    {ι:Type} [Finite ι] (z:ι→V→+ZMod (2^e)) (hz:∀i x,z i (w*x)=0):
    ∃q:ι→Fin (2^(e*(Fintype.card J-r)+c*r)),∀i j,q i=q j→z i=z j:=by
  let _:=Fintype.ofFinite ι
  let B:=Finset.univ.image z
  have hB:∀f∈B,∀x,f (w*x)=0:=by
    intro f hf
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hf
    exact hz i
  have h₀: 2^((e-c)*r)*B.card≤2^(e*Fintype.card J):=
    (Nat.mul_le_mul_right _ hU).trans (scalar_count M U B w hs hB)
  have h₁:e*Fintype.card J≤(e-c)*r+(e*(Fintype.card J-r)+c*r):=by
    rw [Nat.mul_sub,Nat.sub_mul]
    have:=Nat.mul_le_mul_left e hr
    omega
  have h₂:=h₀.trans (Nat.pow_le_pow_right (by decide) h₁)
  rw [pow_add] at h₂
  have hcard:Fintype.card B≤Fintype.card (Fin (2^(e*(Fintype.card J-r)+c*r))):=by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact Nat.le_of_mul_le_mul_left h₂ (by positivity)
  obtain ⟨f⟩:=Function.Embedding.nonempty_of_card_le hcard
  exact ⟨fun j=>f ⟨z j,mem_image_of_mem z (mem_univ j)⟩,
    fun i j h=>congrArg Subtype.val (f.injective h)⟩

#print axioms any_scalar
#print axioms basis_test
#print axioms perfect_tune
#print axioms scalar_count
#print axioms label_count
end DotsCT.Pass
end

/-! CP3956–3970. The price at an actual horizontal place, uniformly
in every representative of the Euler element modulo 2^e. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace DotsCT.Pass.Lens
open DotsCT.Movement DotsCurve.Horizontal DotsCurve.Tower.Binary.Duo
open scoped Classical
variable {n:ℕ} {p:ArithmeticFiber n} (L:Lens p) {k:ℕ}

theorem quota_le (k ν:ℕ):L.quota k ν ≤ Fintype.card (L.Index k):=by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,quota]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

theorem deficit_le (k ν:ℕ):
    Fintype.card (L.Index k)-L.quota k ν≤2^n*(L.test.natDegree*ν):=by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,quota,←Nat.mul_sub,
    ←Nat.mul_sub]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

theorem available (hk:0<k): Nonempty (Dial (L.Index k) (L.space k)):=by
  obtain ⟨m,b,c,h⟩:=L.frame hk
  refine ⟨⟨m,b,c,?_⟩⟩
  intro i j
  by_cases he:i=j
  · rw [h,if_pos he,if_pos he]
  · rw [h,if_neg he,if_neg he]

theorem ann_price (hk:0<k) (hp:Prime p)
    (φ:PowerSeries (Store n)→+*L.space k)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (L.raised k) g)
    (h0:∀f,φ f=0 ↔ (L.test:PowerSeries (Store n))^k∣f)
    (P:PowerSeries (Store n))
    (hn:algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) P≠0):
    let ν:=multiplicity p (algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) P)
    ∃C:ℕ,∀e:ℕ,∀w:L.space k,(2:L.space k)^e∣w-φ P→
      ∀{ι:Type} [Finite ι],∀z:ι→L.space k→+ZMod (2^e),(∀i x,z i (w*x)=0)→
      ∃q:ι→Fin (2^(e*(2^n*(L.test.natDegree*ν))+C)),∀i j,q i=q j→z i=z j:=by
  intro ν
  have hr:=L.signal_rank hp φ hφ h0 P hn 0
  rw [pow_zero,one_mul] at hr
  obtain ⟨M⟩:=L.available hk
  obtain ⟨c,hc⟩:=L.large_set (z:=φ P) hr
  refine ⟨c*L.quota k ν,fun e w hw=>?_⟩
  intro ι hι z hz
  obtain ⟨U,hU,hu⟩:=hc e
  obtain ⟨q,hq⟩:=label_count M (L.quota_le k ν) U hU
    (fun x hx y hy=>hu x hx y hy w hw) z hz
  have he:Fintype.card (L.Index k)-L.quota k ν≤2^n*(L.test.natDegree*ν):=
    L.deficit_le k ν
  have hl:=Nat.pow_le_pow_right (show 0<(2:ℕ) by decide)
    (Nat.add_le_add (Nat.mul_le_mul_left e he) (le_refl (c*L.quota k ν)))
  exact ⟨fun i=>Fin.castLE hl (q i),
    fun i j h=>by
      have h':=congrArg Fin.val h
      exact hq i j (Fin.ext h')⟩

#print axioms quota_le
#print axioms deficit_le
#print axioms available
#print axioms ann_price
end DotsCT.Pass.Lens
end