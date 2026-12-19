import ReciprocalSums.Descent.QuadraticPairs.Source
import ReciprocalSums.Descent.QuadraticPairs.Fold

/-! Inertia and Frobenius transport for a test section of the ordinary
local Kummer image. The clock is the actual map; its values outside
inertia are not replaced by zero. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.DescentCohomology ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves.Center.Receiver CM
open ReciprocalSums.Selmer Filter Finset
open scoped Classical Topology
local notation "G" => Γ ℚ_[2]
local notation "O" => ℤ_[2]
local notation "k" => ℚ_[2]
local notation "A" => PadicAlgCl 2
local notation "C" => ℂ_[2]

variable {n e h:ℕ} {I:Type} [AddCommGroup I]
  {s:G→I} {r:I} {ζ:A} {u:ZMod (2^n)→Tate.U n} {g:ZMod (2^n)→G} {f:G} {x:L}

structure Axis (s:G→I) (r:I) (ζ:A) : Prop extends Hand s where
  fixed  : ∀σ∈inertia,σ ζ=ζ→s σ=0
  anti   : ∀σ∈inertia,σ ζ= -ζ→s σ=r
  real   : ∀σ∈inertia,σ ζ=ζ⁻¹→s σ=0

namespace Axis
variable (hs:Axis s r ζ) (mark:High.Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
include hs hζ

lemma in_kernel (σ:G) (hσ:σ∈inertia) (he:σ (ζ+ζ⁻¹)=ζ+ζ⁻¹) : s σ=0:=by
  have hn:ζ≠0:=hζ.ne_zero (by positivity)
  have hn':σ ζ≠0:=(map_ne_zero_iff σ σ.injective).mpr hn
  rw [map_add,map_inv₀] at he
  have hh:(σ ζ-ζ)*(σ ζ-ζ⁻¹)=0:=by
    calc
      _ = σ ζ*((σ ζ+(σ ζ)⁻¹)-(ζ+ζ⁻¹)) - σ ζ*(σ ζ)⁻¹ + ζ*ζ⁻¹:=by ring
      _ = 0:=by rw [he,sub_self,mul_zero,mul_inv_cancel₀ hn',mul_inv_cancel₀ hn];ring
  rcases mul_eq_zero.mp hh with h|h
  · exact hs.fixed σ hσ (sub_eq_zero.mp h)
  exact hs.real σ hσ (sub_eq_zero.mp h)

lemma same {σ τ:G} (hσ:σ∈inertia) (hτ:τ∈inertia)
    (he:σ (ζ+ζ⁻¹)=τ (ζ+ζ⁻¹)) : s σ=s τ:=by
  have h:=hs.in_kernel hζ (σ⁻¹*τ) (inertia.mul_mem (inertia.inv_mem hσ) hτ)
    (by rw [AlgEquiv.mul_apply,←he,←AlgEquiv.mul_apply,inv_mul_cancel];rfl)
  have e:=hs.add σ (σ⁻¹*τ)
  rwa [mul_inv_cancel_left,h,add_zero,eq_comm] at e

include mark

lemma address (σ:G) :
    ∃d:ZMod (2^n),σ (ζ+ζ⁻¹)=g d (ζ+ζ⁻¹):=by
  obtain ⟨w,_,hw⟩:=hζ.eq_pow_of_pow_eq_one (show (σ ζ)^(2^(n+2):ℕ)=1 by
    rw [←map_pow,hζ.pow_eq_one,map_one])
  have hw':Odd w := by
    rcases Nat.even_or_odd w with ⟨t,ht⟩|h
    · have he:w*2^(n+1)=2^(n+2)*t := by rw [ht];ring
      have ho:=hζ.map_of_injective σ.injective
      exact False.elim (ho.pow_ne_one_of_pos_of_lt (l:=2^(n+1)) (by positivity)
        (pow_lt_pow_right₀ (by decide) (by omega)) (by
          rw [←hw,←pow_mul,he,pow_mul,hζ.pow_eq_one,one_pow]))
    exact h
  let z:Tate.U n:=((ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two
    (show 0<n+2 by omega) (a:=w)).mpr (by
      intro hd;exact (Nat.not_even_iff_odd.mpr hw') (even_iff_two_dvd.mpr hd))).unit
  refine ⟨Dyadic.digit n z,?_⟩
  rw [mark.power hζ z,map_add,map_inv₀,←hw]
  have hp:ζ^(z:Tate.R n).val=ζ^w:=by
    change ζ^(w:Tate.R n).val=ζ^w
    rw [←AddChar.zmodChar_apply' hζ.pow_eq_one w,AddChar.zmodChar_apply]
  rw [hp]

lemma add_tag (b c:ZMod (2^n)):s (g (b+c))=s (g b)+s (g c):=by
  rw [←hs.add]
  apply hs.same hζ (mark.quiet _) (inertia.mul_mem (mark.quiet _) (mark.quiet _))
  exact (mark.move hζ b c).symm

lemma identity : s (g 0)=0:=by
  have h:=hs.add_tag mark hζ 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

lemma upper : s (g (Dyadic.digit n (Tate.flip n)))=r:=by
  have hp:=minpoly.aeval L ζ
  rw [cyclotomic_minpoly hζ,map_add,map_pow,Polynomial.aeval_X,map_one] at hp
  have hu:ζ^(Tate.flip n:Tate.R n).val= -ζ:=by
    have hv:(Tate.flip n:Tate.R n)=((1+2^(n+1):ℕ):Tate.R n):=by
      change Dyadic.red (n+2) (1+2^(n+1))=_
      rw [map_add,map_pow,map_one,map_ofNat,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
    rw [hv,←AddChar.zmodChar_apply hζ.pow_eq_one,AddChar.zmodChar_apply',pow_add,pow_one,
      eq_neg_of_add_eq_zero_left hp,mul_neg_one]
  obtain ⟨σ,hσ,he⟩:=ReciprocalSums.DescentCohomology.LocalTwo.Unram.spin hζ (2^(n+1)+1) ⟨2^n,by ring⟩
  rw [pow_succ,eq_neg_of_add_eq_zero_left hp,neg_one_mul] at he
  rw [←hs.anti σ hσ he]
  apply hs.same hζ (mark.quiet _) hσ
  rw [mark.power hζ,map_add,map_inv₀,he,hu]

lemma translate {σ:G} (hσ:σ∈inertia) :
    ∃d:ZMod (2^n),s (g d)=s σ ∧ ∀j,σ (g j (ζ+ζ⁻¹))=g (d+j) (ζ+ζ⁻¹):=by
  obtain ⟨d,hd⟩:=hs.address mark hζ σ
  refine ⟨d,hs.same hζ (mark.quiet _) hσ hd.symm,fun j=>?_⟩
  have h (a:G) : a (g j (ζ+ζ⁻¹))=g j (a (ζ+ζ⁻¹)):=by
    obtain ⟨b,_,hb⟩:=hζ.eq_pow_of_pow_eq_one (show (a ζ)^(2^(n+2):ℕ)=1 by
      rw [←map_pow,hζ.pow_eq_one,map_one])
    simp only [map_add,map_inv₀,mark.root,map_pow,←hb,←pow_mul,mul_comm b]
  rw [h σ,hd,mark.move hζ,add_comm]
end Axis

namespace Kernel

def pulse (s:G→I) (g:ZMod (2^n)→G) (t:ZMod (2^n)) (i:I):O:=
  if i=s (g t) then 2 else 0

def sectionAt (s:G→I) (g:ZMod (2^n)→G) (f:G) (x:L) (h:ℕ) (ζ:A) (i:I):A:=
  High.cloud g ζ (fun t=>weave f x (2^h) (s f) (fun j=>(pulse s g t j:k)) i)

lemma plus (hs:Axis s r ζ) (mark:High.Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    {σ:G} (hσ:σ∈inertia) (f:G) (x:L) (h:ℕ) (i:I) :
    σ (sectionAt s g f x h ζ i)=sectionAt s g f x h ζ (i+s σ):=by
  obtain ⟨d,hd,key⟩:=hs.translate mark hζ hσ
  unfold sectionAt High.cloud
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.addLeft d) _ _ ?_
  intro j
  rw [map_mul,key]
  simp only [Equiv.coe_addLeft]
  congr 1
  rw [in_L.mp (weave _ _ _ _ _ _).property _ hσ]
  apply congrArg (fun z:L => z.val)
  unfold weave
  apply congrArg (cluster f x (2^h))
  funext l
  rw [show i+s σ-l•s f=s σ+(i-l•s f) by abel]
  simp only [pulse,hs.add_tag mark hζ,hd,add_right_inj]

lemma outer (mark:High.Mark ζ u g) (hf:f ζ=ζ) (hd:(2:ℕ)^h • s f=0)
    (hx:Normal f (2^h) x) (i:I) :
    f (sectionAt s g f x h ζ i)=sectionAt s g f x h ζ (i+s f):=by
  unfold sectionAt High.cloud
  rw [map_sum]
  refine sum_congr rfl fun t _=>?_
  rw [map_mul]
  congr 1
  · exact congrArg (fun z:L=>z.val) (weave_next (by positivity) hx.fixed hd
      (fun j=>(pulse s g t j:k)) i)
  simp only [map_add,map_inv₀,mark.root,map_pow,hf]

lemma transport (hs:Axis s r ζ) (mark:High.Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hf:cyclo 2 f) (hfix:f ζ=ζ) (hd:(2:ℕ)^h • s f=0)
    (hx:Normal f (2^h) x) (σ:G) (i:I) :
    σ (sectionAt s g f x h ζ i)=sectionAt s g f x h ζ (i+s σ):=by
  let X:=sectionAt s g f x h ζ
  let H:Subgroup G:={
    carrier:={τ | ∀j,τ (X j)=X (j+s τ)}
    one_mem':=fun i=>by rw [hs.toHand.origin,add_zero];rfl
    mul_mem':=fun {a b} ha hb j=>by
      rw [AlgEquiv.mul_apply,hb,ha,hs.add,add_assoc,add_comm (s b)]
    inv_mem':=fun {a} ha j=>by
      apply a.injective
      rw [←AlgEquiv.mul_apply,mul_inv_cancel,ha,add_assoc,←hs.add,
        inv_mul_cancel,hs.toHand.origin,add_zero];rfl }
  have hc:IsClosed (H:Set G):=by
    rw [←isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro τ ht
    change ¬∀j,τ (X j)=X (j+s τ) at ht
    obtain ⟨j,hj⟩:=not_forall.mp ht
    filter_upwards [hs.near τ,const_germ τ (X j)] with w hw hv
    change ¬∀j,w (X j)=X (j+s w)
    intro h
    exact hj (by rw [←hv,←hw];exact h j)
  exact generate hf H hc (outer mark hfix hd hx)
    (fun _ he=>plus hs mark hζ he f x h) σ i

lemma bound (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (s:G→I) (g:ZMod (2^n)→G) (hx:Normal f (2^h) x) (i:I) :
    ‖evaluate2 (sectionAt s g f x h ζ i)‖≤1/2:=by
  have hn:‖evaluate2 ζ‖=1:=by
    have he:=congrArg norm (hζ.map_of_injective evaluate2.injective).pow_eq_one
    rw [norm_pow,norm_one] at he
    exact (pow_left_inj₀ (norm_nonneg _) (by norm_num:(0:ℝ)≤1)
      (by positivity:(2:ℕ)^(n+2)≠0)).mp (he.trans (one_pow _).symm)
  have hv (j:ZMod (2^n)) : ‖evaluate2 (g j (ζ+ζ⁻¹))‖≤1:=by
    rw [gal_norm,map_add,map_inv₀]
    exact Tate.add_norm_le hn.le (by rw [norm_inv,hn,inv_one])
  have hb (t:ZMod (2^n)) : ∀j,‖toC (weave f x (2^h) (s f)
      (fun l=>(pulse s g t l:k)) j)‖≤1/2:=by
    apply (weave_norm h hx _ _ (by norm_num)).mpr
    intro j
    unfold pulse
    split
    · rw [show ((2:O):k)=2 by norm_cast,←input_norm,map_ofNat,map_ofNat,Tate.two_norm]
    simp
  unfold sectionAt High.cloud
  rw [map_sum]
  refine High.total_le _ (by norm_num) ?_ _
  intro j
  rw [map_mul,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hv j)).trans (hb j i)

end Kernel
end ReciprocalSums.EllipticCurves.Tower.Binary.Duo
end
