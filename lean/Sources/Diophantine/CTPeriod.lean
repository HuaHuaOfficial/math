import DotsCTFrequency
import DotsCTReflect

/-!
# Recovering every fixed cyclic quotient of a limiting log

A signed Galois coordinate may be non-surjective.  Work with all
characters on the *fixed quotient*, producing even the imprimitive
ones as actual maps of the integral series ring by substitution in a
primitive specialization.  No evaluation of a general 2-adic series
on the complex unit circle is being used.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1950000
namespace DotsCT.Ink
open PowerSeries DotsCurve.Horizontal Filter Finset PowerSeries.WithPiTopology
open DotsCurve.Center.Receiver.CM AxisPair.Ray
open scoped PowerSeries.WithPiTopology Classical Topology
local notation "O" => ℤ_[2]
local notation "K₂" => ℂ_[2]
variable {h b:ℕ}

theorem char_exponent (η:AddChar (I h) K₂) : η 1^(2^h:ℕ)=1 := by
  rw [←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,
      AddChar.map_zero_eq_one]

theorem char_map (η:AddChar (I h) K₂) : ∃φ:Tape→+*K₂,
    (∀x:O,φ (C x)=Tate.incl x) ∧ φ (1+X)=η 1 := by
  cases h with
  | zero =>
    refine ⟨Tate.incl.comp constantCoeff,fun x=>?_,?_⟩
    · rw [RingHom.comp_apply,constantCoeff_C]
    · have hh:η 1=1:=by
        exact (pow_one (η 1)).symm.trans (show η 1^(1:ℕ)=1 from char_exponent η)
      rw [RingHom.comp_apply,map_add,constantCoeff_X,map_one,add_zero,map_one,hh]
  | succ h =>
    obtain ⟨ζ,hζ⟩:=HasEnoughRootsOfUnity.exists_isPrimitiveRoot K₂ (2^(h+1))
    let ψ:AddChar (I (h+1)) K₂:=AddChar.zmodChar _ hζ.pow_eq_one
    have hp:ψ.IsPrimitive:=AddChar.zmodChar_primitive_of_primitive_root _ hζ
    have he:ψ 1=ζ:=by
      simpa only [Nat.cast_one,pow_one] using AddChar.zmodChar_apply' hζ.pow_eq_one 1
    obtain ⟨π,hπ⟩:=positioned hp
    obtain ⟨j,_,hj⟩:=hζ.eq_pow_of_pow_eq_one (char_exponent η)
    let p:Tape:=(1+X)^j-1
    have hx:HasSubst p:=HasSubst.of_constantCoeff_zero' (by simp [p])
    let t:Tape→ₐ[O]Tape:=substAlgHom hx
    let e:=two_mem two_adic_irreducible
    refine ⟨π.comp ((specialize e h).comp t.toRingHom),?_,?_⟩
    · intro x
      have hp:=specialize_polynomial e h (Polynomial.C x)
      rw [Polynomial.coe_C] at hp
      change π (specialize e h (t (C x)))=_
      rw [show t (C x)=C x from t.commutes x,hp]
      exact hπ.2.1 _
    · have ht:t (1+X)=(1+X)^j:=by
        rw [map_add,map_one,show t X=p from substAlgHom_X hx]
        unfold p
        ring
      change π (specialize e h (t (1+X)))=_
      rw [ht,map_pow,specialize_generator,map_pow,hπ.2.2,he,hj]

theorem char_reads (η:AddChar (I h) K₂) {φ:Tape→+*K₂}
    (hc:∀x:O,φ (C x)=Tate.incl x) (hx:φ (1+X)=η 1) (u:I h→O) :
    φ (stamp u)=hear Tate.incl η u := by
  rw [stamp,hear,map_sum]
  refine sum_congr rfl fun i _=>?_
  rw [map_mul,hc,map_pow,hx,←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,
     mul_one,ZMod.natCast_zmod_val,mul_comm]

theorem wrap_detect {u v:I h→O}
    (hu:wrap h ∣ stamp u-stamp v) : u=v := by
  apply heard ink_injective
  intro η
  obtain ⟨φ,hc,hx⟩:=char_map η
  rw [←char_reads η hc hx,←char_reads η hc hx,←sub_eq_zero,←map_sub]
  obtain ⟨q,hq⟩:=hu
  rw [hq,map_mul,wrap,map_sub,map_pow,hx,char_exponent,map_one,sub_self,zero_mul]


variable {ι:Type} {V:Ultrafilter ι} {n:ι→ℕ} {f:Tape}

def push (b:ℕ) {n:ℕ} (a:I n→O) : I b→O :=
  if h:b≤n then fold (ZMod.castHom (pow_dvd_pow 2 h) (I b)) a else 0

theorem push_period {n:ℕ} (h:b≤n) (a:I n→O) :
    wrap b ∣ stamp a-stamp (push b a) := by
  rw [push,dite_eq_left h]
  exact stamped _ _

theorem fixed_period (hn:Tendsto n V atTop) (a:∀i,I (n i)→O)
    (hf:Tendsto (fun i=>stamp (a i)) V (𝓝 f)) (b:ℕ) :
    ∃u:I b→O,Tendsto (fun i=>push b (a i)) V (𝓝 u) ∧
      wrap b ∣ f-stamp u ∧ ∀w:I b→O,wrap b ∣ f-stamp w → w=u := by
  let r:=fun i=>push b (a i)
  obtain ⟨u,hu⟩:∃u:I b→O,Tendsto r V (𝓝 u):=
    ⟨(V.map r).lim,(V.map r).le_nhds_lim⟩
  have hr:Tendsto (fun i=>stamp (r i)) V (𝓝 (stamp u)):=by
    apply tendsto_finsetSum
    intro j _
    exact (((continuous_C (R:=O)).tendsto (u j)).comp
      (tendsto_pi_nhds.mp hu j)).mul tendsto_const_nhds
  have ex (i:ι) : ∃q:Tape, b≤n i → stamp (a i)-stamp (r i)=wrap b*q := by
    by_cases h:b≤n i
    · obtain ⟨q,hq⟩:=push_period h (a i)
      exact ⟨q,fun _=>hq⟩
    exact ⟨0,fun e=>False.elim (h e)⟩
  choose q hq using ex
  obtain ⟨Q,hQ⟩:=tape_limit V q
  have h:Tendsto (fun i=>stamp (a i)-stamp (r i)) V (𝓝 (wrap b*Q)):=by
    apply ((tendsto_const_nhds (x:=(wrap b:Tape))).mul hQ).congr'
    filter_upwards [hn.eventually (eventually_ge_atTop b)] with i hi
    exact (hq i hi).symm
  have hd:wrap b∣f-stamp u:=⟨Q,tendsto_nhds_unique (hf.sub hr) h⟩
  refine ⟨u,hu,hd,fun w hw=>wrap_detect ?_⟩
  rw [←reduce_iff]
  exact ((reduce_iff _ _ _).mpr hw).symm.trans ((reduce_iff _ _ _).mpr hd)

theorem fixed_zero (hn:Tendsto n V atTop) (a:∀i,I (n i)→O)
    (hf:Tendsto (fun i=>stamp (a i)) V (𝓝 0)) (b:ℕ) :
    Tendsto (fun i=>push b (a i)) V (𝓝 0) := by
  obtain ⟨u,hu,_,ht⟩:=fixed_period hn a hf b
  have he:u=0:=(ht 0 (by simp [stamp])).symm
  simpa only [he] using hu

end DotsCT.Ink
#print axioms DotsCT.Ink.char_map
#print axioms DotsCT.Ink.wrap_detect
#print axioms DotsCT.Ink.fixed_period
#print axioms DotsCT.Ink.fixed_zero
end

/-!
# Reading the characteristic-zero tame order

The normalization from the Frobenius polynomial is not invertible
over the integral coefficient ring.  First keep the identity integral,
then map to a ring in which every series with nonzero constant term
is a unit. No assumption on vanishing at the center.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace DotsCT.Ink
open PowerSeries DotsCurve.Horizontal Filter Finset PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology Classical Topology
local notation "O" => ℤ_[2]
variable {ι:Type} {V:Ultrafilter ι} {n:ι→ℕ}
variable {a b f w:Tape} {den num:O}

structure InfinitePair (den num:O) (a b f w:Tape) : Prop where
  top : constantCoeff a=1
  cost : constantCoeff b=16
  balance : C den^2*(a*(f*turn f))=C num^2*((b*turn b)*w)

theorem pass_pair (hn:Tendsto n V atTop)
    {A B F W:∀i,I (n i)→O}
    (ha:Tendsto (fun i=>stamp (A i)) V (𝓝 a))
    (hb:Tendsto (fun i=>stamp (B i)) V (𝓝 b))
    (hf:Tendsto (fun i=>stamp (F i)) V (𝓝 f))
    (hw:Tendsto (fun i=>stamp (W i)) V (𝓝 w))
    (h:∀ᶠ i in V,FinitePair den num (A i) (B i) (F i) (W i)) :
    InfinitePair den num a b f w := by
  refine ⟨?_,?_,?_⟩
  · apply tendsto_nhds_unique ((continuous_constantCoeff O).tendsto a |>.comp ha)
    refine (tendsto_const_nhds (x:=(1:O))).congr' ?_
    filter_upwards [h] with i hi
    exact (Eq.trans (stamp_aug _) hi.unit_part).symm
  · apply tendsto_nhds_unique ((continuous_constantCoeff O).tendsto b |>.comp hb)
    refine (tendsto_const_nhds (x:=(16:O))).congr' ?_
    filter_upwards [h] with i hi
    exact (Eq.trans (stamp_aug _) hi.cost).symm
  · apply limit_eq hn ((tendsto_const_nhds (x:=(C den:Tape)^2)).mul
      (ha.mul (hf.mul (turn_limit hn hf))))
      ((tendsto_const_nhds (x:=(C num:Tape)^2)).mul
        ((hb.mul (turn_limit hn hb)).mul hw))
    filter_upwards [h] with i hi
    exact hi.balanced

theorem existing_pair (hn:Tendsto n V atTop)
    {A B F W:∀i,I (n i)→O}
    (hf:Tendsto (fun i=>stamp (F i)) V (𝓝 f))
    (hw:Tendsto (fun i=>stamp (W i)) V (𝓝 w))
    (h:∀ᶠ i in V,FinitePair den num (A i) (B i) (F i) (W i)) :
    ∃a b,InfinitePair den num a b f w := by
  obtain ⟨a,ha⟩:=tape_limit V (fun i=>stamp (A i))
  obtain ⟨b,hb⟩:=tape_limit V (fun i=>stamp (B i))
  exact ⟨a,b,pass_pair hn ha hb hf hw h⟩

theorem InfinitePair.square (h:InfinitePair den num a b f w)
    (hd:den≠0) (he:num≠0) {R:Type} [CommRing R] (σ:Tape→+*R)
    (hs:∀x:Tape,constantCoeff x≠0→IsUnit (σ x)) :
    ∃u:R,IsUnit u ∧ σ w=u*σ f^2 := by
  have ha:=hs a (by rw [h.top];exact one_ne_zero)
  have hb:=hs b (by rw [h.cost];norm_num)
  have hb':=hs (turn b) (by rw [turn_head,h.cost];norm_num)
  have hd':=hs (C den) (by rwa [constantCoeff_C])
  have he':=hs (C num) (by rwa [constantCoeff_C])
  obtain ⟨v,hv,hv'⟩:=turn_associated σ hs f
  obtain ⟨e,heq⟩:= (he'.pow 2).mul (hb.mul hb')
  refine ⟨↑(e⁻¹)*(σ (C den)^2*(σ a*v)),(e⁻¹).isUnit.mul ((hd'.pow 2).mul (ha.mul hv)),?_⟩
  have hh:=congrArg σ h.balance
  simp only [map_mul,map_pow,hv'] at hh
  have hx:σ (C den)^2*(σ a*v)*σ f^2=↑e*σ w := by
    rw [heq,mul_assoc (σ (C num)^2),←hh]
    ring
  rw [mul_assoc (↑(e⁻¹):R), hx,←mul_assoc,Units.inv_mul,one_mul]

end DotsCT.Ink
#print axioms DotsCT.Ink.pass_pair
#print axioms DotsCT.Ink.existing_pair
#print axioms DotsCT.Ink.InfinitePair.square
end