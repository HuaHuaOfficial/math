import DotsRamHigh

/-!
Read a genuine primitive, real, anti local coordinate from the chosen inertia row.
The coefficients are actual unramified-field elements, with no division by
two in folding the two signs. The sum uses the sign quotient, not all units.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace DotsCT.LocalTwo.Unram.High
open DotsCurve DotsCurve.Center.Receiver AstraSelmer
open DotsCurve.Center.Receiver.CM
open DotsCurve.Center.Receiver.CM.Tate (R add_norm_le)
open scoped Classical
local notation "K₂" => ℂ_[2]
local notation "A₂" => PadicAlgCl 2
variable {n e:ℕ} {ζ x:A₂} {u:ZMod (2^n)→Tate.U n} {g:ZMod (2^n)→Γ ℚ_[2]}

private def reflect (j:Fin e) : Fin e :=
  ⟨if j.val=0 then 0 else e-j.val,by split <;> omega⟩

@[simp] private theorem reflect_reflect (j:Fin e) : reflect (reflect j)=j := by
  apply Fin.ext
  simp only [reflect]
  split_ifs <;> omega

private def pairUp (e:ℕ) : Equiv.Perm (Fin e) :=
  ⟨reflect,reflect,reflect_reflect,reflect_reflect⟩

private theorem reflection (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (j:Fin (2^(n+1))) (hj:j.val≠0) :
    ζ^(reflect j).val= -(ζ^j.val)⁻¹ := by
  have he:(reflect j).val+j.val=2^(n+1) := by
    simp only [reflect,ite_eq_right hj];omega
  have hp:=minpoly.aeval L ζ
  rw [cyclotomic_minpoly hζ,map_add,map_pow,Polynomial.aeval_X,map_one] at hp
  apply mul_right_cancel₀ (pow_ne_zero j.val (hζ.ne_zero (by positivity)))
  rw [←pow_add,he,neg_mul,inv_mul_cancel₀ (pow_ne_zero _ (hζ.ne_zero (by positivity)))]
  exact eq_neg_of_add_eq_zero_left hp

private theorem skew (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hs:∀γ∈inertia,γ ζ=ζ⁻¹→γ x=x)
    (a:Fin (2^(n+1))→L) (he:x=∑j,(a j:A₂)*ζ^j.val)
    (ho:∀j,Even j.val→a j=0) (j:Fin (2^(n+1))) :
    a (reflect j)= -a j := by
  have hs' : Odd (2^(n+2)-1) := by
    have h:0<(2:ℕ)^(n+1):=by positivity
    refine ⟨2^(n+1)-1,?_⟩
    rw [pow_succ]
    omega
  obtain ⟨γ,hγ,hr⟩:=spin hζ _ hs'
  have hi : γ ζ=ζ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [hr,← pow_succ,Nat.sub_add_cancel (show 1≤(2:ℕ)^(n+2) from Nat.succ_le_of_lt (by positivity))]
    exact hζ.pow_eq_one
  let d:=fun i:Fin (2^(n+1))=>a (reflect i)+a i
  have hd:(∑ i,(d i:A₂)*ζ^i.val)=0 := by
    calc
      _ = - γ x + x := by
        rw [he,map_sum,←Finset.sum_neg_distrib,←Equiv.sum_comp (pairUp (2^(n+1)))
          (fun i=> -γ ((a i:A₂)*ζ^i.val)),←Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _=>?_)
        change algebraMap L A₂ (a (reflect i)+a i)*ζ^i.val =
          -γ ((a (reflect i):A₂)*ζ^(reflect i).val)+(a i:A₂)*ζ^i.val
        rw [map_add,add_mul,map_mul,in_L.mp (a (reflect i)).property γ hγ,map_pow,hi,inv_pow]
        by_cases hi0:i.val=0
        · have ht:reflect i=i:=by apply Fin.ext;simp [reflect,hi0]
          rw [ht,ho i (by rw [hi0];exact ⟨0,rfl⟩)]
          simp
        rw [reflection hζ i hi0,inv_neg,inv_inv,mul_neg,neg_neg]
        rfl
      _ = 0 := by rw [hs _ hγ hi,neg_add_cancel]
  exact eq_neg_of_add_eq_zero_left (independent hζ d hd j)

private theorem fold (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hs:∀γ∈inertia,γ ζ=ζ⁻¹→γ x=x)
    (a:Fin (2^(n+1))→L) (he:x=∑j,(a j:A₂)*ζ^j.val)
    (ho:∀j,Even j.val→a j=0) :
    x=∑j,if j < reflect j then (a j:A₂)*(ζ^j.val+(ζ^j.val)⁻¹) else 0 := by
  let f:=fun i:Fin (2^(n+1))=>(a i:A₂)*ζ^i.val
  have ht (i:Fin (2^(n+1))) : f (reflect i)=(a i:A₂)*(ζ^i.val)⁻¹ := by
    simp only [f,skew hζ hs a he ho i]
    by_cases hi:i.val=0
    · rw [ho i (by rw [hi];exact ⟨0,rfl⟩)]
      simp
    rw [reflection hζ i hi]
    change algebraMap L A₂ (-(a i)) * _ = _
    rw [map_neg,neg_mul_neg]
    rfl
  have hzero (i:Fin (2^(n+1))) (h:reflect i=i) : f i=0 := by
    have hz:=skew hζ hs a he ho i
    rw [h,eq_neg_iff_add_eq_zero,←two_mul] at hz
    have hi: a i=0:=(mul_eq_zero.mp hz).resolve_left (by norm_num)
    simp [f,hi]
  let d:=fun i:Fin (2^(n+1))=>if reflect i < i then f i else 0
  calc
    x = ∑i,((if i<reflect i then f i else 0)+d i) := by
      rw [he]
      refine Finset.sum_congr rfl (fun i _=>?_)
      change f i=_
      rcases lt_trichotomy i (reflect i) with h|h|h
      · simp [d,h,h.not_gt]
      · simp [d,h.symm,hzero i h.symm]
      simp [d,h,h.not_gt]
    _ = _ := by
      rw [Finset.sum_add_distrib,← Equiv.sum_comp (pairUp (2^(n+1))) d,
        ←Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _=>?_)
      change _+(if reflect (reflect i)<reflect i then f (reflect i) else 0)=_
      rw [reflect_reflect,ht,mul_add]
      split <;> simp [f]

def address (n j:ℕ) : ZMod (2^n) :=
  if h:IsUnit (j:R n) then Dyadic.digit n h.unit else 0

theorem Mark.power (s:Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (v:Tate.U n) :
    g (Dyadic.digit n v) (ζ+ζ⁻¹)=ζ^(v:R n).val+(ζ^(v:R n).val)⁻¹ := by
  let ψ:AddChar (R n) A₂:=AddChar.zmodChar _ hζ.pow_eq_one
  have h (b:Tate.U n):ζ^(b:R n).val=ψ b:=rfl
  rw [map_add,map_inv₀,s.root,h v,h (u _)]
  rcases (Tate.digit_fibre (u (Dyadic.digit n v)) v).mp (s.index _) with he|he
  · rw [he]
  rw [he,Units.val_neg,AddChar.map_neg_eq_inv,inv_inv,add_comm]

theorem Mark.move (s:Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (t d:ZMod (2^n)) :
    g t (g d (ζ+ζ⁻¹))=g (t+d) (ζ+ζ⁻¹) := by
  have h:=s.power hζ (u t*u d)
  rw [Dyadic.digit_mul,s.index,s.index,Units.val_mul] at h
  rw [h,map_add,map_inv₀,s.root,map_add,map_inv₀,map_pow,s.root,←pow_mul]
  have he:ζ^((u t:R n).val*(u d:R n).val)=ζ^((u t:R n)*(u d:R n)).val := by
    rw [←AddChar.zmodChar_apply' hζ.pow_eq_one,Nat.cast_mul,ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val,AddChar.zmodChar_apply]
  rw [he]

def priced (g:ZMod (2^n)→Γ ℚ_[2]) (ζ x:A₂) (b:ZMod (2^n)→L) : Prop :=
  x=∑ t,(b t:A₂)*g t (ζ+ζ⁻¹) ∧ ∀t,‖toC (b t)‖≤2*‖evaluate2 x‖

private theorem sum_limit {ι:Type} (v:ι→L) {B:ℝ} (hB:0≤B)
    (hv:∀j,‖toC (v j)‖≤B) (S:Finset ι) : ‖toC (∑j∈S,v j)‖≤B := by
  rw [map_sum]
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,norm_zero] using hB
  | insert i T hi ih => rw [Finset.sum_insert hi]; exact add_norm_le (hv _) ih

def pack (a:Fin (2^(n+1))→L) (t:ZMod (2^n)) : L :=
  ∑ j,if address n j.val=t then (if j<reflect j then a j else 0) else 0

theorem transport {y:A₂} (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    {a b:Fin (2^(n+1))→L}
    (hx:x=∑ j,(a j:A₂)*ζ^j.val) (hy:y=∑ j,(b j:A₂)*ζ^j.val)
    (f:Γ ℚ_[2]) (hf:f ζ=ζ) (he:f x=y) (t:ZMod (2^n)) :
    run f (pack a t)=pack b t := by
  let d:=fun j=>run f (a j)-b j
  have hd:(∑ j,(d j:A₂)*ζ^j.val)=0 := by
    calc
      _ = f x - y := by
        rw [hx,hy,map_sum,←Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun j _=>?_)
        change algebraMap L A₂ (run f (a j)-b j)*ζ^j.val=_
        rw [map_sub,sub_mul,map_mul,map_pow,hf]
        rfl
      _ = 0 := sub_eq_zero.mpr he
  have hi (j:Fin (2^(n+1))):run f (a j)=b j:=
    sub_eq_zero.mp (independent hζ d hd j)
  unfold pack
  rw [map_sum]
  refine Finset.sum_congr rfl (fun j _=>?_)
  split_ifs <;> first | exact hi j | exact map_zero _

private theorem charged (s:Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hs:∀γ∈inertia,γ ζ=ζ⁻¹→γ x=x) (a:Fin (2^(n+1))→L)
    (he:x=∑j,(a j:A₂)*ζ^j.val) (hb:∀j,‖toC (a j)‖≤2*‖evaluate2 x‖)
    (ho:∀j,Even j.val→a j=0) :
    High.priced g ζ x (pack a) := by
  let d (j:Fin (2^(n+1))) := if j<reflect j then a j else 0
  let c (t:ZMod (2^n)) (j:Fin (2^(n+1))) :=
    if address n j.val=t then d j else 0
  change High.priced g ζ x (fun t=>∑j,c t j)
  refine ⟨?_,fun t=>sum_limit (c t) (by positivity) ?_ _⟩
  · have hh (t:ZMod (2^n)) :
        (↑(∑j,c t j):A₂)*g t (ζ+ζ⁻¹)=∑j,(c t j:A₂)*g t (ζ+ζ⁻¹) := by
      change algebraMap L A₂ (∑j,c t j) * _=_
      rw [map_sum,Finset.sum_mul]
      rfl
    simp_rw [hh]
    rw [Finset.sum_comm,fold hζ hs a he ho]
    refine Finset.sum_congr rfl (fun j _=>?_)
    have hg : (∑ t,(c t j:A₂)*g t (ζ+ζ⁻¹)) =
        (d j:A₂)*g (address n j.val) (ζ+ζ⁻¹) := by
      change (∑ t,algebraMap L A₂ (c t j)*_)=_
      simp [c,apply_ite (algebraMap L A₂),ite_mul]
    rw [hg]
    by_cases hj:j<reflect j
    · rw [ite_eq_left hj,show d j=a j from ite_eq_left hj]
      rcases Nat.even_or_odd j.val with hj'|hj'
      · rw [ho j hj'];simp
      have hu : IsUnit (j.val:R n) :=
        (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (show 0<n+2 by omega)).mpr
          (mt even_iff_two_dvd.mpr (Nat.not_even_iff_odd.mpr hj'))
      have hh':j.val < 2^(n+2) :=
        lt_trans j.isLt (pow_lt_pow_right₀ (by decide : 1<(2:ℕ)) (by omega))
      rw [address,dite_eq_left hu,s.power hζ,IsUnit.unit_spec,ZMod.val_natCast_of_lt hh']
    simp [d,hj]
  intro j
  have hi:0≤2*‖evaluate2 x‖:=by positivity
  unfold c d
  split_ifs <;> first | exact hb j | simpa only [map_zero,norm_zero] using hi

theorem Mark.priced (s:Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hx:∀γ∈inertia,γ ζ=ζ → γ x=x)
    (ha:∀γ∈inertia,γ ζ= -ζ → γ x= -x)
    (hs:∀γ∈inertia,γ ζ=ζ⁻¹→γ x=x) :
    ∃ b:ZMod (2^n)→L, High.priced g ζ x b := by
  obtain ⟨a,he,hb,ho⟩:=odd_expansion hζ hx ha
  exact ⟨pack a,charged s hζ hs a he hb ho⟩

theorem Mark.rows {B:Type*} (s:Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (X:B→A₂)
    (hx:∀i,∀γ∈inertia,γ ζ=ζ → γ (X i)=X i)
    (ha:∀i,∀γ∈inertia,γ ζ= -ζ → γ (X i)= -X i)
    (hs:∀i,∀γ∈inertia,γ ζ=ζ⁻¹→γ (X i)=X i) :
    ∃b:B→ZMod (2^n)→L, (∀i,High.priced g ζ (X i) (b i)) ∧
      ∀(f:Γ ℚ_[2]),f ζ=ζ→∀i j,f (X i)=X j→∀t,run f (b i t)=b j t := by
  choose a he hb ho using fun i=>odd_expansion hζ (hx i) (ha i)
  exact ⟨fun i=>pack (a i), fun i=>charged s hζ (hs i) (a i) (he i) (hb i) (ho i),
    fun f hf i j h=>transport hζ (he i) (he j) f hf h⟩

def weighted (b:ZMod (2^n)→L) (θ:AddChar (ZMod (2^n)) K₂) : K₂ :=
  ∑ t,toC (b t)* θ t

theorem Mark.read (s:Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    {b:ZMod (2^n)→L} (hb:High.priced g ζ x b)
    (θ:AddChar (ZMod (2^n)) K₂) :
    reading g x θ=Tate.kernel θ (branch hζ) 1*weighted b θ := by
  rw [←s.value hζ,hb.1,reading,reading,weighted,Finset.mul_sum]
  simp_rw [map_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _=>?_)
  rw [Finset.sum_mul]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight d)
    (fun t=>θ (-t)*evaluate2 (g t (ζ+ζ⁻¹))*(toC (b d)*θ d)))
  refine Finset.sum_congr rfl (fun t _=>?_)
  change θ (-t)*evaluate2 (g t ((b d:A₂)*g d (ζ+ζ⁻¹))) =
    θ (-(t+d))*evaluate2 (g (t+d) (ζ+ζ⁻¹))*(toC (b d)*θ d)
  rw [map_mul,in_L.mp (b d).property _ (s.quiet t),s.move hζ,map_mul,
    show θ (-t)=θ (-(t+d))*θ d by rw [←AddChar.map_add_eq_mul];congr 1;abel]
  change _*(toC (b d)*_)=_
  ring

end DotsCT.LocalTwo.Unram.High
#print axioms DotsCT.LocalTwo.Unram.High.Mark.power
#print axioms DotsCT.LocalTwo.Unram.High.Mark.move
#print axioms DotsCT.LocalTwo.Unram.High.Mark.priced
#print axioms DotsCT.LocalTwo.Unram.High.Mark.rows
#print axioms DotsCT.LocalTwo.Unram.High.Mark.read
