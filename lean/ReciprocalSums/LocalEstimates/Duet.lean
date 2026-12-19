import ReciprocalSums.PrincipalSeries.ChordLite
/-! Exact row metering, both signs. Adapts CTScore/Drum/Duet to the
already compiled ReciprocalSums.PrincipalSeries.ChordLite primitives; the two readings use the
same angular character and the original Frobenius. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000
namespace ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.EllipticCurves.Center.Receiver.CM CM.AxisPair
open ReciprocalSums.Selmer ReciprocalSums.Frobenius Finset ReciprocalSums.DescentCohomology.Ink
open ReciprocalSums.EllipticCurves.Horizontal IsLocalRing
open scoped Classical
local notation "K₂" => ℂ_[2]
local notation "k₂" => ℚ_[2]
local notation "A₂" => PadicAlgCl 2
local notation "G₂" => Γ ℚ_[2]
local notation "O" => ℤ_[2]
variable {m:ℚ} {n h N:ℕ} {Z:Points (m:K₂)→+K₂}
    {ζ:A₂} {α:I N→Tate.U N} {γ:I N→G₂}
    {B:Type} [AddCommGroup B] [Fintype B]
    {f:G₂} {c:Oˣ} {v:ℕ→L}

open CM.AxisPair.Solving ReciprocalSums.OnePlace ReciprocalSums.EllipticCurves.Derivative
open CM.Dyadic ReciprocalSums.EllipticCurves.Good ReciprocalSums.QuadraticOrders
variable {J A M:Type} [AddCommGroup A] [AddCommGroup M]
  {b K:ℕ} {ε:ℚ} {χ:Quad ℚ} {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k}
  {hs:Splits χ} {b₀:GI} {ξ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}

theorem tr_slide (p:B→+A) (d:B) (X:B→M) :
    Tr p M (slide d X)=slide (p d) (Tr p M X):=funext (Tr_move p X d)

theorem tr_erase (p:B→+A) (l:List J) (a:J→Numerator) (w:J→B) (X:B→M) :
    Tr p M (eraseAt l a w X)=eraseAt l a (p ∘ w) (Tr p M X):=by
  induction l with
  | nil => rfl
  | cons j l ih =>
    change Tr p M ((a j).remove (w j) (eraseAt l a w X))=
      (a j).remove (p (w j)) (eraseAt l a (p ∘ w) (Tr p M X))
    simp only [Numerator.remove,map_add,map_sub,map_zsmul,tr_slide,ih]

theorem framed_as (Y:I (n+1)×I h→Geom (m:k₂)) :
    filtered m Y=(2:ℕ)^(n+1) • ((2:ℕ)^(n+1+2) • (Y-slide (-halfAddress n h) Y)):=by
  funext i
  simp only [filtered,framed,oddRow,Pi.smul_apply,Pi.sub_apply,slide,sub_neg_eq_add]

theorem tr_filtered (e:b≤h) (Y:I (n+1)×I h→Geom (m:k₂)) :
    Tr (keep (n+1) e) _ (filtered m Y)=filtered m (Tr (keep (n+1) e) _ Y):=by
  have he:keep (n+1) e (halfAddress n h)=halfAddress n b:=by
    change ((2:I (n+1))^n,shrink e 0)=((2:I (n+1))^n,0)
    rw [map_zero]
  rw [framed_as,framed_as,map_nsmul,map_nsmul,map_sub,tr_slide,map_neg,he]

def squeeze (e:b≤h) (ψ:cutGroup χ→*Digit h) : cutGroup χ→*Digit b where
  toFun σ:=Multiplicative.ofAdd (shrink e (ψ σ).toAdd)
  map_one':=by simp
  map_mul' σ τ:=by simp

theorem squeezed (e:b≤h) (ψ:cutGroup χ→*Digit h) :
    branchMap hs b₀ (squeeze e ψ)=project (shrink e) (branchMap hs b₀ ψ):=by
  exact MonoidHom.ext fun _=>rfl

theorem exact_measuring
    (sm:Sample K ε m)
    (he:∀j:ZI,ρ j=0 ↔ ‖emb b₀ (algebraMap ZI AA j)‖<1)
    (hb:∀w i,Tate.Wire.Rotor ρ w i→(ξ i).toAdd=c.val*log4 w)
    (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ))
    {u:I (n+1)→Tate.U (n+1)} {g:I (n+1)→G₂} (mu:High.Mark ζ u g)
    (hf:cyclo 2 f) (hfix:f ζ=ζ) (hv:Compatible f v)
    (hZ:NormalLog (m:=m) Z)
    (hh:n+1≤b) {ψ:cutGroup χ→*Digit b}
    (ht:∀σ∈inertia,branchMap hs b₀ ψ σ=1)
    {Y:I (n+1)×I b→Geom (m:k₂)}
    (hY:Shift (branchMap hs b₀ (Angle.both (n+1) ξ ψ)) Y) :
    ∃x:I (n+1)×I b→O,
      Rebuilt m Z (filtered m Y) g ζ (inertiaAddress c (n+1) b) f (v b) b
        ((branchMap hs b₀ (Angle.both (n+1) ξ ψ)) f).toAdd x:=by
  let d:=((branchMap hs b₀ (Angle.both (n+1) ξ ψ)) f).toAdd
  have H:=marked_frame hs b₀ he hb hζ sm hY ht
  obtain ⟨x,hx,_⟩:=measured_shell mu hζ hZ H hf hfix (exposed hh d)
    (shifted_frame hY f) (hv.2 b).1 (inertiaAddress c (n+1) b)
    (marked_translate hs b₀ he hb hζ mu hY ht)
  exact ⟨x,hx⟩


end ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
end

/-!
# Reading geometric operator identities in the finite tame quotient

The same pair of cyclic groups is used on both sides. All tame
characters are tested at one primitive angular character. No degree,
valuation or coefficient-field restriction is introduced.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000
namespace ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver.CM AxisPair
open ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Ink PowerSeries Finset IsLocalRing
open ReciprocalSums.Frobenius ReciprocalSums.Selmer
open scoped Classical
local notation "K₂" => ℂ_[2]
local notation "O" => ℤ_[2]
variable {n h b N r:ℕ} {J:Type} {h₂:(2:O)∈maximalIdeal O}
  {π:RootRing O n→+*K₂} {θ:Pulse.Test (n+1)}
  {F G:Sheet O} {x y:Pulse.Test b→K₂}

def Voiced (h₂:(2:O)∈maximalIdeal O) (π:RootRing O n→+*K₂)
    (F:Sheet O) (x:Pulse.Test b→K₂) : Prop :=
  ∃c:I b→RootRing O n,
    reduce _ b (tame (specialize h₂ n) F)=reduce _ b (stamp c) ∧
      ∀η:Pulse.Test b,hear π η c=x η

theorem Voiced.agree (h₁:Voiced h₂ π F x) (h₂':Voiced h₂ π G y)
    (hπ:Function.Injective π) (he:∀η,x η=y η) :
    wrap b ∣ tame (specialize h₂ n) F-tame (specialize h₂ n) G:=by
  obtain ⟨c,hc,h₃⟩:=h₁
  obtain ⟨d,hd,h₄⟩:=h₂'
  have hh:c=d:=by apply heard hπ;intro η;rw [h₃,h₄,he]
  rw [←reduce_iff,hc,hd,hh]

theorem Voiced.add (h₁:Voiced h₂ π F x) (h₂':Voiced h₂ π G y) :
    Voiced h₂ π (F+G) (fun η=>x η+y η):=by
  obtain ⟨c,hc,h₃⟩:=h₁
  obtain ⟨d,hd,h₄⟩:=h₂'
  refine ⟨c+d,?_,fun η=>?_⟩
  · rw [map_add,map_add,hc,hd,←map_add]
    simp only [stamp,Pi.add_apply,map_add,add_mul,sum_add_distrib]
  change hear π η (c+d) = x η + y η
  rw [←h₃,←h₄]
  simp only [hear,Pi.add_apply,map_add,mul_add,sum_add_distrib]

theorem Voiced.sub (h₁:Voiced h₂ π F x) (h₂':Voiced h₂ π G y) :
    Voiced h₂ π (F-G) (fun η=>x η-y η):=by
  obtain ⟨c,hc,h₃⟩:=h₁
  obtain ⟨d,hd,h₄⟩:=h₂'
  refine ⟨c-d,?_,fun η=>?_⟩
  · rw [map_sub,map_sub,hc,hd,←map_sub]
    simp only [stamp,Pi.sub_apply,map_sub,sub_mul,sum_sub_distrib]
  change hear π η (c-d) = x η - y η
  rw [←h₃,←h₄]
  simp only [hear,Pi.sub_apply,map_sub,mul_sub,sum_sub_distrib]

theorem Voiced.mul (h₁:Voiced h₂ π F x) (h₂':Voiced h₂ π G y) :
    Voiced h₂ π (F*G) (fun η=>x η*y η):=by
  obtain ⟨c,hc,h₃⟩:=h₁
  obtain ⟨d,hd,h₄⟩:=h₂'
  refine ⟨pair c d,?_,fun η=>?_⟩
  · rw [map_mul,map_mul,hc,hd,←map_mul]
    exact ((reduce_iff _ _ _).mpr (stamp_mul _ _)).symm
  rw [hear_pair,h₃,h₄]

theorem Voiced.start (h₂:(2:O)∈maximalIdeal O) (π:RootRing O n→+*K₂) (b:ℕ) (a:ℤ) :
    Voiced h₂ π (a:Sheet O) (fun _:Pulse.Test b=>(a:K₂)):=by
  let c:I b→RootRing O n:=fun j=>if j=0 then a else 0
  refine ⟨c,?_,fun η=>?_⟩
  · have hc:stamp c=(a:PowerSeries (RootRing O n)):=by
      rw [stamp,sum_eq_single 0]
      · simp [c]
      · intro i _ hi; simp [c,hi]
      simp
    rw [hc,map_intCast]
  rw [hear,sum_eq_single 0]
  · simp [c,AddChar.map_zero_eq_one]
  · intro i _ hi; simp [c,hi]
  simp

theorem Voiced.press_at (h₂:(2:O)∈maximalIdeal O) (hπ:Ray.Positioned π θ)
    (a:I (n+1)×I b→O) :
    Voiced h₂ π (press a) (fun η=>facet a θ η):=by
  refine ⟨harvest h₂ n a,?_,hear_facet h₂ hπ a⟩
  rw [tame_stamp];rfl

def tooth (w:I N×I b) : Sheet O :=
  C ((1+PowerSeries.X:Tape)^w.2.val)*(1+PowerSeries.X:Sheet O)^w.1.val

theorem tooth_single (w:I N×I b) :
    press (fun i:I N×I b=>if i=w then (1:O) else 0)=tooth w:=by
  unfold press
  have h (i:I N) : stamp (fun j:I b=>if (i,j)=w then (1:O) else 0)=
      if i=w.1 then (1+PowerSeries.X:Tape)^w.2.val else 0:=by
    by_cases hi:i=w.1
    · rw [stamp,sum_eq_single w.2]
      · simp [hi]
      · intro j _ hj; simp [Prod.ext_iff,hj]
      simp
    simp [hi,stamp,Prod.ext_iff]
  simp_rw [h]
  rw [stamp,sum_eq_single w.1]
  · simp [tooth]
  · intro j _ hj; simp [hj]
  simp

theorem Voiced.tooth_at (h₂:(2:O)∈maximalIdeal O) (hπ:Ray.Positioned π θ)
    (w:I (n+1)×I b) :
    Voiced h₂ π (tooth w) (fun η:Pulse.Test b=>Pulse.duplex θ η w):=by
  rw [←tooth_single]
  convert Voiced.press_at h₂ hπ (fun i:I (n+1)×I b=>if i=w then (1:O) else 0) using 1
  funext η
  rw [facet_eq]
  rw [sum_eq_single w]
  · simp [Pulse.duplex]
  · intro j _ hj; simp [hj]
  simp

theorem Voiced.eval_at (h₁:Voiced h₂ π F x) (a:Numerator) :
    Voiced h₂ π (a.eval F) (fun η=>a.eval (x η)):=by
  simpa only [Numerator.eval,pow_two] using
    (((Voiced.start h₂ π b a.base).sub ((Voiced.start h₂ π b a.trace).mul h₁)).add
      ((Voiced.start h₂ π b a.high).mul (h₁.mul h₁)))

theorem Voiced.all_at (h₂:(2:O)∈maximalIdeal O) (hπ:Ray.Positioned π θ)
    (l:List J) (a:J→Numerator) (w:J→I (n+1)×I b) :
    Voiced h₂ π (cascade l a (tooth ∘ w))
      (fun η:Pulse.Test b=>cascade l a (Pulse.duplex θ η ∘ w)):=by
  induction l with
  | nil => simpa [cascade] using Voiced.start h₂ π b 1
  | cons j l ih =>
    simpa only [cascade,List.map_cons,List.prod_cons,Function.comp_apply] using
      ((Voiced.tooth_at h₂ hπ (w j)).eval_at (a j)).mul ih


theorem Voiced.replace (h₁:Voiced h₂ π F x)
    (he:wrap b ∣ tame (specialize h₂ n) G-tame (specialize h₂ n) F) :
    Voiced h₂ π G x:=by
  obtain ⟨c,hc,h₃⟩:=h₁
  exact ⟨c,((reduce_iff _ _ _).mpr he).trans hc,h₃⟩

theorem Voiced.number (h₂:(2:O)∈maximalIdeal O) (π:RootRing O n→+*K₂) (b a:ℕ) :
    Voiced h₂ π (a:Sheet O) (fun _:Pulse.Test b=>(a:K₂)):=by
  simpa only [Int.cast_natCast] using Voiced.start h₂ π b (a:ℤ)

theorem tome_wrap (h₂:(2:O)∈maximalIdeal O) (n:ℕ)
    {x:I N×I b→O} {P:I N→Tape} {u:Oˣ}
    (hp:∀j:I N,wrap b ∣ P (Pulse.unbeam u N j)-stamp (fun k=>x (j,k))) :
    wrap b ∣ tame (specialize h₂ n) (stamp P)-tame (specialize h₂ n) (press (beam u x)):=by
  have ha (i:I N): wrap b ∣ P i-stamp (fun k=>beam u x (i,k)):=by
    have he:=hp (Dyadic.red N u.val*i)
    rw [Pulse.unbeam,←mul_assoc,←map_mul,Units.inv_mul,map_one,one_mul] at he
    exact he
  have h₀:C (wrap b:Tape) ∣ stamp P-press (beam u x):=by
    change C (wrap b:Tape) ∣ stamp P - stamp (fun i:I N=>stamp (fun k=>beam u x (i,k)))
    rw [stamp,stamp,←sum_sub_distrib]
    refine dvd_sum fun i _=>?_
    rw [←sub_mul,←map_sub]
    exact dvd_mul_of_dvd_left (map_dvd C (ha i)) _
  obtain ⟨Q,hQ⟩:=h₀
  rw [←map_sub,hQ,map_mul,extend_wrap]
  exact dvd_mul_right _ _

end ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000
namespace ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver.CM AxisPair
open ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Ink PowerSeries Finset IsLocalRing
open ReciprocalSums.Frobenius ReciprocalSums.Selmer
open scoped Classical
local notation "K₂" => ℂ_[2]
local notation "O" => ℤ_[2]
variable {n h b N r:ℕ} {J:Type} {h₂:(2:O)∈maximalIdeal O}
  {π:RootRing O n→+*K₂} {θ:Pulse.Test (n+1)}
  {F G:Sheet O} {x y:Pulse.Test b→K₂}

open PowerSeries.WithPiTopology Filter
open scoped PowerSeries.WithPiTopology Topology

theorem stride_ext {u v:Tape} (he:∀b:ℕ,reduce O b u=reduce O b v) : u=v:=by
  exact limit_eq highTarget tendsto_const_nhds tendsto_const_nhds
    (Eventually.of_forall fun b=>(reduce_iff _ _ _).mp (he b))

theorem stride_add (s t:O) : stride (s+t)=stride s*stride t:=binomialSeries_add s t

theorem stride_nat (a:ℕ) : stride (a:O)=(1+PowerSeries.X:Tape)^a:=binomialSeries_nat a

theorem stride_neg (s:O) : stride (-s)=ReciprocalSums.DescentCohomology.Ink.turn (stride s):=by
  have h (a:ℕ): stride (a:O)*ReciprocalSums.DescentCohomology.Ink.turn (stride (a:O))=1:=by
    rw [stride_nat,map_pow,turn_unit,←mul_pow]
    change ((↑knot:Tape)*↑(knot⁻¹))^a=1
    rw [Units.mul_inv,one_pow]
  have hl:=stride_limit s
  have hk:=hl.mul ((turn_continuous.tendsto (stride s)).comp hl)
  have he:stride s*ReciprocalSums.DescentCohomology.Ink.turn (stride s)=1:=by
    refine tendsto_nhds_unique hk (tendsto_const_nhds.congr' ?_)
    refine Eventually.of_forall fun i=>?_
    simpa only [stride_nat,Function.comp_apply] using (h (Dyadic.red i s).val).symm
  have hh:stride (-s)*stride s=1:=by
    rw [←stride_add,neg_add_cancel,←Nat.cast_zero (R:=O),stride_nat,pow_zero]
  exact left_inv_eq_right_inv hh he

theorem tooth_limit (w:I N×O) :
    Tendsto (fun b=>tooth (w.1,Dyadic.red b w.2)) highPass (𝓝 (toothLimit w)) :=
  (((continuous_C (R:=Tape)).tendsto _).comp (stride_limit w.2)).mul tendsto_const_nhds

theorem cascade_limit {J:Type} (l:List J) (a:J→Numerator) (w:J→I N×O) :
    Tendsto (fun b=>cascade l a (fun j=>tooth ((w j).1,Dyadic.red b (w j).2)))
      highPass (𝓝 (cascade l a (toothLimit ∘ w))):=by
  induction l with
  | nil=>simp only [cascade,List.map_nil,List.prod_nil]; exact tendsto_const_nhds
  | cons j l ih=>
    have h:=tooth_limit (w j)
    have H:=((tendsto_const_nhds (x:=((a j).base:Sheet O))).sub
      ((tendsto_const_nhds (x:=((a j).trace:Sheet O))).mul h)).add
        ((tendsto_const_nhds (x:=((a j).high:Sheet O))).mul (h.pow 2))
    exact H.mul ih

theorem shrink_limit : Tendsto (fun b:ℕ=>(2:Sheet O)^b) highPass (𝓝 0):=by
  have h:Tendsto (fun i:ℕ=>((2^i : ℕ):O)) highPass (𝓝 0) := by
    apply ReciprocalSums.DescentCohomology.Turn.padic
    intro j
    filter_upwards [highTarget.eventually (eventually_ge_atTop j)] with i hi
    rw [map_zero,map_natCast,CharP.cast_eq_zero_iff _ (2^j)]
    exact pow_dvd_pow _ hi
  have hl:=((continuous_C (R:=Tape)).tendsto _).comp (((continuous_C (R:=O)).tendsto _).comp h)
  simpa only [Function.comp_def,map_natCast,map_zero,Nat.cast_pow,Nat.cast_ofNat,map_pow,map_ofNat] using hl


theorem live_credits (h₂:(2:O)∈maximalIdeal O) (n:ℕ) {A:ℤ} (ha:A≠0) :
    IsUnit (live h₂ n ((shroud n:Sheet O)*A)):=by
  have he:IsUnit (live h₂ n 2):=by
    rw [live,RingHom.comp_apply,map_ofNat]
    exact IsLocalization.Away.algebraMap_isUnit _
  have hr:IsUnit (live h₂ n (A:Sheet O)):=by
    have hh:=den_unit (live h₂ n) he (d:=(A:O)) (Int.cast_ne_zero.mpr ha)
    simpa only [map_intCast] using hh
  rw [map_mul]
  apply IsUnit.mul _ hr
  simp only [shroud,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,map_mul,map_pow]
  exact ((he.pow _).mul (he.pow _)).mul he

end ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
end

/-! # The opposite product in precisely the same bounded fibre -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000
namespace ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver.CM AxisPair
open ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Ink PowerSeries Finset IsLocalRing
open ReciprocalSums.Frobenius ReciprocalSums.Selmer
open scoped Classical
local notation "K₂" => ℂ_[2]
local notation "O" => ℤ_[2]
variable {n h b N r:ℕ} {J:Type} {h₂:(2:O)∈maximalIdeal O}
  {π:RootRing O n→+*K₂} {θ:Pulse.Test (n+1)}
  {F G:Sheet O} {x y:Pulse.Test b→K₂}

open PowerSeries.WithPiTopology Filter
open scoped PowerSeries.WithPiTopology Topology
open ReciprocalSums.DescentCohomology.Ink

theorem vanish (h₂:(2:O)∈maximalIdeal O) (n:ℕ) :
    live h₂ n (test PowerSeries.X n)=0:=by
  have h:tame (specialize h₂ n) (test (PowerSeries.X:Sheet O) n)=0:=by
    change PowerSeries.map (specialize h₂ n) (swapVars O (test PowerSeries.X n))=0
    rw [swap_test]
    exact (lift_kernel _ (specialize_kernel h₂ n) _).mpr (dvd_refl _)
  rw [live,RingHom.comp_apply,h,map_zero]

theorem from_test (h₂:(2:O)∈maximalIdeal O)
    (hv:testMap (test PowerSeries.X n) F ∣ testMap (test PowerSeries.X n) G) :
    live h₂ n F ∣ live h₂ n G:=by
  obtain ⟨k,a,b,h⟩:=clear_test hv
  have hu:IsUnit (live h₂ n 2):=by
    rw [live,RingHom.comp_apply,map_ofNat]
    exact IsLocalization.Away.algebraMap_isUnit _
  apply (hu.pow k).dvd_mul_left.mp
  rw [←map_pow,←map_mul,h,map_add,map_mul,vanish,zero_mul,zero_add,map_mul]
  exact dvd_mul_right _ _

theorem tooth_skew (h₂:(2:O)∈maximalIdeal O) (w:I (n+1)×O) :
    live h₂ n (Ink.skew (toothLimit w))=live h₂ n (toothLimit (-w)):=by
  let A:=live h₂ n
  let y:=A (1+PowerSeries.X)
  let z:=A (Ink.skew (1+PowerSeries.X))
  have hv:y^(2^n:ℕ)+1=0:=by
    have h:=vanish h₂ n
    unfold test at h
    rw [map_add,map_pow,map_one] at h
    exact h
  have hy:y^(2^(n+1):ℕ)=1:=by
    rw [pow_succ,pow_mul,add_eq_zero_iff_eq_neg.mp hv,neg_sq,one_pow]
  have hz:y*z=1:=by
    rw [show y*z=A ((1+PowerSeries.X)*Ink.skew (1+PowerSeries.X)) from (map_mul A _ _).symm,skew_X,map_one]
  have hb (i:I (n+1)) : y^(-i).val=z^i.val := by
    calc
      _ = y^(-i).val*(y^i.val*z^i.val) := by rw [←mul_pow,hz,one_pow,mul_one]
      _ = z^i.val := by rw [←mul_assoc,←power_add hy,neg_add_cancel,ZMod.val_zero,pow_zero,one_mul]
  rw [toothLimit,toothLimit,map_mul Ink.skew,skew_C,map_pow Ink.skew]
  change A (C (Ink.turn (stride w.2))*Ink.skew (1+PowerSeries.X)^w.1.val)=
    A (C (stride (-w.2))*(1+PowerSeries.X)^(-w.1).val)
  rw [stride_neg,map_mul,map_mul,map_pow,map_pow]
  exact congrArg (fun t=>A (C (Ink.turn (stride w.2)))*t) (hb w.1).symm

theorem cascade_apply {A B:Type} [CommRing A] [CommRing B]
    (φ:A→+*B) (l:List J) (a:J→Numerator) (f:J→A) :
    φ (cascade l a f)=cascade l a (φ ∘ f):=by
  induction l with
  | nil => simp [cascade]
  | cons j l ih =>
    change φ ((a j).eval (f j)*cascade l a f)=(a j).eval (φ (f j))*cascade l a (φ ∘ f)
    simp only [map_mul,ih,Numerator.eval,map_add,map_sub,map_pow,map_intCast]

end ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
end
/-! # Two real rows compared before taking any limit

The allowance for the two independent divisibility errors remains
explicit. Neither error is represented by a new interpolation
hypothesis. Both live in the same projected geometric address law.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000
namespace ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.EllipticCurves.Center.Receiver.CM CM.AxisPair
open ReciprocalSums.Selmer ReciprocalSums.Frobenius Finset ReciprocalSums.DescentCohomology.Ink
open ReciprocalSums.EllipticCurves.Horizontal IsLocalRing
open scoped Classical
local notation "K₂" => ℂ_[2]
local notation "k₂" => ℚ_[2]
local notation "A₂" => PadicAlgCl 2
local notation "G₂" => Γ ℚ_[2]
local notation "O" => ℤ_[2]
variable {m:ℚ} {n h N:ℕ} {Z:Points (m:K₂)→+K₂}
    {ζ:A₂} {α:I N→Tate.U N} {γ:I N→G₂}
    {B:Type} [AddCommGroup B] [Fintype B]
    {f:G₂} {c:Oˣ} {v:ℕ→L}

open CM.AxisPair.Solving ReciprocalSums.OnePlace ReciprocalSums.EllipticCurves.Derivative
open CM.Dyadic ReciprocalSums.EllipticCurves.Good ReciprocalSums.QuadraticOrders
variable {J A M:Type} [AddCommGroup A] [AddCommGroup M]
  {b K:ℕ} {ε:ℚ} {χ:Quad ℚ} {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k}
  {hs:Splits χ} {b₀:GI} {ξ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}


variable {r:ℕ}

theorem charge_eq {Q V R:I (n+1)×I h→Geom (m:k₂)}
    {x z:I (n+1)×I h→O}
    {η:Pulse.Test h} {θ:Pulse.Test (n+1)} (ht:θ.IsPrimitive)
    {g:K₂} (Z:Points (m:K₂)→+K₂)
    (hQ:listen m Z (Pulse.duplex θ η) Q=g * facet x θ η)
    (hR:listen m Z (Pulse.duplex θ η) (filtered m R)=g * facet z θ η)
    (hD:(2:ℕ)^r • R=filtered m V-Q) :
    g * ((shroud n:K₂)*facet x θ η+(2:K₂)^r*facet z θ η) =
      (shroud n:K₂)^2*listen m Z (Pulse.duplex θ η) V := by
  have h₂:=congrArg (listen m Z (Pulse.duplex θ η)) hD
  rw [map_nsmul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,map_sub,hQ,listen_filtered m Z ht] at h₂
  rw [listen_filtered m Z ht] at hR
  linear_combination (shroud n:K₂) * h₂ - (2:K₂)^r * hR

theorem measured_charge
    (sm:Sample K ε m)
    (he:∀j:ZI,ρ j=0 ↔ ‖emb b₀ (algebraMap ZI AA j)‖<1)
    (hb:∀w i,Tate.Wire.Rotor ρ w i→(ξ i).toAdd=c.val*log4 w)
    (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ))
    {u:I (n+1)→Tate.U (n+1)} {g:I (n+1)→G₂} (mu:High.Mark ζ u g)
    (hf:cyclo 2 f) (hfix:f ζ=ζ) (hv:Compatible f v)
    (hZ:NormalLog (m:=m) Z)
    (hh:n+1≤b) {ψ:cutGroup χ→*Digit h} (e:b≤h)
    {p:G₂→*Multiplicative (I b)} (hp:project (shrink e) (branchMap hs b₀ ψ)=p)
    (ht:∀σ∈inertia,p σ=1)
    {Q:I (n+1)×I b→Geom (m:k₂)} {x:I (n+1)×I b→O}
    {V:I (n+1)×I h→Geom (m:k₂)}
    (hq:Rebuilt m Z Q g ζ (inertiaAddress c (n+1) b) f (v b) b
      ((combine (branchMap hs b₀ ((shave (n+1)).comp ξ)) p) f).toAdd x)
    (hd:LocalDiff r (Tr (keep (n+1) e) _ (filtered m V)) Q
      (fun σ=>(combine (branchMap hs b₀ ((shave (n+1)).comp ξ)) p σ).toAdd))
    :
    let d:=((branchMap hs b₀ (Angle.both (n+1) ξ (squeeze e ψ))) f).toAdd
    ∃z:I (n+1)×I b→O,∀(θ:Pulse.Test (n+1)) (η:Pulse.Test b), θ.IsPrimitive →
      gateValue hζ c f v d θ η * ((shroud n:K₂)*facet x θ η+(2:K₂)^r*facet z θ η) =
        (shroud n:K₂)^2*listen m Z (Pulse.duplex θ η) (Tr (keep (n+1) e) _ V):=by
  intro d
  let t':=branchMap hs b₀ (Angle.both (n+1) ξ (squeeze e ψ))
  have ht':t'=combine (branchMap hs b₀ ((shave (n+1)).comp ξ)) p:=by
    unfold t'
    rw [Pulse.branch_join,squeezed,hp]
  have htq:∀σ∈inertia,branchMap hs b₀ (squeeze e ψ) σ=1:=by
    rw [squeezed,hp];exact ht
  obtain ⟨R,hR,hR'⟩:=hd
  have hS:Shift t' R:=by
    rw [ht']
    intro σ i
    simpa only [add_sub_cancel_right] using hR' σ
      (i+(combine (branchMap hs b₀ ((shave (n+1)).comp ξ)) p σ).toAdd)
  have h₂:(2:ℕ)^r • R=filtered m (Tr (keep (n+1) e) _ V)-Q:=by
    rw [←tr_filtered];exact funext hR
  obtain ⟨z,hz⟩:=exact_measuring sm he hb hζ mu hf hfix hv hZ hh htq hS
  rw [←ht'] at hq
  refine ⟨z,fun θ η hθ=>?_⟩
  exact charge_eq hθ Z (hq.listens mu hζ θ η) (hz.listens mu hζ θ η) h₂

def Duet (n r b:ℕ) (l:List J) (a:J→Numerator) (w:J→I (n+1)×I b)
    (x y:I (n+1)×I b→O) : Prop :=
  ∃z z':I (n+1)×I b→O,
    ∀(θ:Pulse.Test (n+1)) (η:Pulse.Test b), θ.IsPrimitive →
    (shroud n:K₂)*facet x θ η + (2:K₂)^r*facet z θ η =
      cascade l a (Pulse.duplex θ η ∘ w)*2*
        ((shroud n:K₂)*facet y θ η + (2:K₂)^r*facet z' θ η)

theorem duet
    (sm:Sample K ε m)
    (he:∀j:ZI,ρ j=0 ↔ ‖emb b₀ (algebraMap ZI AA j)‖<1)
    (hb:∀w i,Tate.Wire.Rotor ρ w i→(ξ i).toAdd=c.val*log4 w)
    (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ))
    {u:I (n+1)→Tate.U (n+1)} {g:I (n+1)→G₂} (mu:High.Mark ζ u g)
    (hf:cyclo 2 f) (hfix:f ζ=ζ) (hv:Compatible f v)
    (hZ:NormalLog (m:=m) Z)
    (hh:n+1≤b) {ψ:cutGroup χ→*Digit h} (e:b≤h)
    {p:G₂→*Multiplicative (I b)} (hp:project (shrink e) (branchMap hs b₀ ψ)=p)
    (ht:∀σ∈inertia,p σ=1)
    {Q:I (n+1)×I b→Geom (m:k₂)} {x:I (n+1)×I b→O}
    {r:ℕ} {V H:I (n+1)×I h→Geom (m:k₂)}
    (hq:Rebuilt m Z Q g ζ (inertiaAddress c (n+1) b) f (v b) b
      ((combine (branchMap hs b₀ ((shave (n+1)).comp ξ)) p) f).toAdd x)
    (hd:LocalDiff r (Tr (keep (n+1) e) _ (filtered m V)) Q
      (fun σ=>(combine (branchMap hs b₀ ((shave (n+1)).comp ξ)) p σ).toAdd))
    {Q':I (n+1)×I b→Geom (m:k₂)} {y:I (n+1)×I b→O}
    (hq':Rebuilt m Z Q' g ζ (inertiaAddress c (n+1) b) f (v b) b
      ((combine (branchMap hs b₀ ((shave (n+1)).comp ξ)) p) f).toAdd y)
    (hd':LocalDiff r (Tr (keep (n+1) e) _ (filtered m H)) Q'
      (fun σ=>(combine (branchMap hs b₀ ((shave (n+1)).comp ξ)) p σ).toAdd))
    {l:List J} {a:J→Numerator} {w:J→I (n+1)×I h}
    (hL:V=eraseAt l a w ((2:ℤ) • H)) :
    Duet n r b l a (keep (n+1) e ∘ w) x y:=by
  obtain ⟨z,hz⟩:=measured_charge sm he hb hζ mu hf hfix hv hZ hh e hp ht hq hd
  obtain ⟨z',hz'⟩:=measured_charge sm he hb hζ mu hf hfix hv hZ hh e hp ht hq' hd'
  have h₁:=congrArg (Tr (keep (n+1) e) _) hL
  rw [tr_erase,map_zsmul] at h₁
  refine ⟨z,z',fun θ η hθ=>?_⟩
  let d:=((branchMap hs b₀ (Angle.both (n+1) ξ (squeeze e ψ))) f).toAdd
  apply mul_left_cancel₀ (gate_ne hζ c hv d hh hθ η)
  have hl:=hz θ η hθ
  have hr:=hz' θ η hθ
  rw [h₁,listen_erase,map_zsmul,zsmul_eq_mul,Int.cast_ofNat] at hl
  rw [hl,mul_left_comm (gateValue hζ c f v d θ η) (_*2),hr]
  ring

end ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000
namespace ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver.CM AxisPair
open ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Ink PowerSeries Finset IsLocalRing
open ReciprocalSums.Frobenius ReciprocalSums.Selmer
open scoped Classical
local notation "K₂" => ℂ_[2]
local notation "O" => ℤ_[2]
variable {n h b N r:ℕ} {J:Type} {h₂:(2:O)∈maximalIdeal O}
  {π:RootRing O n→+*K₂} {θ:Pulse.Test (n+1)}
  {F G:Sheet O} {x y:Pulse.Test b→K₂}


theorem Duet.envelope {l:List J} {a:J→Numerator} {w:J→I (n+1)×I b}
    {x y:I (n+1)×I b→O}
    (ht:Duet n r b l a w x y) (h₂:(2:O)∈maximalIdeal O)
    {P P':I (n+1)→Tape} {u:Oˣ}
    (hp:∀j:I (n+1),wrap b ∣ P (Pulse.unbeam u (n+1) j)-stamp (fun k=>x (j,k)))
    (hp':∀j:I (n+1),wrap b ∣ P' (Pulse.unbeam u (n+1) j)-stamp (fun k=>y (j,k))) :
    let Φ:=tame (specialize h₂ n)
    let E:=cascade l a (tooth ∘ ReciprocalSums.DescentCohomology.Ink.relabel (n+1) b u ∘ w)
    ∃U V:Sheet O,wrap b ∣ Φ ((shroud n:Sheet O)*stamp P+(2:Sheet O)^r*U)-
      Φ (E*2*((shroud n:Sheet O)*stamp P'+(2:Sheet O)^r*V)):=by
  intro Φ E
  obtain ⟨z,z',hz⟩:=ht
  obtain ⟨ζ,hζ⟩:=HasEnoughRootsOfUnity.exists_isPrimitiveRoot K₂ (2^(n+1))
  obtain ⟨θ,hθ⟩:∃θ:Pulse.Test (n+1),θ.IsPrimitive :=
    ⟨_,AddChar.zmodChar_primitive_of_primitive_root _ hζ⟩
  obtain ⟨π,hπ⟩:=Ray.positioned hθ
  have hx:=(Voiced.press_at h₂ hπ (beam u x)).replace (tome_wrap h₂ n hp)
  have hy:=(Voiced.press_at h₂ hπ (beam u y)).replace (tome_wrap h₂ n hp')
  have hv:=Voiced.press_at h₂ hπ (beam u z)
  have hv':=Voiced.press_at h₂ hπ (beam u z')
  have ha:Voiced h₂ π 2 (fun _:Pulse.Test b=>(2:K₂)):=by
    simpa only [Nat.cast_ofNat] using Voiced.number h₂ π b 2
  have hs:=Voiced.number h₂ π b (shroud n)
  have hr:Voiced h₂ π ((2:Sheet O)^r) (fun _:Pulse.Test b=>(2:K₂)^r):=by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using Voiced.number h₂ π b (2^r)
  have he:=Voiced.all_at h₂ hπ l a (ReciprocalSums.DescentCohomology.Ink.relabel (n+1) b u ∘ w)
  refine ⟨press (beam u z),press (beam u z'),?_⟩
  apply ((hs.mul hx).add (hr.mul hv)).agree
    ((he.mul ha).mul ((hs.mul hy).add (hr.mul hv'))) hπ.1
  intro η
  rw [facet_beam,facet_beam,facet_beam,facet_beam]
  exact hz (inverseTest u θ) η (primitive_test u hθ)

end ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000
namespace ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver.CM AxisPair
open ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Ink PowerSeries Finset IsLocalRing
open ReciprocalSums.Frobenius ReciprocalSums.Selmer
open scoped Classical
local notation "K₂" => ℂ_[2]
local notation "O" => ℤ_[2]
variable {n h b N r:ℕ} {J:Type} {h₂:(2:O)∈maximalIdeal O}
  {π:RootRing O n→+*K₂} {θ:Pulse.Test (n+1)}
  {F G:Sheet O} {x y:Pulse.Test b→K₂}

open PowerSeries.WithPiTopology Filter
open scoped PowerSeries.WithPiTopology Topology


/-- Exponent signs are preserved here: no replacement by a primitive
divisor and no lower bound substituted for an exact identity. -/
theorem common_credit (h₂:(2:O)∈maximalIdeal O)
    (l:List J) (a:J→Numerator) (w:J→I (n+1)×O)
    (he:∀b:ℕ,n+1≤b→
      let Φ:=tame (specialize h₂ n)
      let E:=cascade l a (fun j=>tooth ((w j).1,Dyadic.red b (w j).2))
      ∃U V:Sheet O,wrap b ∣ Φ ((shroud n:Sheet O)*F+(2:Sheet O)^b*U)-
        Φ (E*2*((shroud n:Sheet O)*G+(2:Sheet O)^b*V))) :
    live h₂ n F=live h₂ n (cascade l a (toothLimit ∘ w))*2*live h₂ n G:=by
  let E:=fun b:ℕ=>cascade l a (fun j=>tooth ((w j).1,Dyadic.red b (w j).2))
  let E₀:=cascade l a (toothLimit ∘ w)
  let Φ:=tame (specialize h₂ n)
  have hx (b:ℕ):∃U V:Sheet O,n+1≤b→wrap b ∣ Φ ((shroud n:Sheet O)*F+(2:Sheet O)^b*U)-
      Φ (E b*2*((shroud n:Sheet O)*G+(2:Sheet O)^b*V)):=by
    by_cases hb:n+1≤b
    · obtain ⟨u,v,hv⟩:=he b hb
      exact ⟨u,v,fun _=>hv⟩
    exact ⟨0,0,fun h=>False.elim (hb h)⟩
  choose U V h using hx
  obtain ⟨U₀,hU⟩:=sheet_limit highPass U
  obtain ⟨V₀,hV⟩:=sheet_limit highPass V
  have hE:Tendsto E highPass (𝓝 E₀):=cascade_limit l a w
  have hL:=(tendsto_const_nhds (x:=(shroud n:Sheet O)*F)).add (shrink_limit.mul hU)
  have hR:=(hE.mul (tendsto_const_nhds (x:=(2:Sheet O)))).mul
    ((tendsto_const_nhds (x:=(shroud n:Sheet O)*G)).add (shrink_limit.mul hV))
  rw [zero_mul,add_zero] at hL hR
  have hh:Φ ((shroud n:Sheet O)*F)=Φ (E₀*2*((shroud n:Sheet O)*G)):=by
    exact specialize_limit h₂ highTarget hL hR
      ((highTarget.eventually (eventually_ge_atTop (n+1))).mono h)
  have hk:live h₂ n ((shroud n:Sheet O)*F)=live h₂ n (E₀*2*((shroud n:Sheet O)*G)):=
    congrArg (ReciprocalSums.EllipticCurves.Horizontal.bounded (PowerSeries (RootRing O n))) hh
  have hu:IsUnit (live h₂ n (shroud n:Sheet O)):=by
    simpa only [Int.cast_one,mul_one] using live_credits h₂ n (show (1:ℤ)≠0 by decide)
  simp only [map_mul,map_ofNat] at hk
  apply hu.mul_right_inj.mp
  rw [hk]
  change live h₂ n E₀ * 2 * (live h₂ n (shroud n:Sheet O)*live h₂ n G) =
    live h₂ n (shroud n:Sheet O)*(live h₂ n E₀*2*live h₂ n G)
  ring

theorem skew_zero (h₂:(2:O)∈maximalIdeal O) (hz:live h₂ n F=0) :
    live h₂ n (Ink.skew F)=0:=by
  have hh:testMap (test PowerSeries.X n) (0:Sheet O) ∣ testMap (test PowerSeries.X n) F:=
    test_of_tame _ (specialize_surj h₂ n) (specialize_kernel h₂ n)
      (by change live h₂ n 0 ∣ live h₂ n F; rw [hz]; exact dvd_zero _)
  have h:=from_test h₂ (skew_divides hh)
  simpa only [map_zero,zero_dvd_iff] using h

theorem flipped_live (h₂:(2:O)∈maximalIdeal O) (P:I (n+1)→Tape) :
    live h₂ n (Ink.skew (stamp P)) = live h₂ n (stamp (flippedRow P)) := by
  have hd : testMap (test PowerSeries.X n) (0:Sheet O) ∣
      testMap (test PowerSeries.X n) (Ink.skew (stamp P) - stamp (flippedRow P)) := by
    rw [map_zero,map_sub,skew_stamp]
    exact zero_dvd_iff.mpr (sub_self (testMap (test PowerSeries.X n) (stamp (flippedRow P))))
  have ht:=from_test h₂ hd
  rw [map_zero,zero_dvd_iff,map_sub] at ht
  exact sub_eq_zero.mp ht


theorem common_reverse (h₂:(2:O)∈maximalIdeal O) {P H:I (n+1)→Tape}
    (l:List J) (a:J→Numerator) (v w:J→I (n+1)×O)
    (hv:∀j∈l,v j= -w j)
    (hd:live h₂ n (stamp P)=live h₂ n (cascade l a (toothLimit ∘ w))*2*live h₂ n (stamp H)) :
    live h₂ n (stamp (flippedRow P))=
      live h₂ n (cascade l a (toothLimit ∘ v))*2*live h₂ n (stamp (flippedRow H)):=by
  have he:live h₂ n (Ink.skew (cascade l a (toothLimit ∘ w)))=
      live h₂ n (cascade l a (toothLimit ∘ v)):=by
    rw [cascade_apply Ink.skew,cascade_apply,cascade_apply (live h₂ n)]
    unfold cascade
    apply congrArg List.prod
    apply List.map_congr_left
    intro j hj
    simp only [Function.comp_apply,hv j hj,tooth_skew]
  have hz:live h₂ n (stamp P-cascade l a (toothLimit ∘ w)*2*stamp H)=0:=by
    rw [map_sub,map_mul,map_mul,map_ofNat,hd,sub_self]
  have h:=skew_zero h₂ hz
  rw [map_sub,map_mul,map_mul,map_ofNat,map_sub,map_mul,map_mul,map_ofNat,he,
    flipped_live,flipped_live] at h
  exact sub_eq_zero.mp h

end ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
end
