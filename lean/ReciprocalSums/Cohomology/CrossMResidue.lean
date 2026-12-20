import ReciprocalSums.Cohomology.CrossMSlot
import ReciprocalSums.PrincipalSeries.Sweep
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed (representative repr_val)
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix
open scoped Classical Topology
local notation "O" => ℤ_[2]
variable {m₀ m₁:ℚ} {χ:Quad ℚ} {I:Type} {U:Axes (Geom m₀ m₁)} {u:Ultrafilter I}
    {a:I→ℕ} {P Q:I→Geom m₀ m₁}

def residue (U:Axes (Geom m₀ m₁)) (u:Ultrafilter I) (a:I→ℕ) (P:I→Geom m₀ m₁):ReciprocalSums.EllipticCurves.Evaluation.V O:=
  fun l=>atU u (fun i=>(ReciprocalSums.EllipticCurves.Inert.integral U (a i) (P i) l:O))

abbrev BoundedAt (u:Ultrafilter I) (a:I→ℕ) (P:I→Geom m₀ m₁):Prop:=
  ∀ᶠ i in (u:Filter I),(2:ℕ)^(a i) • P i=0

theorem residue_event (U:Axes (Geom m₀ m₁)) (ha:Tendsto a (u:Filter I) atTop)
    (hp:BoundedAt u a P) (b:ℕ) :
    ∀ᶠ i in (u:Filter I),slot U b (residue U u a P)=(2^(a i-b):ℕ) • P i:=by
  have ht:Tendsto (fun i=>fun l=>(ReciprocalSums.EllipticCurves.Inert.integral U (a i) (P i) l:O))
      (u:Filter I) (𝓝 (residue U u a P)):=tendsto_pi_nhds.mpr fun l=>toU u _
  filter_upwards [ha.eventually (eventually_ge_atTop b),hp,slot_event U b ht] with i hi hi' he
  exact he.symm.trans (slot_step U hi hi')

theorem residue_iff (U:Axes (Geom m₀ m₁)) (ha:Tendsto a (u:Filter I) atTop)
    (hp:BoundedAt u a P) (hq:BoundedAt u a Q):
    residue U u a P=residue U u a Q ↔
    ∀b:ℕ,∀ᶠ i in (u:Filter I),(2:ℕ)^(a i-b) • P i=(2:ℕ)^(a i-b) • Q i:=by
  constructor
  · intro he b
    filter_upwards [residue_event U ha hp b,residue_event U ha hq b] with i h₁ h₂
    rw [←h₁,←h₂,he]
  intro h
  apply slot_ext U
  intro b
  obtain ⟨i,h₁,h₂,h₃⟩:=((residue_event U ha hp b).and
    ((residue_event U ha hq b).and (h b))).exists
  exact h₁.trans (h₃.trans h₂.symm)

theorem residue_zero (U:Axes (Geom m₀ m₁)) (ha:Tendsto a (u:Filter I) atTop)
    (h:∀ᶠ i in (u:Filter I),P i=0):residue U u a P=0:=by
  have hp:BoundedAt u a P:=h.mono fun i hi=>by rw [hi,smul_zero]
  apply slot_ext U
  intro b
  obtain ⟨i,h₁,h₂⟩:=((residue_event U ha hp b).and h).exists
  rw [map_zero,h₁,h₂,smul_zero]

theorem residue_add (U:Axes (Geom m₀ m₁)) (ha:Tendsto a (u:Filter I) atTop)
    (hp:BoundedAt u a P) (hq:BoundedAt u a Q):
    residue U u a (fun i=>P i+Q i)=residue U u a P+residue U u a Q:=by
  have ht:BoundedAt u a (fun i=>P i+Q i):=by
    filter_upwards [hp,hq] with i h₁ h₂
    rw [smul_add,h₁,h₂,add_zero]
  apply slot_ext U
  intro b
  obtain ⟨i,h₁,h₂,h₃⟩:=((residue_event U ha hp b).and
    ((residue_event U ha hq b).and (residue_event U ha ht b))).exists
  rw [map_add,h₁,h₂,h₃,smul_add]

theorem residue_action (U:Axes (Geom m₀ m₁)) (ha:Tendsto a (u:Filter I) atTop)
    (hp:BoundedAt u a P) (x:I→cutGroup χ):
    residue U u a (fun i=>move m₀ m₁ (x i) (P i))=
      TateImage.limit u (overCut U χ) x *ᵥ residue U u a P:=by
  have ht:BoundedAt u a (fun i=>move m₀ m₁ (x i) (P i)):=by
    filter_upwards [hp] with i hi
    rw [←map_nsmul,hi,map_zero]
  apply slot_ext U
  intro b
  obtain ⟨i,h₁,h₂,h₃⟩:=((residue_event U ha hp b).and
    ((residue_event U ha ht b).and
      (slot_motion (u:=u) U b x (residue U u a P)))).exists
  rw [h₂,h₃,h₁,map_nsmul]

variable {R:Type} [AddCommGroup R] [Module O R]

lemma slot_approx (U:Axes (Geom m₀ m₁)) (b:ℕ) (f:R→+ReciprocalSums.EllipticCurves.Evaluation.V O) (c:O) (x:R):
    slot U b (f (c • x))=(PadicInt.toZModPow b c).val • slot U b (f x):=by
  let t:ℕ:=(PadicInt.toZModPow b c).val
  have h:c-(t:O)∈(Ideal.span {((2:ℕ):O)^b}:Ideal O):=by
    rw [←PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,map_natCast]
    exact sub_eq_zero.mpr (ZMod.natCast_zmod_val _).symm
  obtain ⟨v,hv⟩:=Ideal.mem_span_singleton.mp h
  rw [←map_nsmul,←map_nsmul,←Nat.cast_smul_eq_nsmul (R:=O),←sub_eq_zero,←map_sub,
    ←map_sub,←sub_smul,show c-((PadicInt.toZModPow b c).val:O)=_ from hv,
    mul_smul,←Nat.cast_pow,Nat.cast_smul_eq_nsmul,map_nsmul,map_nsmul,slot_tors]

theorem scalars (U:Axes (Geom m₀ m₁)) (f:R→+ReciprocalSums.EllipticCurves.Evaluation.V O) (c:O) (x:R):
    f (c • x)=c • f x:=by
  apply slot_ext U
  intro b
  exact (slot_approx U b f c x).trans (slot_approx U b (AddMonoidHom.id (ReciprocalSums.EllipticCurves.Evaluation.V O)) c (f x)).symm

def vertical (U:Axes (Geom m₀ m₁)) (u:Ultrafilter I) (a:I→ℕ) (ha:Tendsto a (u:Filter I) atTop)
    (X:I→R→+Geom m₀ m₁) (hx:∀x,BoundedAt u a (fun i=>X i x)):R→ₗ[O]ReciprocalSums.EllipticCurves.Evaluation.V O:=
  let f:R→+ReciprocalSums.EllipticCurves.Evaluation.V O:={
    toFun:=fun x=>residue U u a (fun i=>X i x)
    map_zero':=residue_zero U ha (Eventually.of_forall (fun i=>map_zero (X i)))
    map_add':=fun x y=>by
      change residue U u a (fun i=>X i (x+y))=_
      simp only [map_add]
      exact residue_add U ha (hx x) (hx y) }
  { toFun:=f, map_add':=map_add f, map_smul':=scalars U f }


end ReciprocalSums.CrossPrime.Triad.Shore
end
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed (representative repr_val)
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix
open scoped Classical Topology
local notation "O" => ℤ_[2]
variable {m₀ m₁:ℚ} {W:Type} {d:ℕ}

theorem cost_of_span (U:Axes (Geom m₀ m₁))
    (f:Fin (2^d+1)→W→ReciprocalSums.EllipticCurves.Evaluation.V O)
    (hd:∀i j,i≠j→∃w:W,slot U 1 (f i w)≠slot U 1 (f j w)) :
    d<Module.finrank O (Submodule.span O (Set.range f)):=by
  let L:=Submodule.span O (Set.range f)
  let F:Fin (2^d+1)→L:=fun i=>⟨f i,Submodule.subset_span (Set.mem_range_self i)⟩
  letI hL:Module.Finite O L:=Module.Finite.span_of_finite O (Set.finite_range f)
  let B:=Module.finBasis O L
  let r:=Module.finrank O L
  let code:Fin (2^d+1)→Fin r→ZMod (2^1):=fun i j=>
    PadicInt.toZModPow 1 (B.repr (F i) j)
  have hc:Function.Injective code:=by
    intro i j he
    by_contra hn
    obtain ⟨x,hx⟩:=hd i j hn
    let g:L→+ReciprocalSums.EllipticCurves.Evaluation.V O:=AddMonoidHom.mk' (fun y=>y.val x) (fun _ _=>rfl)
    apply hx
    change (slot U 1).comp g (F i)=(slot U 1).comp g (F j)
    rw [← B.sum_repr (F i),← B.sum_repr (F j),map_sum,map_sum]
    refine Finset.sum_congr rfl fun l _=>?_
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,slot_approx,slot_approx]
    rw [show PadicInt.toZModPow 1 (B.repr (F i) l)=
      PadicInt.toZModPow 1 (B.repr (F j) l) from congrFun he l]
  have h:=Fintype.card_le_of_injective code hc
  rw [Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,ZMod.card,pow_one] at h
  by_contra hn
  have h':r≤d:=le_of_not_gt hn
  exact Nat.not_succ_le_self _ (h.trans (Nat.pow_le_pow_right (by decide) h'))

def rational (P:W→ReciprocalSums.EllipticCurves.Evaluation.V O):W→ReciprocalSums.EllipticCurves.Evaluation.V ℚ_[2]:=fun w j=>algebraMap O ℚ_[2] (P w j)

theorem rational_free {J:Type} [Fintype J] (f:J→W→ReciprocalSums.EllipticCurves.Evaluation.V O)
    (h:LinearIndependent O f):
    LinearIndependent ℚ_[2] (fun j=>rational (f j)):=by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro a ha j
  obtain ⟨b,hb⟩:=IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O) a
  have hi:∀i,∃c:O,algebraMap O ℚ_[2] c=(b:O) • a i:=fun i=>hb i
  choose c hc using hi
  have hz:∑i,c i • f i=0:=by
    funext w l
    apply IsFractionRing.injective O ℚ_[2]
    have hh:=congrArg (fun x:W→ReciprocalSums.EllipticCurves.Evaluation.V ℚ_[2]=>x w l) ha
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,rational,smul_eq_mul] at hh
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,map_zero,map_sum,
      map_mul,hc]
    simp only [Algebra.smul_def,mul_assoc,← Finset.mul_sum,hh,mul_zero]
  have hx:=hc j
  rw [h c hz j,map_zero,Algebra.smul_def] at hx
  exact (mul_eq_zero.mp hx.symm).resolve_left
    ((map_ne_zero_iff _ (IsFractionRing.injective O ℚ_[2])).mpr
      (nonZeroDivisors.ne_zero b.property))

theorem independent_readings (U:Axes (Geom m₀ m₁))
    (f:Fin (2^d+1)→W→ReciprocalSums.EllipticCurves.Evaluation.V O)
    (hd:∀i j,i≠j→∃w:W,slot U 1 (f i w)≠slot U 1 (f j w)) :
    ∃(r:ℕ) (B:Fin r→W→ReciprocalSums.EllipticCurves.Evaluation.V O), d<r ∧
      (∀i,B i∈Submodule.span O (Set.range f)) ∧
      LinearIndependent ℚ_[2] (fun j=>rational (B j)):=by
  let L:=Submodule.span O (Set.range f)
  letI hL:Module.Finite O L:=Module.Finite.span_of_finite O (Set.finite_range f)
  let B:=Module.finBasis O L
  refine ⟨_,fun j=>(B j).val,cost_of_span U f hd,fun i=>(B i).property,rational_free _ ?_⟩
  exact B.linearIndependent.map' L.subtype (LinearMap.ker_eq_bot.mpr L.subtype_injective)


end ReciprocalSums.CrossPrime.Triad.Shore
end


set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed (representative repr_val)
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix
open ReciprocalSums.DescentCohomology.Braid
open scoped Classical Topology
local notation "O" => ℤ_[2]
variable {R I J:Type} [CommRing R] [Algebra O R] [Fintype J]
  {m₀ m₁:ℚ} {u:Ultrafilter I} {v w:I→R} {x y:R}

def Near (u:Ultrafilter I) (v:I→R) (x:R) : Prop :=
  ∀e:ℕ,∀ᶠi in (u:Filter I),(2:R)^e∣v i-x

def anchor (B:Module.Basis J O R) (u:Ultrafilter I) (v:I→R):R:=
  ∑j,atU u (fun i=>B.repr (v i) j) • B j

theorem near_anchor (B:Module.Basis J O R) (u:Ultrafilter I) (v:I→R):
    Near u v (anchor B u v):=by
  intro e
  let c:=fun j=>atU u (fun i=>B.repr (v i) j)
  have hh:∀ᶠ i in (u:Filter I),∀j:J,PadicInt.toZModPow e (B.repr (v i) j)=
      PadicInt.toZModPow e (c j):=by
    refine eventually_all.mpr fun j=>?_
    have ht:Tendsto (fun i=>B.repr (v i) j) (u:Filter I) (𝓝 (c j)):=toU u _
    have hc:Continuous (PadicInt.toZModPow e (p:=2)):=ReciprocalSums.OnePlace.shave_cont e
    exact ((hc.tendsto _).comp ht).eventually
      (show ∀ᶠy in 𝓝 (PadicInt.toZModPow e (c j)),y=PadicInt.toZModPow e (c j)
        from (isOpen_discrete {PadicInt.toZModPow e (c j)}).mem_nhds rfl)
  filter_upwards [hh] with i hi
  change (2:R)^e∣v i-∑j,c j • B j
  conv_rhs => lhs; rw [←B.sum_repr (v i)]
  rw [←Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j _=>?_
  rw [←sub_smul]
  have hd:((2:ℕ):O)^e∣B.repr (v i) j-c j:=by
    rw [←Ideal.mem_span_singleton,←PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,
      hi,sub_self]
  obtain ⟨t,ht⟩:=hd
  rw [ht,mul_smul,Algebra.smul_def,map_pow,map_natCast,Nat.cast_ofNat]
  exact dvd_mul_right _ _

theorem Near.unique (B:Module.Basis J O R) (hx:Near u v x) (hy:Near u v y):x=y:=by
  apply B.repr.injective
  apply Finsupp.ext
  intro j
  apply PadicInt.ext_of_toZModPow.mp
  intro e
  obtain ⟨i,h₁,h₂⟩:=((hx e).and (hy e)).exists
  have hd:(2:R)^e∣x-y:=by
    rw [show x-y=(v i-y)-(v i-x) by abel]
    exact dvd_sub h₂ h₁
  obtain ⟨t,ht⟩:=hd
  have hz:x-y=(((2:ℕ):O)^e) • t:=by
    rw [ht,Algebra.smul_def,map_pow,map_natCast,Nat.cast_ofNat]
  have hc:=congrArg (fun z:R=>B.repr z j) hz
  simp only [map_sub,map_smul,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul] at hc
  rw [←sub_eq_zero,←map_sub,←RingHom.mem_ker,PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton]
  exact ⟨_,hc⟩

theorem Near.mul (hx:Near u v x) (hy:Near u w y):Near u (fun i=>v i*w i) (x*y):=by
  intro e
  filter_upwards [hx e,hy e] with i hi hi'
  rw [show v i*w i-x*y=(v i-x)*w i+x*(w i-y) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hi _) (dvd_mul_of_dvd_right hi' _)

theorem Near.congr (hx:Near u v x)
    (he:∀e:ℕ,∀ᶠ i in (u:Filter I),(2:R)^e∣w i-v i):Near u w x:=by
  intro e
  filter_upwards [hx e,he e] with i hi hi'
  simpa only [sub_add_sub_cancel] using dvd_add hi' hi

theorem Near.unchanged (U:Axes (Geom m₀ m₁)) {t:I→ℕ} (ha:Tendsto t (u:Filter I) atTop)
    (X:I→R→+Geom m₀ m₁) (hx:∀ᶠi in (u:Filter I),∀z,(2:ℕ)^(t i) • X i z=0)
    (hv:Near u v x):
    residue U u t (fun i=>X i (v i))=residue U u t (fun i=>X i x):=by
  apply (residue_iff U ha (hx.mono fun i h=>h (v i)) (hx.mono fun i h=>h x)).mpr
  intro e
  filter_upwards [hv e,hx,ha.eventually (eventually_ge_atTop e)] with i hi ht he
  let F: R→+Geom m₀ m₁:=(2:ℕ)^(t i-e) • X i
  have hF:∀z,(2:ℕ)^e • F z=0:=by
    intro z
    change (2:ℕ)^e • ((2:ℕ)^(t i-e) • X i z)=0
    rw [←mul_smul,←pow_add,
      Nat.add_sub_of_le he,ht]
  exact vanish_difference F hF hi


end ReciprocalSums.CrossPrime.Triad.Shore
end
