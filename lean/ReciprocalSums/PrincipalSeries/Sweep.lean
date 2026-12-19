import ReciprocalSums.CMForms.CMAtRoot
import ReciprocalSums.LocalOperators.Ration
import ReciprocalSums.Descent.LocalBack
import ReciprocalSums.LocalOperators.Mooring
import ReciprocalSums.PrincipalSeries.Bill
import ReciprocalSums.LocalOperators.Rudder
import ReciprocalSums.Arithmetic.Coboundary

/-! Actual tower over one product of the original cut
groups, in the original integral Tate coordinates. Every finite reading
is the scaled image of an honest division-point row. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix
open scoped Classical Topology
local notation "O" => ℤ_[2]
variable {m:ℚ} {χ:Quad ℚ} {I:Type} {U:Axes (Geom m)} {u:Ultrafilter I}
    {a:I→ℕ} {P Q:I→Geom m}

def residue (U:Axes (Geom m)) (u:Ultrafilter I) (a:I→ℕ) (P:I→Geom m):V O:=
  fun l=>atU u (fun i=>(integral U (a i) (P i) l:O))

abbrev BoundedAt (u:Ultrafilter I) (a:I→ℕ) (P:I→Geom m):Prop:=
  ∀ᶠ i in (u:Filter I),(2:ℕ)^(a i) • P i=0

theorem residue_event (U:Axes (Geom m)) (ha:Tendsto a (u:Filter I) atTop)
    (hp:BoundedAt u a P) (b:ℕ) :
    ∀ᶠ i in (u:Filter I),slot U b (residue U u a P)=(2^(a i-b):ℕ) • P i:=by
  have ht:Tendsto (fun i=>fun l=>(integral U (a i) (P i) l:O))
      (u:Filter I) (𝓝 (residue U u a P)):=tendsto_pi_nhds.mpr fun l=>toU u _
  filter_upwards [ha.eventually (eventually_ge_atTop b),hp,slot_event U b ht] with i hi hi' he
  exact he.symm.trans (slot_step U hi hi')

theorem residue_iff (U:Axes (Geom m)) (ha:Tendsto a (u:Filter I) atTop)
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

theorem residue_zero (U:Axes (Geom m)) (ha:Tendsto a (u:Filter I) atTop)
    (h:∀ᶠ i in (u:Filter I),P i=0):residue U u a P=0:=by
  have hp:BoundedAt u a P:=h.mono fun i hi=>by rw [hi,smul_zero]
  apply slot_ext U
  intro b
  obtain ⟨i,h₁,h₂⟩:=((residue_event U ha hp b).and h).exists
  rw [map_zero,h₁,h₂,smul_zero]

theorem residue_add (U:Axes (Geom m)) (ha:Tendsto a (u:Filter I) atTop)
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

theorem residue_action (U:Axes (Geom m)) (ha:Tendsto a (u:Filter I) atTop)
    (hp:BoundedAt u a P) (x:I→cutGroup χ):
    residue U u a (fun i=>move m (x i) (P i))=
      TateImage.limit u (overCut U χ) x *ᵥ residue U u a P:=by
  have ht:BoundedAt u a (fun i=>move m (x i) (P i)):=by
    filter_upwards [hp] with i hi
    rw [←map_nsmul,hi,map_zero]
  apply slot_ext U
  intro b
  obtain ⟨i,h₁,h₂,h₃⟩:=((residue_event U ha hp b).and
    ((residue_event U ha ht b).and
      (slot_motion (u:=u) U b x (residue U u a P)))).exists
  rw [h₂,h₃,h₁,map_nsmul]

variable {R:Type} [AddCommGroup R] [Module O R]

lemma slot_approx (U:Axes (Geom m)) (b:ℕ) (f:R→+V O) (c:O) (x:R):
    slot U b (f (c • x))=(PadicInt.toZModPow b c).val • slot U b (f x):=by
  let t:ℕ:=(PadicInt.toZModPow b c).val
  have h:c-(t:O)∈(Ideal.span {((2:ℕ):O)^b}:Ideal O):=by
    rw [←PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,map_natCast]
    exact sub_eq_zero.mpr (ZMod.natCast_zmod_val _).symm
  obtain ⟨v,hv⟩:=Ideal.mem_span_singleton.mp h
  rw [←map_nsmul,←map_nsmul,←Nat.cast_smul_eq_nsmul (R:=O),←sub_eq_zero,←map_sub,
    ←map_sub,←sub_smul,show c-((PadicInt.toZModPow b c).val:O)=_ from hv,
    mul_smul,←Nat.cast_pow,Nat.cast_smul_eq_nsmul,map_nsmul,map_nsmul,slot_tors]

theorem scalars (U:Axes (Geom m)) (f:R→+V O) (c:O) (x:R):
    f (c • x)=c • f x:=by
  apply slot_ext U
  intro b
  exact (slot_approx U b f c x).trans (slot_approx U b (AddMonoidHom.id (V O)) c (f x)).symm

def vertical (U:Axes (Geom m)) (u:Ultrafilter I) (a:I→ℕ) (ha:Tendsto a (u:Filter I) atTop)
    (X:I→R→+Geom m) (hx:∀x,BoundedAt u a (fun i=>X i x)):R→ₗ[O]V O:=
  let f:R→+V O:={
    toFun:=fun x=>residue U u a (fun i=>X i x)
    map_zero':=residue_zero U ha (Eventually.of_forall (fun i=>map_zero (X i)))
    map_add':=fun x y=>by
      change residue U u a (fun i=>X i (x+y))=_
      simp only [map_add]
      exact residue_add U ha (hx x) (hx y) }
  { toFun:=f, map_add':=map_add f, map_smul':=scalars U f }

end ReciprocalSums.DescentCohomology.Shore
end

/-! A fixed integral basis detects the last bit,
including when the argument of the cochain varies with the packet.
The test uses a single element of the product of the original cut
groups; no density or surjectivity of an abstract test map is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open scoped Classical Topology
local notation "O" => ℤ_[2]
variable {χ:Quad ℚ} {I:Type} {u:Ultrafilter I}
    {a:I→ℕ} {t:I→ℕ} {R:Type} [CommRing R] [Algebra O R] {J:Type} [Fintype J]

open scoped ReciprocalSums.DescentCohomology.Bank in
theorem equal_basis {m:ℚ} (U:Axes (Geom m))
    (B:Module.Basis J O R) (ha:Tendsto t (u:Filter I) atTop)
    (X Y:I→R→+Geom m)
    (hx:∀i x,(2:ℕ)^(t i+1) • X i x=0)
    (hy:∀i x,(2:ℕ)^(t i+1) • Y i x=0)
    (h:∀x,slot U 1 (residue U u (fun i=>t i+1) (fun i=>X i x))=
      slot U 1 (residue U u (fun i=>t i+1) (fun i=>Y i x))):
    ∀ᶠ i in (u:Filter I),(2:ℕ)^(t i) • X i=(2:ℕ)^(t i) • Y i:=by
  have hh:Tendsto (fun i=>t i+1) (u:Filter I) atTop:=
    tendsto_atTop_mono (fun i=>Nat.le_succ (t i)) ha
  have ht:∀ᶠ i in (u:Filter I),∀j:J,
      (2:ℕ)^(t i) • X i (B j)=(2:ℕ)^(t i) • Y i (B j):=by
    refine eventually_all.mpr fun j=>?_
    have hx':BoundedAt u (fun i=>t i+1) (fun i=>X i (B j)):=Eventually.of_forall fun i=>hx i _
    have hy':BoundedAt u (fun i=>t i+1) (fun i=>Y i (B j)):=Eventually.of_forall fun i=>hy i _
    filter_upwards [residue_event U hh hx' 1,residue_event U hh hy' 1] with i h₁ h₂
    simpa only [Nat.add_sub_cancel] using h₁.symm.trans ((h _).trans h₂)
  filter_upwards [ht] with i hi
  have hs (f:R→+Geom m) (hf:∀x,(2:ℕ)^(t i+1) • f x=0):
      ∀x,(2:ℕ)^1 • (((2:ℕ)^(t i) • f) x)=0:=by
    intro x
    rw [AddMonoidHom.nsmul_apply,←mul_smul,←pow_add,add_comm 1,hf]
  refine fee_linear_inj _ _ (hs _ (hx i)) (hs _ (hy i)) ?_
  apply B.ext
  intro j
  apply Subtype.ext
  change ((2:ℕ)^(t i) • X i) (B j)=((2:ℕ)^(t i) • Y i) (B j)
  rw [AddMonoidHom.nsmul_apply,AddMonoidHom.nsmul_apply,hi]

variable {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:Anchor χ ρ) (i:AA ≃ₐ[cutField χ] Ω (cutField χ)) (m:ℚ)

def exportRow (f:Γ (cutField χ)→R→+Geom (m:cutField χ)) (x:cutGroup χ):R→+Geom m:=
  (abroad i m).comp (f (A.pull x.val))

theorem export_at (f:Γ (cutField χ)→R→+Geom (m:cutField χ))
    (x:cutGroup χ) (v:R):
    exportRow A i m f x v=abroad i m (f (A.pull x.val) v):=rfl

theorem export_detects {f g:Γ (cutField χ)→R→+Geom (m:cutField χ)} {c:ℕ}
    (h:∀x:cutGroup χ,c • exportRow A i m f x=c • exportRow A i m g x):
    c • f=c • g:=by
  funext y
  apply AddMonoidHom.ext
  intro z
  let x:cutGroup χ:=⟨(ρ y).val,by rw [←cut_fixing];exact (ρ y).property⟩
  have hr:=congrArg (here i m) (DFunLike.congr_fun (h x) z)
  rw [AddMonoidHom.nsmul_apply,AddMonoidHom.nsmul_apply,export_at,export_at,map_nsmul,
    map_nsmul,here_abroad,here_abroad,show A.pull x.val=y from A.back y] at hr
  rw [Pi.smul_apply,Pi.smul_apply,AddMonoidHom.nsmul_apply,AddMonoidHom.nsmul_apply]
  exact hr

theorem announced (U:Axes (Geom m)) (B:Module.Basis J O R)
    (ha:Tendsto t (u:Filter I) atTop)
    (X Y:I→Γ (cutField χ)→R→+Geom (m:cutField χ))
    (hx:∀j g x,(2:ℕ)^(t j+1) • X j g x=0)
    (hy:∀j g x,(2:ℕ)^(t j+1) • Y j g x=0)
    (hd:∀ᶠ j in (u:Filter I),(2:ℕ)^(t j) • X j≠(2:ℕ)^(t j) • Y j):
    ∃(x:I→cutGroup χ) (z:R),
      slot U 1 (residue U u (fun j=>t j+1) (fun j=>exportRow A i m (X j) (x j) z))≠
      slot U 1 (residue U u (fun j=>t j+1) (fun j=>exportRow A i m (Y j) (x j) z)):=by
  have hp (j:I):∃x:cutGroup χ,(2:ℕ)^(t j) • X j≠(2:ℕ)^(t j) • Y j→
      (2:ℕ)^(t j) • exportRow A i m (X j) x≠(2:ℕ)^(t j) • exportRow A i m (Y j) x:=by
    by_cases h:(2:ℕ)^(t j) • X j=(2:ℕ)^(t j) • Y j
    · exact ⟨1,fun hn=>False.elim (hn h)⟩
    by_contra hh
    apply h
    apply export_detects A i m
    intro x
    by_contra hx'
    exact hh ⟨x,fun _=>hx'⟩
  choose x h using hp
  by_contra! hn
  have he:=equal_basis U B ha (fun j=>exportRow A i m (X j) (x j))
    (fun j=>exportRow A i m (Y j) (x j))
    (fun j z=>by rw [export_at,←map_nsmul,hx,map_zero])
    (fun j z=>by rw [export_at,←map_nsmul,hy,map_zero]) (hn x)
  obtain ⟨j,hj,hj'⟩:=(he.and hd).exists
  exact h j hj' hj

end ReciprocalSums.DescentCohomology.Shore
end

/-! Detection of 2^d+1 distinct last-bit readings forces
at least d+1 independent integral classes. This argument uses the
actual span, not a count of nonzero entries in an arbitrary matrix. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix
open scoped Classical Topology
local notation "O" => ℤ_[2]
variable {m:ℚ} {W:Type} {d:ℕ}

theorem cost_of_span (U:Axes (Geom m))
    (f:Fin (2^d+1)→W→V O)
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
    let g:L→+V O:=AddMonoidHom.mk' (fun y=>y.val x) (fun _ _=>rfl)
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

def rational (P:W→V O):W→V ℚ_[2]:=fun w j=>algebraMap O ℚ_[2] (P w j)

theorem rational_free {J:Type} [Fintype J] (f:J→W→V O)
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
    have hh:=congrArg (fun x:W→V ℚ_[2]=>x w l) ha
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,rational,smul_eq_mul] at hh
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,map_zero,map_sum,
      map_mul,hc]
    simp only [Algebra.smul_def,mul_assoc,← Finset.mul_sum,hh,mul_zero]
  have hx:=hc j
  rw [h c hz j,map_zero,Algebra.smul_def] at hx
  exact (mul_eq_zero.mp hx.symm).resolve_left
    ((map_ne_zero_iff _ (IsFractionRing.injective O ℚ_[2])).mpr
      (nonZeroDivisors.ne_zero b.property))

theorem independent_readings (U:Axes (Geom m))
    (f:Fin (2^d+1)→W→V O)
    (hd:∀i j,i≠j→∃w:W,slot U 1 (f i w)≠slot U 1 (f j w)) :
    ∃(r:ℕ) (B:Fin r→W→V O), d<r ∧
      (∀i,B i∈Submodule.span O (Set.range f)) ∧
      LinearIndependent ℚ_[2] (fun j=>rational (B j)):=by
  let L:=Submodule.span O (Set.range f)
  letI hL:Module.Finite O L:=Module.Finite.span_of_finite O (Set.finite_range f)
  let B:=Module.finBasis O L
  refine ⟨_,fun j=>(B j).val,cost_of_span U f hd,fun i=>(B i).property,rational_free _ ?_⟩
  exact B.linearIndependent.map' L.subtype (LinearMap.ker_eq_bot.mpr L.subtype_injective)

end ReciprocalSums.DescentCohomology.Shore
end

/-! The addresses may change with the packet. Work in
one and the same finite free coefficient ring. Its integral coordinates
have genuine limits, compatible with multiplication and with each
finite-order observation of a moving division-point row. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix
open ReciprocalSums.DescentCohomology.Braid
open scoped Classical Topology
local notation "O" => ℤ_[2]
variable {R I J:Type} [CommRing R] [Algebra O R] [Fintype J]
  {m:ℚ} {u:Ultrafilter I} {v w:I→R} {x y:R}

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

theorem Near.unchanged (U:Axes (Geom m)) {t:I→ℕ} (ha:Tendsto t (u:Filter I) atTop)
    (X:I→R→+Geom m) (hx:∀ᶠi in (u:Filter I),∀z,(2:ℕ)^(t i) • X i z=0)
    (hv:Near u v x):
    residue U u t (fun i=>X i (v i))=residue U u t (fun i=>X i x):=by
  apply (residue_iff U ha (hx.mono fun i h=>h (v i)) (hx.mono fun i h=>h x)).mpr
  intro e
  filter_upwards [hv e,hx,ha.eventually (eventually_ge_atTop e)] with i hi ht he
  let F: R→+Geom m:=(2:ℕ)^(t i-e) • X i
  have hF:∀z,(2:ℕ)^e • F z=0:=by
    intro z
    change (2:ℕ)^e • ((2:ℕ)^(t i-e) • X i z)=0
    rw [←mul_smul,←pow_add,
      Nat.add_sub_of_le he,ht]
  exact vanish_difference F hF hi

end ReciprocalSums.DescentCohomology.Shore
end

/-! The product-group limit uses the original cut
isomorphism, a fixed lattice, and the actual address on every row.
Both additivity and the strict local zero pass through the limit. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Braid ReciprocalSums.EllipticCurves.Tower
open scoped Classical Topology
local notation "O" => ℤ_[2]
variable {χ:Quad ℚ} {I J:Type} [Fintype J] {u:Ultrafilter I} {m:ℚ}
    {n e:ℕ} {p:Polynomial (Store n)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:Anchor χ ρ) (i:AA ≃ₐ[cutField χ] Ω (cutField χ)) (U:Axes (Geom m))
    {F:cutField χ→+*ℚ_[2]} {s v:Γ (cutField χ)→ℕ}
    {T:Set (Γ (cutField χ))} {X:Tape (m:cutField χ) p}

lemma export_tors (h:Strict (m:cutField χ) s v T F p e X)
    (x:cutGroup χ) (z:AdjoinRoot p):
    (2:ℕ)^e • exportRow A i m X x z=0:=by
  rw [export_at,←map_nsmul,h.capped,map_zero]

lemma export_cross (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (h:Strict (m:cutField χ) s v T F p e X)
    (x y:cutGroup χ) (z:AdjoinRoot p):
    exportRow A i m X (x*y) z=exportRow A i m X x z+
      move m x (exportRow A i m X y (phase p s v (A.pull x.val)*z)):=by
  rw [export_at,Subgroup.coe_mul,A.mul _ x.property _ y.property,h.rule,map_add,
    abroad_act he,A.on_cut _ x.property]
  rfl

abbrev World (χ:Quad ℚ) (I R:Type):=(I→cutGroup χ) × R

section Integral
variable {R:Type} [CommRing R] [Algebra O R]
    (u₀:Ultrafilter I) (lam0:(I→cutGroup χ)→R)
    (N:Set (I→cutGroup χ))

def envelope (U:Axes (Geom m)) (u₀:Ultrafilter I)
    (lam0:(I→cutGroup χ)→R) (N:Set (I→cutGroup χ)):
    Submodule O (World χ I R→V O) where
  carrier:={f|(∀(x:I→cutGroup χ) (z w:R),f (x,z+w)=f (x,z)+f (x,w)) ∧
      (∀(x y:I→cutGroup χ) (z:R),f (x*y,z)=f (x,z)+
        TateImage.limit u₀ (overCut U χ) x *ᵥ f (y,lam0 x*z)) ∧
      ∀x∈N,∀z:R,f (x,z)=0}
  zero_mem':=by
    refine ⟨fun _ _ _=>?_,fun _ _ _=>?_,fun _ _ _=>rfl⟩
    · simp only [Pi.zero_apply,add_zero]
    · simp only [Pi.zero_apply,Matrix.mulVec_zero,add_zero]
  add_mem':=by
    rintro f g ⟨h₁,h₂,h₃⟩ ⟨k₁,k₂,k₃⟩
    refine ⟨fun x z w=>?_,fun x y z=>?_,fun x h z=>?_⟩
    · simp only [Pi.add_apply,h₁,k₁];abel
    · simp only [Pi.add_apply,h₂,k₂,Matrix.mulVec_add];abel
    · simp only [Pi.add_apply,h₃ x h,k₃ x h,add_zero]
  smul_mem':=by
    rintro c f ⟨h₁,h₂,h₃⟩
    refine ⟨fun x z w=>?_,fun x y z=>?_,fun x h z=>?_⟩
    · simp only [Pi.smul_apply,h₁,smul_add]
    · simp only [Pi.smul_apply,h₂,smul_add,Matrix.mulVec_smul]
    · simp only [Pi.smul_apply,h₃ x h,smul_zero]

end Integral

variable {t:I→ℕ} {S W:I→Γ (cutField χ)→ℕ} {N:I→Set (Γ (cutField χ))}
    {Z:I→Tape (m:cutField χ) p}

def symbol (A:Anchor χ ρ) (B:Module.Basis J O (AdjoinRoot p))
    (u:Ultrafilter I) (S W:I→Γ (cutField χ)→ℕ)
    (x:I→cutGroup χ):AdjoinRoot p:=
  Shore.anchor B u (fun j=>phase p (S j) (W j) (A.pull (x j).val))

def reading (A:Anchor χ ρ) (i:AA ≃ₐ[cutField χ] Ω (cutField χ)) (U:Axes (Geom m))
    (u:Ultrafilter I) (t:I→ℕ) (Z:I→Tape (m:cutField χ) p) (w:World χ I (AdjoinRoot p)):V O:=
  residue U u t (fun j=>exportRow A i m (Z j) (w.1 j) w.2)

def strictSet (A:Anchor χ ρ) (u:Ultrafilter I) (F:cutField χ→+*ℚ_[2]):Set (I→cutGroup χ):=
  {x|∀ᶠj in (u:Filter I),∃g:Γ ℚ_[2],A.pull (x j).val=resGal F g}

theorem belongs (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (B:Module.Basis J O (AdjoinRoot p))
    (ha:Tendsto t (u:Filter I) atTop)
    (hZ:∀ᶠj in (u:Filter I),Strict (m:cutField χ) (S j) (W j) (N j) F p (t j) (Z j)):
    reading A i U u t Z∈envelope U u (symbol A B u S W) (strictSet A u F):=by
  have hT (x:I→cutGroup χ):
      ∀ᶠj in (u:Filter I),∀z,(2:ℕ)^(t j) • exportRow A i m (Z j) (x j) z=0:=
    hZ.mono fun j hj=>export_tors A i hj (x j)
  have hB (x:I→cutGroup χ) (z:I→AdjoinRoot p):
      BoundedAt u t (fun j=>exportRow A i m (Z j) (x j) (z j)):=
    (hT x).mono fun j hj=>hj (z j)
  refine ⟨fun x z w=>?_,fun x y z=>?_,fun x hx z=>?_⟩
  · simp only [reading,map_add]
    exact residue_add U ha (hB x (fun _=>z)) (hB x (fun _=>w))
  · let a:I→AdjoinRoot p:=fun j=>phase p (S j) (W j) (A.pull (x j).val)
    have h₀:Near u (fun _=>z) z:=fun _=>Eventually.of_forall fun _=>by rw [sub_self];exact dvd_zero _
    have h₁:Near u (fun j=>a j*z) (symbol A B u S W x*z):=(near_anchor B u a).mul h₀
    have hact:BoundedAt u t (fun j=>move m (x j) (exportRow A i m (Z j) (y j) (a j*z))):=by
      filter_upwards [hT y] with j hj
      rw [←map_nsmul,hj,map_zero]
    have hsum:BoundedAt u t (fun j=>exportRow A i m (Z j) (x j) z+
        move m (x j) (exportRow A i m (Z j) (y j) (a j*z))):=by
      filter_upwards [hT x,hact] with j hj hj'
      rw [smul_add,hj,hj',add_zero]
    unfold reading
    rw [←h₁.unchanged U ha (fun j=>exportRow A i m (Z j) (y j)) (hT y),←residue_action U ha (hB y (fun j=>a j*z)) x,
      ←residue_add U ha (hB x (fun _=>z)) hact]
    apply (residue_iff U ha (hB (x*y) (fun _=>z)) hsum).mpr
    intro b
    filter_upwards [hZ] with j hj
    exact congrArg ((2:ℕ)^(t j-b) • ·) (export_cross A i he hj (x j) (y j) z)
  · apply residue_zero U ha
    filter_upwards [hZ,show ∀ᶠj in (u:Filter I),∃g:Γ ℚ_[2],A.pull (x j).val=resGal F g from hx]
      with j hj hx'
    obtain ⟨g,hg⟩:=hx'
    change exportRow A i m (Z j) (x j) z=0
    rw [export_at,hg,hj.strict,AddMonoidHom.zero_apply,map_zero]

theorem froth {d:ℕ} (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (B:Module.Basis J O (AdjoinRoot p))
    (ha:Tendsto t (u:Filter I) atTop)
    (Y:Fin (2^d+1)→I→Tape (m:cutField χ) p)
    (ht:∀l j g z,(2:ℕ)^(t j+1) • Y l j g z=0)
    (hY:∀ᶠj in (u:Filter I),∀l,Strict (m:cutField χ) (S j) (W j)
      (N j) F p (t j+1) (Y l j))
    (hi:∀ᶠj in (u:Filter I),Function.Injective (fun l=>(2:ℕ)^(t j) • Y l j)):
    ∃(r:ℕ) (D:Fin r→World χ I (AdjoinRoot p)→V O), d<r ∧
      (∀l,D l∈envelope U u (symbol A B u S W) (strictSet A u F)) ∧
      (∀l,D l∈Submodule.span O (Set.range (fun j=>reading A i U u (fun w=>t w+1) (Y j)))) ∧
      LinearIndependent ℚ_[2] (fun l=>rational (D l)):=by
  let f:=fun j=>reading A i U u (fun w=>t w+1) (Y j)
  have hp (l j:Fin (2^d+1)) (h:l≠j):∃w,slot U 1 (f l w)≠slot U 1 (f j w):=by
    obtain ⟨x,z,hz⟩:=announced A i m U B ha (Y l) (Y j) (ht l) (ht j)
      (hi.mono fun w hw h' =>h (hw h'))
    exact ⟨(x,z),hz⟩
  obtain ⟨r,D,hr,hd,hfree⟩:=independent_readings U f hp
  refine ⟨r,D,hr,fun l=>?_,hd,hfree⟩
  have hh:Submodule.span O (Set.range f)≤envelope U u (symbol A B u S W) (strictSet A u F):=by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact belongs A i U he B (tendsto_atTop_mono (fun w=>Nat.le_succ (t w)) ha)
      (hY.mono fun w hw=>hw j)
  exact hh (hd l)

end ReciprocalSums.DescentCohomology.Shore
end

/-! Two filters, not a sequence of diagonally sampled
limits. All original arithmetic conditions can be carried as a single
predicate on the very family that yields the independent readings. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Braid ReciprocalSums.EllipticCurves.Tower ReciprocalSums.ResidualRepresentations
open scoped Classical Topology
local notation "O" => ℤ_[2]

def twin (r:ℕ→ℕ) (U:Ultrafilter ℕ):Ultrafilter (ℕ×ℕ):=
  (U.map r).bind fun j=>U.map (Prod.mk j)

theorem twin_iff (r:ℕ→ℕ) (U:Ultrafilter ℕ) (P:ℕ×ℕ→Prop):
    (∀ᶠ j in (twin r U:Filter (ℕ×ℕ)),P j)↔
      ∀ᶠ i in (U:Filter ℕ),∀ᶠ j in (U:Filter ℕ),P (r i,j):=Iff.rfl

theorem twin_first {r:ℕ→ℕ} {U:Ultrafilter ℕ} (hr:Tendsto r U atTop):
    Tendsto Prod.fst (twin r U:Filter (ℕ×ℕ)) atTop:=by
  apply tendsto_atTop.2
  intro b
  apply (twin_iff r U _).mpr
  filter_upwards [hr.eventually (eventually_ge_atTop b)] with i hi
  exact Eventually.of_forall fun _=>hi

theorem twin_last (r:ℕ→ℕ) (U:Ultrafilter ℕ):
    Tendsto Prod.snd (twin r U:Filter (ℕ×ℕ)) U:=by
  refine tendsto_def.2 fun A hA=>?_
  exact (twin_iff r U (fun j=>j.2∈A)).mpr (Eventually.of_forall fun _=>hA)

variable {χ:Quad ℚ} {J:Type} [Fintype J] {m:ℚ}
    {n d N k:ℕ} {p:ArithmeticFiber n} {Q:Lens p}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:Anchor χ ρ) (i:AA ≃ₐ[cutField χ] Ω (cutField χ)) (U:Axes (Geom m))
    {F:cutField χ→+*ℚ_[2]} {s v:ℕ→Γ (cutField χ)→ℕ} {S:Finset ℕ}
    {r:ℕ→ℕ} {u:Ultrafilter ℕ}

local notation "Row" => Tape (m:cutField χ) (Q.raised k)

theorem germ (hp:N.Prime) (hm:N%16=7) (hp':7<N) (hχ:Cuts (-(N:ℚ)) χ)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hc:Continuous ρ)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2) (hr:∀j,(r j).Prime)
    (h₀:m≠0) (h₁:m≠1) (hk:0<k)
    (P:∀j e L:ℕ,(Fin L→Row)→Prop)
    (hP:∀c:ℕ,∀ᶠ e in atTop,∀ᶠ j in (u:Filter ℕ),
      ∃X:Fin (2^(e*d+c))→Row,Function.Injective X ∧
      (∀l,Strict (m:cutField χ) (s j) (v j) (outside ρ (r j) S) F (Q.raised k) (e+1) (X l)) ∧
      P j e _ X):
    ∃Y:Fin (2^d+1)→ℕ×ℕ→Row,
      (∀l j g z,(2:ℕ)^(j.1+1) • Y l j g z=0) ∧
      ∀ᶠ j in (twin r u:Filter (ℕ×ℕ)),
      Function.Injective (fun l=>(2:ℕ)^j.1 • Y l j) ∧
      (∀l,Strict (m:cutField χ) (s j.2) (v j.2) (outside ρ (r j.2) S)
        F (Q.raised k) (j.1+1) (Y l j)) ∧
      ∃e b L:ℕ,b≤e ∧ ∃(X:Fin L→Row) (z:Fin (2^d+1)→Fin L),
        P j.2 e L X ∧ ∀l,Y l j=(2:ℕ)^b • (X (z l)-X (z 0)):=by
  have h₀':(m:cutField χ)≠0:=by exact_mod_cast h₀
  have h₁':(m:cutField χ)≠1:=by exact_mod_cast h₁
  let B:=fun t=>budget Q k S (m:cutField χ) t d
  have hh (t:ℕ):∃e:ℕ,∀ᶠ j in (u:Filter ℕ),
      ∃X:Fin (2^(e*d+B t))→Row,Function.Injective X ∧
       (∀l,Strict (m:cutField χ) (s j) (v j) (outside ρ (r j) S) F (Q.raised k) (e+1) (X l)) ∧
       P j e _ X:=(hP (B t)).exists
  choose a ha using hh
  let good (j:ℕ×ℕ) (Y:Fin (2^d+1)→Row):Prop:=
    Function.Injective (fun l=>(2:ℕ)^j.1 • Y l) ∧
      (∀l,Strict (m:cutField χ) (s j.2) (v j.2) (outside ρ (r j.2) S)
        F (Q.raised k) (j.1+1) (Y l)) ∧
      ∃e b L:ℕ,b≤e ∧ ∃(X:Fin L→Row) (z:Fin (2^d+1)→Fin L),
        P j.2 e L X ∧ ∀l,Y l=(2:ℕ)^b • (X (z l)-X (z 0))
  have hgood (t:ℕ):∀ᶠ j in (u:Filter ℕ),∃Y,good (t,j) Y:=by
    filter_upwards [ha t] with j hj
    obtain ⟨X,hX,hX',hX''⟩:=hj
    obtain ⟨ht,hw⟩:=pin_count hp hm hp' hχ he hc hS (hr j) F
    obtain ⟨b,hb,z,hz,hz'⟩:=strict_stripe (d:=d) h₀' h₁' hk ht hw hX hX' t
      (by rw [Fintype.card_fin])
    exact ⟨fun l=>(2:ℕ)^b • (X (z l)-X (z 0)),hz,hz',a t,b,_,hb,X,z,hX'',fun _=>rfl⟩
  have hex (j:ℕ×ℕ):∃Y:Fin (2^d+1)→Row,(∀l g z,(2:ℕ)^(j.1+1) • Y l g z=0) ∧
      ((∃W,good j W) → good j Y):=by
    by_cases h:∃Y,good j Y
    · obtain ⟨Y,hY⟩:=h
      exact ⟨Y,fun l=>(hY.2.1 l).capped,fun _=>hY⟩
    exact ⟨0,fun l g z=>by simp,fun hn=>False.elim (h hn)⟩
  choose Y hY hY' using hex
  refine ⟨fun l j=>Y j l,fun l j=>hY j l,?_⟩
  apply (twin_iff r u _).mpr
  exact Eventually.of_forall fun w=>(hgood (r w)).mono fun j hj=>hY' (r w,j) hj

theorem sweep (hp:N.Prime) (hm:N%16=7) (hp':7<N) (hχ:Cuts (-(N:ℚ)) χ)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hc:Continuous ρ)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2) (hr:∀j,(r j).Prime) (hr':Tendsto r u atTop)
    (h₀:m≠0) (h₁:m≠1) (hk:0<k)
    (B:Module.Basis J O (Q.space k))
    (P:∀j e L:ℕ,(Fin L→Row)→Prop)
    (hP:∀c:ℕ,∀ᶠ e in atTop,∀ᶠ j in (u:Filter ℕ),
      ∃X:Fin (2^(e*d+c))→Row,Function.Injective X ∧
      (∀l,Strict (m:cutField χ) (s j) (v j) (outside ρ (r j) S) F (Q.raised k) (e+1) (X l)) ∧
      P j e _ X):
    ∃Y:Fin (2^d+1)→ℕ×ℕ→Row,
      ((∀l j g z,(2:ℕ)^(j.1+1) • Y l j g z=0) ∧
        ∀ᶠ j in (twin r u:Filter (ℕ×ℕ)),
        Function.Injective (fun l=>(2:ℕ)^j.1 • Y l j) ∧
        (∀l,Strict (m:cutField χ) (s j.2) (v j.2) (outside ρ (r j.2) S)
          F (Q.raised k) (j.1+1) (Y l j)) ∧
        ∃e b L:ℕ,b≤e ∧ ∃(X:Fin L→Row) (z:Fin (2^d+1)→Fin L),
          P j.2 e L X ∧ ∀l,Y l j=(2:ℕ)^b • (X (z l)-X (z 0))) ∧
      ∃(w:ℕ) (D:Fin w→World χ (ℕ×ℕ) (Q.space k)→V O), d<w ∧
        (∀l,D l∈envelope U (twin r u) (symbol A B (twin r u) (s ∘ Prod.snd) (v ∘ Prod.snd))
          (strictSet A (twin r u) F)) ∧
        (∀l,D l∈Submodule.span O (Set.range
          (fun j=>reading A i U (twin r u) (fun w=>w.1+1) (Y j)))) ∧
        LinearIndependent ℚ_[2] (fun l=>rational (D l)):=by
  obtain ⟨Y,ht,hy⟩:=germ i hp hm hp' hχ he hc hS hr h₀ h₁ hk P hP
  refine ⟨Y,⟨ht,hy⟩,?_⟩
  exact froth (S:=s ∘ Prod.snd) (W:=v ∘ Prod.snd)
    (N:=fun j=>outside ρ (r j.2) S) (F:=F)
    A i U he B (twin_first hr') Y ht (hy.mono fun _ h=>h.2.1) (hy.mono fun _ h=>h.1)

end ReciprocalSums.DescentCohomology.Shore
end

/-! No strict coboundary at the real half turn.  The
element of the local group is a square and the two clocks at that
element are the half-turn and zero; no hypothesis of algebraic
independence or of a split action on the 2-adic Tate module. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Braid ReciprocalSums.EllipticCurves.Tower ReciprocalSums.ResidualRepresentations ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Moving ReciprocalSums.OnePlace ReciprocalSums.DescentCohomology.Pass.Lens
open scoped Classical Topology
local notation "O" => ℤ_[2]

variable {χ:Quad ℚ} {I J:Type} [Fintype J] {u:Ultrafilter I} {m:ℚ}
    {n k r:ℕ} {p:ArithmeticFiber n} {Q:Lens p}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:Anchor χ ρ) {i:AA ≃ₐ[cutField χ] Ω (cutField χ)} (U:Axes (Geom m))
    {F:cutField χ→+*ℚ_[2]} {s v:Γ (cutField χ)→ℕ} {S:Finset ℕ}
    {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic} {ψ:cutGroup χ→*Digit (height r)}

theorem square_minus (hm:m≠0) (hl:m≠1) (x:Γ ℚ)
    (e:ℕ) (P:Geom m) (ht:(2:ℕ)^e • P=0) (hx:act m (x*x) P= -P):
    P+P=0:=by
  induction e generalizing P with
  | zero =>
    simp only [pow_zero,one_smul] at ht
    rw [ht,add_zero]
  | succ e ih =>
    have h₂:(2:ℕ)^e • (P+P)=0:=by
      rw [←two_nsmul,←mul_smul,←pow_succ,ht]
    have h₄:=ih (P+P) h₂ (by
      change actHom m (x*x) (P+P)=_
      rw [map_add,show actHom m (x*x) P= -P from hx];abel)
    have h₁:=geom_fixed_of_two hm hl (P+P) h₄ x
    have hδ:act m x P-P+(act m x P-P)=0:=by
      rw [sub_add_sub_comm]
      change actHom m x P+actHom m x P-(P+P)=0
      rw [←map_add]
      exact sub_eq_zero.mpr h₁
    have hs:=geom_fixed_of_two hm hl (act m x P-P) hδ x
    change actHom m x (act m x P-P)=act m x P-P at hs
    rw [map_sub] at hs
    change act m x (act m x P)-act m x P=act m x P-P at hs
    rw [←act_mul,hx] at hs
    have hh:act m x P+act m x P=0:=by
      calc
        _=(act m x P-P)-(-P-act m x P):=by abel
        _=0:=sub_eq_zero.mpr hs.symm
    change actHom m x (P+P)=P+P at h₁
    rw [map_add] at h₁
    exact h₁.symm.trans hh

theorem square_kernel (hm:m≠0) (hl:m≠1) (x:I→cutGroup χ) (z:V O)
    (hx:TateImage.limit u (overCut U χ) (x*x) *ᵥ z= -z):z=0:=by
  have hz:z+z=0:=by
    apply slot_ext U
    intro e
    obtain ⟨j,hj⟩:=(slot_motion (u:=u) U e (x*x) z).exists
    rw [hx,map_neg] at hj
    rw [map_add,map_zero]
    exact square_minus hm hl (x j).val e _ (slot_tors U e z) hj.symm
  funext j
  have h:(2:O)*z j=0:=by rw [two_mul];exact congrFun hz j
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

theorem real_square (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (F:cutField χ→+*ℚ_[2]) (hn:1≤n)
    (hθ:Visible (cutGroup χ) S θ) (ho:¬2∣r) {y:cutGroup χ} (hy:Signed r y ψ)
    (w:Oˣ) (k:ℕ) (Q:Lens p)
    (hphase:∀g∈cutGroup χ,Q.unbeam w k (height r) (roll θ r ψ w n g)=
      Radial.phase (Q.raised k) s v (A.pull g)):
    ∃x:cutGroup χ,(∃g:Γ ℚ_[2],A.pull (x*x).val=resGal F g) ∧
      Radial.phase (Q.raised k) s v (A.pull (x*x).val)= -1:=by
  obtain ⟨b,hb⟩:=align i F
  obtain ⟨f,x,hx,h₁,h₂⟩:=half_two b⁻¹ hθ ho hy hn
  have heq:atVertex 2 b⁻¹ (f*f)=(x*x).val:=by rw [map_mul,hx];rfl
  refine ⟨x,⟨f*f,?_⟩,?_⟩
  · rw [←heq]
    exact hb.at_return A he (f*f)
  rw [←hphase _ (x*x).property]
  have h₂':ψ (x*x)=1:=by rw [map_mul,h₂,one_mul]
  have ht:roll θ r ψ w n (x*x).val=(2^n,0):=by
    apply Prod.ext
    · rw [roll_first w n _ (x*x).property,show Clock.phase θ n (x*x).val=2^n from
        heq ▸ h₁,unit_middle]
    · rw [roll_second w n _ (x*x) rfl,h₂']
      rfl
  rw [ht,unbeam_mid]

variable {B:Module.Basis J O (Q.space k)}
    {L W:I→Γ (cutField χ)→ℕ} {q:I→ℕ}
    {η:∀j,cutGroup χ→*Digit (height (q j))}

theorem half_witness (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (F:cutField χ→+*ℚ_[2]) (hn:1≤n)
    (hθ:Visible (cutGroup χ) S θ) (w:Oˣ)
    (h:∀ᶠj in (u:Filter I), ¬2∣q j ∧ (∃y:cutGroup χ,Signed (q j) y (η j)) ∧
      ∀g∈cutGroup χ,Q.unbeam w k (height (q j)) (roll θ (q j) (η j) w n g)=
      Radial.phase (Q.raised k) (L j) (W j) (A.pull g))
    (B:Module.Basis J O (Q.space k)):
    ∃x:I→cutGroup χ,x*x∈strictSet A u F ∧ symbol A B u L W (x*x)= -1:=by
  let P (j:I) (x:cutGroup χ):Prop:=
    (∃g:Γ ℚ_[2],A.pull (x*x).val=resGal F g) ∧
    Radial.phase (Q.raised k) (L j) (W j) (A.pull (x*x).val)= -1
  have hh:∀ᶠj in (u:Filter I),∃x,P j x:=by
    filter_upwards [h] with j hj
    obtain ⟨ho,⟨y,hy⟩,hz⟩:=hj
    exact real_square A he F hn hθ ho hy w k Q hz
  have hx (j:I):∃x,(∃y,P j y)→P j x:=by
    by_cases hj:∃x,P j x
    · exact ⟨hj.choose,fun _=>hj.choose_spec⟩
    exact ⟨1,fun h=>False.elim (hj h)⟩
  choose x hx' using hx
  refine ⟨x,hh.mono fun j hj=>(hx' j hj).1,?_⟩
  unfold symbol
  refine Near.unique B (near_anchor B u _) ?_
  intro e
  filter_upwards [hh] with j hj
  change (2:Q.space k)^e∣Radial.phase (Q.raised k) (L j) (W j)
    (A.pull (x j*x j).val)-(-1)
  rw [(hx' j hj).2,sub_self]
  exact dvd_zero _

theorem strict_kernel {R:Type} [CommRing R] [Algebra O R]
    {lam0:(I→cutGroup χ)→R} {N:Set (I→cutGroup χ)} {f:World χ I R→V O}
    (hm:m≠0) (hl:m≠1) (hz:∃x:I→cutGroup χ,x*x∈N ∧ lam0 (x*x)= -1)
    (hf:f∈envelope U u lam0 N) (w:R→+V O)
    (hb:∀x v,f (x,v)=TateImage.limit u (overCut U χ) x *ᵥ w (lam0 x*v)-w v):
    f=0:=by
  obtain ⟨x,hx,he⟩:=hz
  have hw (v:R):w v=0:=by
    have h:=hb (x*x) v
    rw [hf.2.2 _ hx v,he,neg_one_mul,map_neg,Matrix.mulVec_neg] at h
    exact square_kernel U hm hl x _ (by simpa only [neg_neg] using congrArg Neg.neg (sub_eq_zero.mp h.symm))
  funext a
  rcases a with ⟨y,v⟩
  rw [hb,hw,hw,Matrix.mulVec_zero,sub_zero]
  rfl

end ReciprocalSums.DescentCohomology.Shore
end
