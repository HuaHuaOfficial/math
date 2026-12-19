import ReciprocalSums.LocalOperators.Dimension
import ReciprocalSums.LocalOperators.Capture
import ReciprocalSums.Diophantine.TameNonzero
import Mathlib.RingTheory.AdicCompletion.Noetherian

/-! All bounded character specializations of the actual
strict row pencil retain their monic determinant modulo the uniformizer.
The rows specialize over the original integral value ring, before 2
is inverted. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Movement
open ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Scarcity ReciprocalSums.DescentCohomology.Artin ReciprocalSums.DescentCohomology.Limit
open Matrix PowerSeries IsLocalRing Filter PowerSeries.WithPiTopology
open scoped Classical PowerSeries Matrix Topology PowerSeries.WithPiTopology
variable {J:Type} [Fintype J] [DecidableEq J] {d n:ℕ}

def axle (B:Grid J) : Axis J := -tip.mapMatrix B

theorem axle_pencil (A:Axis J) : axle (Pencil A)=A:=by
  apply Matrix.ext
  intro i j
  by_cases h:i=j
  · subst j
    simp [axle,Pencil,tip_put,show tip (C X)=0 from by rw [tip,PowerSeries.map_C,constantCoeff_X,map_zero]]
  simp [axle,Pencil,tip_put,h]

theorem cont_ps {R S:Type} [CommRing R] [CommRing S]
    [TopologicalSpace R] [TopologicalSpace S]
    (f:R→+*S) (hf:Continuous f) : Continuous (PowerSeries.map f):=by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt,tendsto_iff_coeff_tendsto]
  intro k
  simp only [coeff_map]
  exact (hf.comp (continuous_coeff R k)).tendsto x

theorem fixed_limit {ι:Type} {V:Filter ι} [V.NeBot]
    {L:Grid J} {B:ι→Grid J}
    (hl:Tendsto B V (𝓝 L)) (hb:∀ᶠi in V,∃A:Axis J,B i=Pencil A) :
    L=Pencil (axle L):=by
  apply Matrix.ext
  intro i j
  have f₁:Continuous (fun D:Grid J=>D i j):=continuous_id.matrix_elem i j
  have f₂:Continuous (fun D:Grid J=>tip (D i j)):=
    (cont_ps (constantCoeff:Line→+*ℤ_[2]) (continuous_constantCoeff ℤ_[2])).comp f₁
  have f₃:Continuous (fun D:Grid J=>axle D i j):=f₂.neg
  have f:Continuous (fun D:Grid J=>(Pencil (axle D)) i j):=
    continuous_const.sub ((cont_ps (C:ℤ_[2]→+*Line) continuous_C).comp f₃)
  have h:∀ᶠu in V,B u i j=(Pencil (axle (B u))) i j:=by
    filter_upwards [hb] with u hu
    obtain ⟨A,h⟩:=hu
    rw [h,axle_pencil]
  exact tendsto_nhds_unique (((continuous_id.matrix_elem i j).tendsto L|>.comp hl).congr' h)
    ((f.tendsto L).comp hl)

local notation "O" => ℤ_[2]
abbrev Store (n:ℕ) := RootRing O n
abbrev arrow (n:ℕ) : Line→+*Store n := specialize (two_mem two_adic_irreducible) n
abbrev wheel (n:ℕ) := tame (arrow n)
abbrev cycle (n:ℕ) (A:Axis J) := (arrow n).mapMatrix A

theorem pivot (n:ℕ) : wheel n (C X)=X:=by
  have h:swapVars O (C X)=X:=by
    rw [←swap_X]
    exact ReciprocalSums.EllipticCurves.Horizontal.flip_flip (X:Nine.Sheet)
  exact (congrArg (PowerSeries.map (arrow n)) h).trans (PowerSeries.map_X _)

theorem scalar (n:ℕ) (a:Line) : wheel n (put a)=C (arrow n a):=by
  have h:swapVars O (put a)=C a:=by
    apply PowerSeries.ext
    intro i
    apply PowerSeries.ext
    intro j
    change coeff j (coeff i (ReciprocalSums.EllipticCurves.Horizontal.flip (put a)))=_
    rw [coeff_flip,put,coeff_map,coeff_C,coeff_C]
    by_cases e:i=0 <;> simp [e]
  exact (congrArg (PowerSeries.map (arrow n)) h).trans (PowerSeries.map_C _ _)

theorem cut_panel (n:ℕ) (A:Axis J) :
    (wheel n).mapMatrix (Pencil A)=panel (cycle n A):=by
  apply Matrix.ext
  intro i j
  by_cases h:i=j
  · subst j
    change wheel n (Pencil A i i)=_
    simp only [Pencil,panel,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply_eq,mul_one,RingHom.mapMatrix_apply,Matrix.map_apply,
      map_sub,pivot,scalar,cycle]
  change wheel n (Pencil A i j)=_
  simp [Pencil,panel,h,scalar,cycle]

theorem lower_shadow [IsLocalRing (Store n)] (z:Nine.Sheet)
    (h:Nine.residual z=0) :
    PowerSeries.map (residue (Store n)) (wheel n z)=0 := by
  let := IsLocalHom.of_surjective (arrow n)
    (specialize_surj (two_mem two_adic_irreducible) n)
  apply PowerSeries.ext
  intro i
  rw [coeff_map,map_zero]
  change residue _ (coeff i ((PowerSeries.map (arrow n)) (swapVars O z)))=0
  rw [coeff_map,residue_eq_zero_iff]
  change ¬IsUnit (arrow n _)
  rw [isUnit_map_iff (arrow n),PowerSeries.isUnit_iff_constantCoeff,swap_edge_coeff]
  change coeff i (constantCoeff z)∈maximalIdeal O
  rw [←PadicInt.ker_toZMod,RingHom.mem_ker]
  have hh:=congrArg (coeff i) h
  change coeff i (PowerSeries.map PadicInt.toZMod (constantCoeff z))=coeff i 0 at hh
  rwa [coeff_map,map_zero] at hh

theorem monic_edge [IsLocalRing (Store n)] {A:Axis J} (h:Nine.residual (Pencil A).det=X^d) :
    PowerSeries.map (residue (Store n)) (panel (cycle n A)).det=X^d := by
  have hx: Nine.residual (C X)=X:=by
    change PowerSeries.map PadicInt.toZMod (constantCoeff (C X:Nine.Sheet))=_
    rw [constantCoeff_C,PowerSeries.map_X]
  have hz:Nine.residual ((Pencil A).det-(C X:Nine.Sheet)^d)=0:=by
    rw [map_sub,h,map_pow,hx,sub_self]
  have eq:=lower_shadow (n:=n) _ hz
  rw [map_sub,map_pow,pivot,map_sub,map_pow,PowerSeries.map_X,sub_eq_zero,
    RingHom.map_det,cut_panel] at eq
  exact eq

theorem char_series {R:Type} [CommRing R] (A:Matrix J J R) :
    (panel A).det=(A.charpoly:PowerSeries R) := by
  let q:Polynomial R→+*PowerSeries R:=Polynomial.coeToPowerSeries.ringHom
  have h:q.mapMatrix A.charmatrix=panel A := by
    apply Matrix.ext
    intro i j
    rw [RingHom.mapMatrix_apply,Matrix.map_apply,charmatrix_apply,map_sub]
    by_cases hi:i=j
    · subst j
      simp [q,panel]
    simp [q,panel,hi]
  rw [←h,←RingHom.map_det,←Matrix.charpoly]
  rfl

theorem nil_mod [IsLocalRing (Store n)] {A:Axis J} (h:Nine.residual (Pencil A).det=X^d):
    ((residue (Store n)).mapMatrix (cycle n A))^d=0:=by
  let B:=cycle n A
  let ρ:=residue (Store n)
  have he:(PowerSeries.map ρ).mapMatrix (panel B)=panel (ρ.mapMatrix B):=by
    apply Matrix.ext
    intro i j
    by_cases hi:i=j
    · subst j
      simp [panel]
    simp [panel,hi]
  have hz:=monic_edge (n:=n) h
  change PowerSeries.map ρ (panel B).det=X^d at hz
  rw [RingHom.map_det,he,char_series] at hz
  have hc:(ρ.mapMatrix B).charpoly=Polynomial.X^d:=by
    apply Polynomial.coe_injective _
    rwa [Polynomial.coe_pow,Polynomial.coe_X]
  have hk:=Matrix.aeval_self_charpoly (ρ.mapMatrix B)
  rwa [hc,map_pow,Polynomial.aeval_X] at hk

theorem full_reduce (A:Axis (Fin d)) (W:Grid (Fin d)) :
    ∃(Q:Grid (Fin d))(R:Axis (Fin d)),W=Q*Pencil A+put.mapMatrix R:=by
  choose q r h he using fun n=>compress A n W
  let V:=Ultrafilter.of (atTop:Filter ℕ)
  have hV:(V:Filter ℕ)≤atTop:=Ultrafilter.of_le _
  obtain ⟨Q,hQ⟩:=Limit.compact V q
  let : CompactSpace (Axis (Fin d)):=inferInstanceAs
    (CompactSpace (Fin d→Fin d→(Unit→₀ℕ)→O))
  let R:=(V.map r).lim
  have hR:Tendsto r V (𝓝 R):=(V.map r).le_nhds_lim
  have hc:Continuous (fun x:Axis (Fin d)=>put.mapMatrix x):=
    continuous_matrix fun i j=>(cont_ps (C:ℤ_[2]→+*Line) continuous_C).comp (continuous_id.matrix_elem i j)
  have ht:Tendsto (fun n=>q n*Pencil A+put.mapMatrix (r n)) V
      (𝓝 (Q*Pencil A+put.mapMatrix R)):=
    (hQ.mul tendsto_const_nhds).add ((hc.tendsto R).comp hR)
  refine ⟨Q,R,?_⟩
  apply Matrix.ext
  intro i j
  apply PowerSeries.ext
  intro t
  apply PowerSeries.ext
  intro u
  have hf:Continuous (fun D:Grid (Fin d)=>coeff u (coeff t (D i j))):=
    (continuous_coeff O u).comp ((continuous_coeff _ t).comp (continuous_id.matrix_elem i j))
  have heq:∀ᶠk in V, coeff u (coeff t ((q k*Pencil A+put.mapMatrix (r k)) i j))=
      coeff u (coeff t (W i j)):=by
    filter_upwards [(eventually_gt_atTop u).filter_mono hV] with k hk
    have hx:coeff u (coeff t (((C X:Nine.Sheet)^k • h k) i j))=0:=by
      rw [Matrix.smul_apply,smul_eq_mul,←map_pow,coeff_C_mul]
      exact X_pow_dvd_iff.mp (dvd_mul_right _ _) u hk
    conv_rhs => rw [he k,Matrix.add_apply,map_add,map_add,hx,add_zero]
  exact tendsto_nhds_unique tendsto_const_nhds (((hf.tendsto _).comp ht).congr' heq)

theorem wheels_onto (n:ℕ) : Function.Surjective (wheel n) := by
  exact (PowerSeries.map_surjective (arrow n) (specialize_surj _ n)).comp (swapVars O).surjective

theorem raw_reduces (n:ℕ) (A:Axis (Fin d)) (x:Fin d→PowerSeries (Store n)):
    Reduces (cycle n A) x := by
  choose w hw using fun j=>wheels_onto n (x j)
  let W:Grid (Fin d):=Matrix.of fun _ j=>w j
  obtain ⟨Q,R,h⟩:=full_reduce A W
  cases isEmpty_or_nonempty (Fin d) with
  | inl he=>exact ⟨0,0,Subsingleton.elim _ _⟩
  | inr he=>
    let i:=Classical.choice he
    refine ⟨(wheel n).mapMatrix Q i,cycle n R i,?_⟩
    have heq:=congrArg (wheel n).mapMatrix h
    rw [map_add,map_mul,cut_panel] at heq
    funext j
    have h':x j=((wheel n).mapMatrix Q*panel (cycle n A)+(wheel n).mapMatrix (put.mapMatrix R)) i j:=
      (hw j).symm.trans (congrArg (fun M=>M i j) heq)
    rw [h',Matrix.add_apply]
    change _ +wheel n (put (R i j))=_
    rw [scalar]
    rfl

theorem whole (n:ℕ) {A:Axis (Fin d)} (h:Nine.residual (Pencil A).det=X^d) :
    ∃e:(Fin d→Store n) ≃ₗ[Store n] fibre (cycle n A),
      (∀x,e x=landing (cycle n A) x) ∧
      ∀x,(X:PowerSeries (Store n)) • e x=e (x ᵥ* cycle n A):=by
  obtain ⟨hd,hl,_⟩:=value_ring two_adic_irreducible n
  have : IsHausdorff (maximalIdeal (Store n)) (Store n):=
    IsHausdorff.of_isLocalRing _ _ (Ideal.IsPrime.ne_top inferInstance)
  have hs:Function.Surjective (landing (cycle n A)):=by
    intro x
    obtain ⟨w,rfl⟩:=(rows (cycle n A)).mkQ_surjective x
    obtain ⟨t,v,rfl⟩:=raw_reduces n A w
    have ht:(rows (cycle n A)).mkQ (t ᵥ* panel (cycle n A))=0:=by
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact ⟨t,by rw [Matrix.toLin'_apply,mulVec_transpose]⟩
    exact ⟨v,by rw [map_add,ht,zero_add];rfl⟩
  exact ⟨LinearEquiv.ofBijective _ ⟨faithful (nil_mod h),hs⟩,fun _=>rfl,fun x=>motion x⟩

end ReciprocalSums.DescentCohomology.Movement
end

/-! Specialize the full limiting row relation module itself,
not one selected minor, along the actual bounded arithmetic character. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Watch
open ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Limit ReciprocalSums.DescentCohomology.Repair Matrix IsLocalRing
open scoped Classical Matrix ENat
variable {A T:Type} [CommRing A] [CommRing T] {J:Type} [Fintype J] [DecidableEq J]

def allImages (f:A→+*T) (R:Set (Matrix J J A)) : Submodule T (J→T) :=
  Submodule.span T {v|∃W∈R,∃i:J,v=(f.mapMatrix W) i}

theorem allImages_eq (f:A→+*T) (R:Set (Matrix J J A)) (L:Matrix J J A)
    (h:R=Set.range (fun Q:Matrix J J A=>Q*L)) :
    allImages f R=LinearMap.range (Matrix.toLin' (f.mapMatrix L)ᵀ):=by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨W,hW,i,rfl⟩
    rw [h] at hW
    obtain ⟨Q,rfl⟩:=hW
    refine ⟨(f.mapMatrix Q) i,?_⟩
    rw [Matrix.toLin'_apply,Matrix.mulVec_transpose]
    change (f.mapMatrix Q*f.mapMatrix L) i=(f.mapMatrix (Q*L)) i
    rw [map_mul]
  rw [Matrix.range_toLin']
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.subset_span ⟨L,by rw [h]; exact ⟨1,one_mul _⟩,i,rfl⟩

abbrev atRoot (n:ℕ) : ReciprocalSums.DescentCohomology.Nine.Sheet →+* ArithmeticFiber n :=
  (bounded _).comp (tame (specialize (two_mem two_adic_irreducible) n))

variable {d n:ℕ}

def orderAt (R:Set (Mat d)) {p:ArithmeticFiber n} (hp:Prime p) : ℕ∞ :=
  let I:=Ideal.span ({p}:Set (ArithmeticFiber n))
  let _ : I.IsPrime :=(Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let T:=Localization.AtPrime I
  let e:=(algebraMap (ArithmeticFiber n) T).comp (atRoot n)
  Module.length T ((Fin d→T) ⧸ allImages e R)

theorem length_at_root (R:Set (Mat d)) {L:Mat d}
    (h:R=Set.range (fun Q:Mat d=>Q*L))
    (hne:PowerSeries.map (residue ℤ_[2]) (PowerSeries.constantCoeff L.det)≠0)
    {p:ArithmeticFiber n} (hp:Prime p) :
    orderAt R hp = emultiplicity p (sampleAt (two_mem two_adic_irreducible) n L.det) := by
  obtain ⟨hd,hn,_⟩:=fiber_arithmetic two_adic_irreducible n
  have hL:((atRoot n).mapMatrix L).det≠0:=by
    rw [←(atRoot n).map_det]
    exact sample_ne two_adic_irreducible n hne
  have he:orderAt R hp=account hp ((atRoot n).mapMatrix L):=by
    unfold orderAt
    dsimp only
    rw [allImages_eq _ R L h]
    rfl
  rw [he,locality hp _ hL,←(atRoot n).map_det]
  rfl

theorem measured (R:Set (Mat d)) {L:Mat d}
    (h:R=Set.range (fun Q:Mat d=>Q*L))
    (hne:PowerSeries.map (residue ℤ_[2]) (PowerSeries.constantCoeff L.det)≠0)
    {p:ArithmeticFiber n} (hp:Prime p) :
    orderAt R hp = (multiplicity p (sampleAt (two_mem two_adic_irreducible) n L.det):ℕ∞) := by
  obtain ⟨hd,hn,_⟩:=fiber_arithmetic two_adic_irreducible n
  rw [length_at_root R h hne hp]
  exact (FiniteMultiplicity.of_prime_left hp (sample_ne two_adic_irreducible n hne)).emultiplicity_eq_multiplicity

variable {ι:Type} {V:Ultrafilter ι} {R:ι→Set (Mat d)} {L:Mat d}

theorem right_needed
    (h:FullRows V R=Set.range (fun Q:Mat d=>Q*L))
    (hne:PowerSeries.map (residue ℤ_[2]) (PowerSeries.constantCoeff L.det)≠0)
    {D p₀:ArithmeticFiber n} :
    D2 (sampleAt (two_mem two_adic_irreducible) n L.det) D p₀ ↔
    ∀ p:ArithmeticFiber n,∀ hp:Prime p,(Ideal.span {p}).height=1 →
      orderAt (FullRows V R) hp ≤ ((multiplicity p D + 2*multiplicity p p₀:ℕ):ℕ∞) := by
  simp only [D2,measured _ h hne,ENat.natCast_le_natCast]

end ReciprocalSums.DescentCohomology.Watch
end

/-! The same moving arithmetic matrices give every root
and every height-one multiplicity. No assumption on saturated rows is
added, and no upper bound for the strict length is asserted here. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Watch
open ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Limit ReciprocalSums.DescentCohomology.Repair Matrix IsLocalRing
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Scarcity Filter PowerSeries.WithPiTopology
open ReciprocalSums.DescentCohomology.Stage ReciprocalSums.DescentCohomology.Artin ReciprocalSums.DescentCohomology.Wires ReciprocalSums.DescentCohomology.Relative ReciprocalSums.DescentCohomology.Geometry
open ReciprocalSums.TameSymbols ReciprocalSums.ResidualRepresentations ReciprocalSums.Selmer ReciprocalSums.RayClassGroups ReciprocalSums.Frobenius ReciprocalSums.OnePlace
open ReciprocalSums.Primary ReciprocalSums.TateModule ReciprocalSums.EllipticCurves NumberField
open scoped Classical Matrix ENat Topology PowerSeries.WithPiTopology
variable {K:IntermediateField ℚ AA} {d r M:ℕ} {m:ℚ}
    {S:Finset ℕ} {ρ:Γ K→*K.fixingSubgroup}
    {θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    {ψ:K.fixingSubgroup→*Digit (height r)} {F:K→+*ℚ_[2]}

theorem at_linear {B:Mat d} {T:Set (Mat d)} (h:AtMatrix K m r S ρ θ ψ F d B T):
    ∃ A:Axis (Fin d),B=Pencil A := by
  obtain ⟨_,_,_,_,_,_,_,_,hb,_⟩:=h
  rw [hb]
  exact sheet_pencil _ _ _

variable {ι:Type} {V:Ultrafilter ι} {p:ι→ℕ}
    {φ:∀i:ι,K.fixingSubgroup→*Digit (height (p i))}
    {R:ι→Set (Mat d)} {B:ι→Mat d} {L:Mat d}

def MeasuredAt (L:Mat d) (T:Set (Mat d)) (n:ℕ) : Prop :=
  (∀z:ArithmeticFiber n,∀hz:Prime z,orderAt T hz=
    (multiplicity z (sampleAt (two_mem two_adic_irreducible) n L.det):ℕ∞)) ∧
  allImages (wheel n) T = Movement.rows (cycle n (axle L)) ∧
  ∃e:(Fin d→Store n) ≃ₗ[Store n] fibre (cycle n (axle L)),
    (∀x,e x=landing (cycle n (axle L)) x) ∧
    ∀x,(PowerSeries.X:PowerSeries (Store n)) • e x=e (x ᵥ* cycle n (axle L))

theorem sheet_at
    (hb:∀ᶠ i in V,AtMatrix K m (p i) S ρ θ (φ i) F d (B i) (R i))
    (hl:Tendsto B V (𝓝 L))
    (hr:Nine.residual L.det=PowerSeries.X^d)
    (hne:PowerSeries.map (residue ℤ_[2]) (PowerSeries.constantCoeff L.det)≠0)
    (h:FullRows V R=Set.range (fun Q:Mat d=>Q*L)) (n:ℕ):
    MeasuredAt L (FullRows V R) n := by
  have hf:=fixed_limit hl (hb.mono fun _ hi=>at_linear hi)
  have hm:=congrArg (wheel n).mapMatrix hf
  rw [cut_panel] at hm
  have hs:Nine.residual (Pencil (axle L)).det=PowerSeries.X^d:=by
    rw [←hf]
    exact hr
  refine ⟨fun _ hz=>measured _ h hne hz,?_,whole n hs⟩
  rw [allImages_eq _ _ L h,hm]

theorem root_stages (h:Realized m ρ S θ F p φ M V):
    ∃ d ≤ M,∃ (A:ι→Mat d) (L:Mat d) (R:ι→Set (Mat d)),
      (∀ᶠ i in V,AtMatrix K m (p i) S ρ θ (φ i) F d (A i) (R i) ∧ Valid (R i) (A i) ∧
        Size m S ρ θ (p i) (φ i) F=(2^cutSize (p i))^(d*(cutSize (p i)+1))) ∧
      Tendsto A V (𝓝 L) ∧ Nine.residual L.det=PowerSeries.X^d ∧
      PowerSeries.map (residue ℤ_[2]) (PowerSeries.constantCoeff L.det)≠0 ∧
      Ideal.span (FullMinors V R)=Ideal.span {L.det} ∧
      FullRows V R=Set.range (fun Q:Mat d=>Q*L) ∧
      ∀ n:ℕ,MeasuredAt L (FullRows V R) n := by
  obtain ⟨j,hj,A,Z,T,hp,hZ,_,_,hr,hne,_,hf,hT⟩:=h
  exact ⟨j,hj,A,Z,T,hp,hZ,hr,hne,hf,hT,sheet_at (hp.mono fun _ hi=>hi.1) hZ hr hne hT⟩

end ReciprocalSums.DescentCohomology.Watch
end
