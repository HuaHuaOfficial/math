import ReciprocalSums.LocalOperators.Metric
import ReciprocalSums.LocalOperators.Vanishing
import ReciprocalSums.LocalOperators.Dial

/-! Horizontal multiplicity is detected by genuine
coordinates annihilated before reduction over the value DVR.  Their
characters remain separated even after the geometric degree-two map. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Pass.Lens
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Watch ReciprocalSums.DescentCohomology.Limit ReciprocalSums.DescentCohomology.Scarcity
open Filter Module Matrix Polynomial
open scoped Classical
variable {n d:ℕ} {p:ArithmeticFiber n} (L:Lens p)

theorem stable_rank (hp:Prime p) (A:Module.End (Store n) (Fin d→Store n)) {k:ℕ}
    (hk:p^k∣algebraMap (PowerSeries (Store n)) (ArithmeticFiber n)
      (A.charpoly:PowerSeries (Store n))):
    ∀ᶠ j:ℕ in atTop,L.test.natDegree*k ≤
       finrank (Store n) (LinearMap.ker (aeval A (L.raised j))):=by
  obtain ⟨hd,hl,_⟩:=value_ring two_adic_irreducible n
  obtain ⟨hf,_,_⟩:=fiber_arithmetic two_adic_irreducible n
  filter_upwards [cut_factor A L.mark.monic L.pos] with j hj
  obtain ⟨u,v,hu,he,ha,hv⟩:=hj
  have hz:¬p∣algebraMap (PowerSeries (Store n)) (ArithmeticFiber n)
      (v:PowerSeries (Store n)):=by
    have hl:=L.reflect v 1
    rw [pow_one,raised,pow_one] at hl
    exact mt hl.mp hv
  rw [ha,Polynomial.coe_mul,map_mul] at hk
  rw [raised,←he]
  exact L.width hu.ne_zero (hp.pow_dvd_of_dvd_mul_right k hz hk)

theorem sample_character (n:ℕ) (A:Axis (Fin d)):
    sampleAt (two_mem two_adic_irreducible) n (Pencil A).det=
      algebraMap (PowerSeries (Store n)) (ArithmeticFiber n)
        ((cycle n A).charpoly:PowerSeries (Store n)):=by
  change algebraMap (PowerSeries (Store n)) (ArithmeticFiber n)
       (wheel n (Pencil A).det)=_
  rw [RingHom.map_det,cut_panel,char_series]

theorem stages (hp:Prime p) (A:Axis (Fin d)):
    ∀ᶠ j:ℕ in atTop,L.test.natDegree*
        multiplicity p (sampleAt (two_mem two_adic_irreducible) n (Pencil A).det) ≤
      finrank (Store n) (LinearMap.ker (aeval (cycle n A) (L.raised j)).toLin'):=by
  have h:=sample_character n A
  have ha:p^multiplicity p (sampleAt (two_mem two_adic_irreducible) n (Pencil A).det) ∣
      algebraMap (PowerSeries (Store n)) (ArithmeticFiber n)
       ((cycle n A).toLin'.charpoly:PowerSeries (Store n)):=by
    rw [Matrix.charpoly_toLin',←h]
    exact pow_multiplicity_dvd _ _
  filter_upwards [L.stable_rank hp (cycle n A).toLin' ha] with j hj
  have he:(aeval (cycle n A) (L.raised j)).toLin'=aeval (cycle n A).toLin' (L.raised j):=
    (Polynomial.aeval_algHom_apply Matrix.toLinAlgEquiv' (cycle n A) (L.raised j)).symm
  rwa [he]

end ReciprocalSums.DescentCohomology.Pass.Lens
end

noncomputable section
namespace ReciprocalSums.DescentCohomology.Radial
open ReciprocalSums.DescentCohomology.Pass Module Matrix ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Dual
open scoped Classical
variable {n d e:ℕ} {J H:Type} [Fintype J] [DecidableEq J] [Fintype H]

local notation "O" => ℤ_[2]

def sound (m:Store n→ₗ[O]O) (e:ℕ) (x:J→Store n) (i:J):Dual.Char (Store n):=
  (Centre.note e).comp (Pair m (x i)).toAddMonoidHom

omit [Fintype J] [DecidableEq J] in
theorem sound_shallow (m:Store n→ₗ[O]O) (e:ℕ) (x:J→Store n) (i:J) :
    Depth e (sound m e x i):=by
  intro z
  change (2:ℕ)^e • Centre.voice e (PadicInt.toZModPow e (m (z*x i)))=0
  rw [←map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,map_zero]

omit [DecidableEq J] in
theorem sound_push (m:Store n→ₗ[O]O) (e:ℕ) (x:J→Store n) (B:Matrix J J (Store n)):
    transpose_action B (sound m e x)=sound m e (B *ᵥ x):=by
  funext i
  apply AddMonoidHom.ext
  intro z
  change (∑j,Centre.note e (m (B i j*z*x j)))=Centre.note e (m (z*(B *ᵥ x) i))
  rw [Matrix.mulVec,dotProduct,Finset.mul_sum,map_sum,map_sum]
  exact Finset.sum_congr rfl fun j _=>by rw [mul_comm (B i j),mul_assoc]

theorem sound_detect {m:Store n→ₗ[O]O} (hm:Function.Surjective (Pair m))
    {x y:J→Store n}
    (he:∀i z,(2:ℕ) • sound m (e+1) x i z=(2:ℕ) • sound m (e+1) y i z)
    (φ:(J→Store n)→ₗ[O]O):Centre.note e (φ x)=Centre.note e (φ y):=by
  have hj (i:J) : Centre.note e (φ (Pi.single i (x i)))=
      Centre.note e (φ (Pi.single i (y i))):=by
    obtain ⟨u,hu⟩:=hm (φ.comp (LinearMap.single O (fun _:J=>Store n) i))
    have hb (v:Store n):m (u*v)=φ (Pi.single i v):=by
      rw [mul_comm]
      exact DFunLike.congr_fun hu v
    have hi:=he i u
    change (2:ℕ) • Centre.note (e+1) (m (u*x i))=
      (2:ℕ) • Centre.note (e+1) (m (u*y i)) at hi
    rw [←map_nsmul (Centre.note (e+1)),←map_nsmul (Centre.note (e+1)),
      Centre.note_eq,nsmul_eq_mul,nsmul_eq_mul,←sub_eq_zero,
      ←map_sub,←RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton,
      ←mul_sub,pow_succ'] at hi
    rw [←hb,←hb,Centre.note_eq,←sub_eq_zero,←map_sub,←RingHom.mem_ker,
      PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
    exact (mul_dvd_mul_iff_left (by norm_num:(↑(2:ℕ):O)≠0)).mp hi
  have hs (v:J→Store n):(∑i,Pi.single i (v i))=v:=by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have hh:=Finset.sum_congr (rfl : (Finset.univ:Finset J)=Finset.univ) (fun j _=>hj j)
  simpa only [←map_sum,hs] using hh

theorem realize_sound (m:Store n→ₗ[O]O) (hm:Function.Surjective (Pair m))
    (e:ℕ) (B:Matrix J J (Store n))
    {Z Y:Type} [AddCommGroup Z] [Module O Z] [AddCommGroup Y] [Module O Y]
    (T:(Z × Y)≃ₗ[O](J→Store n)) (G:Basis H O Z)
    (hB:∀x,B *ᵥ T (x,0)=0) :
    ∃ W:(H→ZMod (2^e))→J→Dual.Char (Store n),
      (∀x y,(∀j z,(2:ℕ) • W x j z=(2:ℕ) • W y j z)→x=y) ∧
      ∀x,(∀j,Depth (e+1) (W x j)) ∧ transpose_action B (W x)=0:=by
  let X (u:H→ZMod (2^e)):=G.equivFun.symm (fun i=>((u i).val:O))
  let V (u:H→ZMod (2^e)):=T (X u,0)
  refine ⟨fun u=>sound m (e+1) (V u),?_,fun u=>⟨sound_shallow m (e+1) (V u),?_⟩⟩
  · intro x y he
    funext i
    let φ:(J→Store n)→ₗ[O]O:=((LinearMap.proj i).comp G.equivFun.toLinearMap).comp
      ((LinearMap.fst O Z Y).comp T.symm.toLinearMap)
    have hf (u:H→ZMod (2^e)):φ (V u)=((u i).val:O):=by
      change G.equivFun (T.symm (T (G.equivFun.symm (fun j=>((u j).val:O)),0))).1 i=_
      rw [T.symm_apply_apply]
      exact congrFun (G.equivFun.apply_symm_apply _) i
    have hd:=(Centre.note_eq _ _).mp (sound_detect (x:=V x) (y:=V y) hm he φ)
    rwa [hf,hf,map_natCast,map_natCast,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at hd
  · rw [sound_push,show B *ᵥ V u=0 from hB (X u)]
    funext i
    apply AddMonoidHom.ext
    intro z
    change Centre.note (e+1) (m (z*(0:J→Store n) i))=0
    rw [Pi.zero_apply,mul_zero,map_zero,map_zero]

theorem source_rows (n e:ℕ) (B:Matrix J J (Store n)):
    ∃ W:((Fin (2^n) × Fin (finrank (Store n) (LinearMap.ker B.toLin')))→ZMod (2^e))→
        J→Dual.Char (Store n),
      (∀x y,(∀j z,(2:ℕ) • W x j z=(2:ℕ) • W y j z)→x=y) ∧
      ∀x,(∀j,Depth (e+1) (W x j)) ∧ transpose_action B (W x)=0:=by
  obtain ⟨hd,hl,_⟩:=value_ring two_adic_irreducible n
  let F:=B.toLin'.rangeRestrict
  obtain ⟨T,hT⟩:=splits_map F (LinearMap.range_eq_top.mp (B.toLin'.range_rangeRestrict))
  have hr:LinearMap.ker F=LinearMap.ker B.toLin':=by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    exact ⟨fun h=>congrArg Subtype.val h,fun h=>Subtype.ext h⟩
  rw [←hr]
  let b:=AdjoinRoot.powerBasisAux' (shift_monic O n)
  let c:=Module.finBasis (Store n) (LinearMap.ker F)
  let Z:=b.smulTower c
  let P:PowerBasis O (Store n):=AdjoinRoot.powerBasis' (shift_monic O n)
  have hp:0<P.dim:=by
    change 0<(shift O n).natDegree
    rw [shift_degree]
    positivity
  refine realize_sound _ (perfect P hp).surjective e B (T.restrictScalars O)
    (Z.reindex (Equiv.prodCongr (finCongr (shift_degree O n)) (Equiv.refl _))) ?_
  intro x
  have hx:F (T (x,0))=0:=hT (x,0)
  exact congrArg Subtype.val hx

end ReciprocalSums.DescentCohomology.Radial
end

/-! Actual strict E-cocycles on the arithmetic test space.
The original Γ, outside set and strict embedding remain unchanged.
Distinctness is checked on cocycles (the strict normalization is zero),
paying one binary digit in the isogeny and no factor depending on e. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Radial
open ReciprocalSums.Selmer (Γ resGal)
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Scarcity ReciprocalSums.DescentCohomology.Artin
open ReciprocalSums.DescentCohomology.Pass Matrix ReciprocalSums.DescentCohomology.Dual ReciprocalSums.EllipticCurves.Tower ReciprocalSums.IsogenyArithmetic ReciprocalSums.DescentCohomology.Limit
open scoped Classical Matrix

variable {n e:ℕ} {p:Polynomial (Store n)}
          {P:Type} [AddCommGroup P] {Y Z:Module.End ℤ P} {G₁ G₂:Shift P p}

theorem Accord.twice_sub (h:Accord P Y Z e p G₁) (h':Accord P Y Z e p G₂):
    Accord P Y Z e p (G₁+G₁-(G₂+G₂)):=by
  refine ⟨fun z=>?_,fun z=>?_,fun z=>?_⟩
  · change Y (G₁ z+G₁ z-(G₂ z+G₂ z))=_
    simp only [map_sub,map_add,h.left,h'.left,AddMonoidHom.sub_apply,AddMonoidHom.add_apply]
  · change Z (G₁ z+G₁ z-(G₂ z+G₂ z))=_
    simp only [map_sub,map_add,h.right,h'.right,AddMonoidHom.sub_apply,AddMonoidHom.add_apply]
  · change (2:ℕ)^e • (G₁ z+G₁ z-(G₂ z+G₂ z))=0
    rw [smul_sub,smul_add,smul_add,h.torsion,h'.torsion,add_zero,sub_self]

section Native
variable {K:Type} [Field K] [CharZero K] {m D:K} {s v:Γ K→ℕ} {I:Set (Γ K)}
    {F:K→+*ℚ_[2]} {a b c d:ℕ}
    (hm:m≠0) (hl:m≠1) (hD:D= -1)
    {G H:Shift (Cell m D s v I F a b c) p}

abbrev Tape (m:K) {n:ℕ} (p:Polynomial (Store n)):=Γ K→AdjoinRoot p→+ReciprocalSums.Selmer.Geom m

structure Strict (m:K) (s v:Γ K→ℕ) (I:Set (Γ K)) (F:K→+*ℚ_[2])
    (p:Polynomial (Store n)) (e:ℕ) (X:Tape m p):Prop where
  capped : ∀g x,(2:ℕ)^e • X g x=0
  continuousAt : ∀x,Loc (fun g=>X g x)
  outside : ∀g∈I,X g=0
  strict : ∀g,X (resGal F g)=0
  rule : ∀g f x,X (g*f) x=X g x+ReciprocalSums.Selmer.act m g (X f (phase p s v g*x))

def observe (G: Shift (Cell m D s v I F a b c) p):Tape m p :=
  fun g=>(dual hm hl hD).comp (traceAt G g)

theorem Accord.observation (h:Accord (Cell m D s v I F a b c) (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) (Artin.U (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) e p G):
    Strict m s v I F p e (observe hm hl hD G):=by
  refine ⟨fun g x=>?_,fun x g=>?_,fun g hg=>?_,fun g=>?_,fun g f x=>?_⟩
  · change (2:ℕ)^e • dual hm hl hD (traceAt G g x)=0
    rw [←map_nsmul]
    have hz:=(congrArg (fun w:(Cell m D s v I F a b c)=>w.val g 0 0) (h.torsion x))
    change (2:ℕ)^e • traceAt G g x=0 at hz
    rw [hz,map_zero]
  · exact ((G x).property.2.2.1 0 0 g).mono (fun _ he=>congrArg (dual hm hl hD) he)
  · apply AddMonoidHom.ext
    intro x
    change dual hm hl hD ((G x).val g 0 0)=0
    rw [(G x).property.2.2.2.1 g hg];exact map_zero _
  · apply AddMonoidHom.ext
    intro x
    change dual hm hl hD ((G x).val (resGal F g) 0 0)=0
    rw [(G x).property.2.2.2.2.1 g];exact map_zero _
  · change dual hm hl hD (traceAt G (g*f) x)=_
    rw [h.rule,map_add]
    exact congrArg (fun t=>dual hm hl hD (traceAt G g x)+t)
      (dual_action hm hl hD g (traceAt G f (phase p s v g*x)))

theorem Accord.recover (h:Accord (Cell m D s v I F a b c) (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) (Artin.U (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) e p G)
    (h':Accord (Cell m D s v I F a b c) (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) (Artin.U (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) e p H)
    (he:observe hm hl hD G=observe hm hl hD H)
    (z:AdjoinRoot p):(2:ℕ) • G z=(2:ℕ) • H z:=by
  have hh:=h.twice_sub h'
  have hg:∀g x,traceAt (G+G-(H+H)) g x=0:=by
    intro g x
    have hx:=DFunLike.congr_fun (congrFun he g) x
    change dual hm hl hD (traceAt G g x)=dual hm hl hD (traceAt H g x) at hx
    have hv:=congrArg (geo hm hl hD) hx
    rw [geo_dual,geo_dual] at hv
    exact sub_eq_zero.mpr hv
  have hw:=DFunLike.congr_fun (hh.zero hg) z
  rw [two_nsmul,two_nsmul]
  exact sub_eq_zero.mp hw

include hm hl hD in
theorem populate {J:Type} {M:Mat d}
    (h:Room (Cell m D s v I F a b c) (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) (Artin.U (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) M n e b)
    {W:J→Fin d→Dual.Char (Store n)}
    (hi:∀x y,(∀j z,(2:ℕ) • W x j z=(2:ℕ) • W y j z)→x=y)
    (hw:∀x,(∀j,Depth e (W x j)) ∧
      transpose_action (Polynomial.aeval (cycle n (axle M)) p) (W x)=0):
    ∃ X:J→Tape m p,Function.Injective X ∧ ∀x,Strict m s v I F p e (X x):=by
  obtain ⟨l,hi',h₀⟩:=h
  choose A ha using fun x=>h₀ (W x) (hw x).1
  choose R hr using fun x=>acquire hi' (hw x).1 (ha x).2.2 (hw x).2
  refine ⟨fun x=>observe hm hl hD (R x),?_,fun x=>(hr x).1.observation hm hl hD⟩
  intro x y hxy
  apply hi x y
  intro j z
  have hh:=(hr x).1.recover hm hl hD (hr y).1 hxy (AdjoinRoot.of p z)
  rw [(hr x).2.first,(hr y).2.first] at hh
  have ht:=congrArg (l j) hh
  rwa [map_nsmul,map_nsmul,(ha x).2.1.first,(ha y).2.1.first] at ht

end Native
end ReciprocalSums.DescentCohomology.Radial
end

/-! Fix a test and its depth before taking the original
moving auxiliary prime. No change of ultrafilter or character is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Radial
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Scarcity ReciprocalSums.DescentCohomology.Artin
open ReciprocalSums.DescentCohomology.Wires ReciprocalSums.DescentCohomology.Relative ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.DescentCohomology.Stage ReciprocalSums.DescentCohomology.Repair
open ReciprocalSums.TameSymbols ReciprocalSums.ResidualRepresentations ReciprocalSums.Selmer ReciprocalSums.RayClassGroups ReciprocalSums.EllipticCurves Filter
open ReciprocalSums.Frobenius ReciprocalSums.Primary ReciprocalSums.OnePlace ReciprocalSums.TateModule ReciprocalSums.DescentCohomology.Limit
open PowerSeries.WithPiTopology Module Matrix
open scoped Topology PowerSeries.WithPiTopology Classical

variable {K:IntermediateField ℚ AA} {r n d e:ℕ} {m:ℚ}
    {S:Finset ℕ} {ρ:Γ K→*K.fixingSubgroup}
    {θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    {ψ:K.fixingSubgroup→*Digit (height r)} {F:K→+*ℚ_[2]}
    {p:ArithmeticFiber n} (Q:Lens p)

def Supply (m:ℚ) (S:Finset ℕ) (ρ:Γ K→*K.fixingSubgroup)
    (θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic)
    (r:ℕ) (ψ:K.fixingSubgroup→*Digit (height r)) (F:K→+*ℚ_[2])
    (q:Polynomial (Store n)) (e t:ℕ) : Prop :=
  ∃ X:Fin (2^(e*(2^n*t)))→Tape (m:K) q,Function.Injective X ∧
    ∀x,Strict (m:K) (project (qθ ρ θ r)) (project (ψ.comp ρ)) (outside ρ r S) F q (e+1) (X x)

theorem supply_window {L:Mat d} (hm:(m:K)≠0) (hl:(m:K)≠1)
    (h:WindowAt m S ρ θ r ψ F L n (e+1)) (q:Polynomial (Store n)) {t:ℕ}
    (ht:t≤finrank (Store n) (LinearMap.ker (Polynomial.aeval (cycle n (axle L)) q).toLin')):
    Supply m S ρ θ r ψ F q e t:=by
  let B:=Polynomial.aeval (cycle n (axle L)) q
  let J:=(Fin (2^n) × Fin (finrank (Store n) (LinearMap.ker B.toLin')))→ZMod (2^e)
  obtain ⟨W,hW,hX⟩:=source_rows n e B
  obtain ⟨X,hY,hZ⟩:=populate (a:=cutSize r) (c:=16*cutSize r) (b:=cutSize r)
    (D:=(-1:K)) (s:=project (qθ ρ θ r)) (v:=project (ψ.comp ρ))
    (I:=outside ρ r S) (F:=F) (M:=L) (n:=n) (e:=e+1) (p:=q) hm hl rfl h hW hX
  have hc:Fintype.card (Fin (2^(e*(2^n*t))))≤Fintype.card J:=by
    rw [Fintype.card_fin,show Fintype.card J=(2^e)^(2^n*finrank (Store n) (LinearMap.ker B.toLin'))
      by simp only [J,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,ZMod.card],←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht))
  obtain ⟨ι⟩:=Function.Embedding.nonempty_of_card_le hc
  exact ⟨X ∘ ι,hY.comp ι.injective,fun x=>hZ _⟩

theorem plentiful {ι:Type} {V:Ultrafilter ι} {q:ι→ℕ}
    {φ:∀i:ι,K.fixingSubgroup→*Digit (height (q i))}
    {R:ι→Set (Mat d)} {B:ι→Mat d} {L:Mat d}
    (hm:(m:K)≠0) (h₁:(m:K)≠1) (hp:Prime p)
    (hq:Tendsto (fun i=>cutSize (q i)) V atTop)
    (hb:∀ᶠ i in V,AtMatrix K m (q i) S ρ θ (φ i) F d (B i) (R i) ∧ Valid (R i) (B i) ∧
      Size m S ρ θ (q i) (φ i) F=(2^cutSize (q i))^(d*(cutSize (q i)+1)))
    (hl:Tendsto B V (𝓝 L)):
    ∀ᶠ j:ℕ in atTop,∀e:ℕ,∀ᶠ i in V,Supply m S ρ θ (q i) (φ i) F (Q.raised j) e
      (Q.test.natDegree*multiplicity p (sampleAt (two_mem two_adic_irreducible) n L.det)):=by
  have hf:=fixed_limit hl (hb.mono fun _ hi=>Watch.at_linear hi.1)
  filter_upwards [Q.stages hp (axle L)] with j hj
  rw [←hf] at hj
  intro e
  filter_upwards [all_windows hq hb hl n (e+1)] with i hi
  exact supply_window hm h₁ hi _ hj

end ReciprocalSums.DescentCohomology.Radial
end
