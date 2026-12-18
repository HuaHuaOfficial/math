import DotsCMVerified

/-! CP641–645. The finite quotient is fixed while the Tate precision and
the auxiliary places are varied. All cochain components are taken on
the same ultrafilter. The conductor is held fixed in this file. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace DotsCurve.Derivative.Distribution.Fixed
open Evaluation Center AstraSelmer G5.AstraTate G5.AstraShear Filter Matrix Inert TateImage Horizontal
open scoped Classical Topology PowerSeries.WithPiTopology
attribute [local instance] compact_sheet na_sheet

variable {χ:Quad ℚ} {m:ℚ} {K I R:Type*} [CommGroup K] [Fintype K]
    [CommRing R] {n:ℕ} {U:Axes (Geom m)}
    {u:Ultrafilter I} {Δ:Distribution χ K} {w:K→*Cyc (n+1)}
    {a:I→ℕ} {C:I→Δ.π.ker→Geom m}


theorem unique_label (u:Ultrafilter I) (x:I→K) :
    ∃! j:K,∀ᶠ i in (u:Filter I), x i=j := by
  have h : ∃ j:K,∀ᶠ i in (u:Filter I), x i=j :=
    (Ultrafilter.eventually_exists_iff (f:=u) (P:=fun j i=>x i=j)).mp
      (Eventually.of_forall fun i=>⟨x i,rfl⟩)
  obtain ⟨j,hj⟩ := h
  refine ⟨j,hj,fun l hl=>?_⟩
  obtain ⟨_,he,hf⟩ := (hl.and hj).exists
  exact he.symm.trans hf

def labels (u:Ultrafilter I) : (I→K) →* K where
  toFun x := (unique_label u x).exists.choose
  map_one' := (unique_label u 1).unique (unique_label u 1).exists.choose_spec
    (Eventually.of_forall fun _=>rfl)
  map_mul' x y := by
    apply (unique_label u (x*y)).unique (unique_label u (x*y)).exists.choose_spec
    filter_upwards [(unique_label u x).exists.choose_spec,
      (unique_label u y).exists.choose_spec] with i hx hy
    rw [Pi.mul_apply,hx,hy]

theorem labels_event (u:Ultrafilter I) (x:I→K) :
    ∀ᶠ i in (u:Filter I), x i=labels u x :=
  (unique_label u x).exists.choose_spec

theorem labels_const (u:Ultrafilter I) (j:K) : labels u (fun _=>j)=j :=
  (unique_label u (fun _=>j)).unique (labels_event _ _) (Eventually.of_forall fun _=>rfl)

def nameAt (u:Ultrafilter I) (Δ:Distribution χ K) : (I→cutGroup χ) →* K :=
  (labels u).comp (TateImage.each Δ.π)

theorem name_event (u:Ultrafilter I) (Δ:Distribution χ K) (x:I→cutGroup χ) :
    ∀ᶠ i in (u:Filter I), Δ.π (x i)=nameAt u Δ x :=
  labels_event u (fun i=>Δ.π (x i))

theorem slot_ext (U:Axes (Geom m)) {z y:V ℤ_[2]} (h:∀b,slot U b z=slot U b y) :
    z=y := by
  have hr : Rep U (fun c=>slot U c z) (z 0) (z 1) :=
    fun c=>⟨_,_,repr_val c _,repr_val c _,rfl⟩
  have hs : Rep U (fun c=>slot U c z) (y 0) (y 1) :=
    fun c=>⟨_,_,repr_val c _,repr_val c _,(h c).symm⟩
  have hd := rep_unique U hr hs
  funext j
  fin_cases j
  · exact hd.1
  · exact hd.2

variable {X Q:I→Geom m}

omit [Fintype K] in
theorem face_event (hc:∀i,Descent (X i) (Q i) (a i) Δ.π.ker (C i))
    (ha:Tendsto a (u:Filter I) atTop)
    (U:Axes (Geom m)) (b:ℕ) (x:I→cutGroup χ) (j:K) :
    ∀ᶠ i in (u:Filter I),
      slot U b (atom u Δ U a C x j)=(2^(a i-b):ℕ) • Δ.terms (C i) (x i) j := by
  have ht : Tendsto (fun i=>fun l=>(Δ.points U (a i) (C i) (x i) j l:ℤ_[2]))
      (u:Filter I) (𝓝 (atom u Δ U a C x j)) :=
    tendsto_pi_nhds.mpr fun l=>toU u _
  filter_upwards [ha.eventually (eventually_ge_atTop b),slot_event U b ht] with i hi he
  exact he.symm.trans (slot_step U hi (terms_tors (hc i) _ _))

theorem atom_cross (hc:∀i,Descent (X i) (Q i) (a i) Δ.π.ker (C i))
    (ha:Tendsto a (u:Filter I) atTop)
    (U:Axes (Geom m)) (x y:I→cutGroup χ) (j:K) :
    atom u Δ U a C (x*y) j = atom u Δ U a C x j +
      TateImage.limit u (overCut U χ) x *ᵥ atom u Δ U a C y ((nameAt u Δ x)⁻¹*j) := by
  apply slot_ext U
  intro b
  let t:=(nameAt u Δ x)⁻¹*j
  have he := face_event hc ha U b
  obtain ⟨i,hxy,hx,hy,hm,hn⟩ :=
    ((he (x*y) j).and ((he x j).and ((he y t).and
      ((slot_motion (u:=u) U b x (atom u Δ U a C y t)).and (name_event u Δ x))))).exists
  rw [map_add,hxy,hx,hm,hy,Pi.mul_apply,terms_cross (hc i),hn,smul_add,map_nsmul]

#print axioms unique_label
#print axioms labels_event
#print axioms labels_const
#print axioms slot_ext
#print axioms atom_cross
end DotsCurve.Derivative.Distribution.Fixed
end

/-! CP646–653. The actual primitive twist and true corestricted cocycle.
No finite-conductor character identity is asserted on the uncut
two-variable sheet. It only needs to hold in the actual arithmetic fibre. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace DotsCurve.Derivative.Distribution.Fixed
open Evaluation Center AstraSelmer G5.AstraTate G5.AstraShear Filter Matrix Inert TateImage Horizontal
open scoped Classical Topology PowerSeries.WithPiTopology
attribute [local instance] compact_sheet na_sheet

variable {χ:Quad ℚ} {m:ℚ} {K I R:Type*} [CommGroup K] [Fintype K]
    [CommRing R] {n:ℕ} {U:Axes (Geom m)}
    {u:Ultrafilter I} {Δ:Distribution χ K} {w:K→*Cyc (n+1)}
    {a:I→ℕ} {C:I→Δ.π.ker→Geom m}


def characterAt (w:K→*Cyc (n+1)) (ξ:ArithmeticFiber n →+* R) : K→*R :=
  ((ιn ξ).toMonoidHom.comp (cyclic (full n))).comp w

omit [Fintype K] in
theorem character_val (w:K→*Cyc (n+1)) (ξ:ArithmeticFiber n →+* R) (j:K) :
    characterAt w ξ j = ringHeight ξ (weights w j) := by
  rw [weights,map_pow,ring_primary]
  change ιn ξ (coord n ^ (w j).toAdd.val)=_
  rw [map_pow]
  rfl

def evaluate (u:Ultrafilter I) (w:K→*Cyc (n+1)) (ξ:ArithmeticFiber n →+* R) : (I→K)→*R :=
  (characterAt w ξ).comp (labels u)

theorem weight_val {F:Type*} [Field F] (u:Ultrafilter I) (w:K→*Cyc (n+1))
    (ξ:ArithmeticFiber n →+* F) (x:I→cutGroup χ) :
    TateImage.weight Δ.π (evaluate u w ξ) x =
    ringHeight ξ (weights w (nameAt u Δ x)) :=
  character_val w ξ _

theorem actionAt (x:I→cutGroup χ) :
    FiniteModel.action u (stage U (fun _=>Δ) (fun _=>weights w)) x =
      weights w (nameAt u Δ x) • (TateImage.limit u (overCut U χ) x).map coeff := by
  apply tendsto_nhds_unique (matrixAt_tendsto u _)
  have hc : Continuous (fun y:T=>y.map coeff) := continuous_id.matrix_map coeff_cont
  have hw : Tendsto (fun i=>weights w (Δ.π (x i))) (u:Filter I)
      (𝓝 (weights w (nameAt u Δ x))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [name_event u Δ x] with i hi
    rw [hi]
  exact hw.smul ((hc.tendsto _).comp (ultra_tendsto u (fun i=>overCut U χ (x i))))

theorem value_sum (ξ:ArithmeticFiber n →+* R) (x:I→cutGroup χ) (r:Fin 2) :
    chosen u (fun _=>Δ) U a C (fun _=>weights w) (ringHeight ξ) x r =
      ∑j:K,characterAt w ξ j * coeffTo ξ (atom u Δ U a C x j r) := by
  rw [chosen,expand,map_sum]
  refine Finset.sum_congr rfl fun j _=>?_
  rw [character_val,map_mul,coeff,ring_constants]

theorem equation {X Q:I→Geom m} (hc:∀i,Descent (X i) (Q i) (a i) Δ.π.ker (C i))
    (ha:Tendsto a (u:Filter I) atTop)
    (U:Axes (Geom m)) (w:K→*Cyc (n+1)) (ξ:ArithmeticFiber n →+* R)
    (x y:I→cutGroup χ) :
    let z := chosen u (fun _=>Δ) U a C (fun _=>weights w) (ringHeight ξ)
    z (x*y)=z x +
      (FiniteModel.action u (stage U (fun _=>Δ) (fun _=>weights w)) x).map (ringHeight ξ)
        *ᵥ z y := by
  have he (t:ℤ_[2]) : ringHeight ξ (coeff t)=coeffTo ξ t := ring_constants ξ t
  dsimp only
  funext r
  rw [Pi.add_apply,value_sum,value_sum,actionAt]
  simp only [atom_cross hc ha,Pi.add_apply,map_add,mul_add,Finset.sum_add_distrib]
  congr 1
  simp only [mulVec,dotProduct,Fin.sum_univ_two,Matrix.map_apply,Matrix.smul_apply,
    smul_eq_mul,map_mul,he,value_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Fintype.sum_equiv (Equiv.mulLeft (nameAt u Δ x)⁻¹) _ _ fun j=>?_
  have hk : characterAt w ξ (nameAt u Δ x) *
      characterAt w ξ ((nameAt u Δ x)⁻¹*j) = characterAt w ξ j := by
    rw [←map_mul,mul_inv_cancel_left]
  rw [show Equiv.mulLeft (nameAt u Δ x)⁻¹ j=(nameAt u Δ x)⁻¹*j from rfl,
    ←hk,←character_val]
  simp only [map_add,map_mul]
  ring

section
variable {F:Type*} [Field F] (ξ:ArithmeticFiber n →+* F)

def twistAt (u:Ultrafilter I) (Δ:Distribution χ K) (U:Axes (Geom m))
    (w:K→*Cyc (n+1)) (ξ:ArithmeticFiber n →+* F) :=
  twist (TateImage.weight Δ.π (evaluate u w ξ)) (coeffTo ξ)
    (TateImage.limit u (overCut U χ))

theorem at_twist (x:I→cutGroup χ) :
    (FiniteModel.action u (stage U (fun _=>Δ) (fun _=>weights w)) x).map (ringHeight ξ) =
      twistAt u Δ U w ξ x := by
  rw [actionAt,twistAt,twist_apply,weight_val]
  apply Matrix.ext
  intro i j
  have he (a:ℤ_[2]) : ringHeight ξ (coeff a)=coeffTo ξ a := ring_constants ξ a
  simp only [map_apply,Matrix.smul_apply,smul_eq_mul,map_mul,he,RingHom.mapMatrix_apply]

theorem crossed {X Q:I→Geom m} (hc:∀i,Descent (X i) (Q i) (a i) Δ.π.ker (C i))
    (ha:Tendsto a (u:Filter I) atTop) (U:Axes (Geom m)) (w:K→*Cyc (n+1)) :
    Cross (twistAt u Δ U w ξ)
      (chosen u (fun _=>Δ) U a C (fun _=>weights w) (ringHeight ξ)) := by
  intro x y
  rw [←at_twist]
  exact equation hc ha U w ξ x y

theorem nonboundary (h:Essential u (fun _=>Δ) U a C (fun _=>weights w) ξ) :
    ¬Boundary (twistAt u Δ U w ξ)
      (chosen u (fun _=>Δ) U a C (fun _=>weights w) (ringHeight ξ)) := by
  rintro ⟨v,hv⟩
  exact h ⟨v,fun x=>by rw [at_twist];exact hv x⟩

end
#print axioms character_val
#print axioms actionAt
#print axioms value_sum
#print axioms equation
#print axioms at_twist
#print axioms crossed
#print axioms nonboundary
end DotsCurve.Derivative.Distribution.Fixed
end