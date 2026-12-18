import DotsPrimitive

/-! CP254a. Residual detection over the actual compact sheet survives
every field specialization, including those without a continuous
specialization map. Finiteness is only needed on the residual field;
the tested family of rows may be infinite. -/
noncomputable section
namespace DotsCurve.Evaluation
open Matrix PowerSeries
open scoped Classical

def origin : IntegralSheet →+* ZMod 2 :=
  (PadicInt.toZMod (p:=2)).comp (constantCoeff.comp constantCoeff)

theorem origin_unit (x : IntegralSheet) : IsUnit x ↔ origin x≠0 := by
  rw [PowerSeries.isUnit_iff_constantCoeff,PowerSeries.isUnit_iff_constantCoeff,
    ←IsLocalRing.notMem_maximalIdeal,←PadicInt.ker_toZMod,RingHom.mem_ker]
  rfl

theorem origin_onto : Function.Surjective origin := by
  intro a
  exact ⟨(a.val:IntegralSheet), by rw [map_natCast,ZMod.natCast_zmod_val]⟩

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {k : Type*} [Field k]

theorem residual_left (A : Matrix J I IntegralSheet)
    (h : ∀ v : I → ZMod 2, A.map origin *ᵥ v=0 → v=0) :
    ∃ B : Matrix I J IntegralSheet, IsUnit (B*A).det := by
  let f := Matrix.toLin' (A.map origin)
  have hf : LinearMap.ker f=⊥ :=
    bot_unique fun v hv => (show v=(0:I → ZMod 2) from h v hv)
  obtain ⟨l,hl⟩ := LinearMap.exists_leftInverse_of_injective f hf
  let L := LinearMap.toMatrix' l
  have hl' : L*A.map origin = 1 := by
    apply Matrix.toLin'.injective
    unfold L
    rw [toLin'_mul,toLin'_one,toLin'_toMatrix']
    exact hl
  choose b hb using fun i j => origin_onto (L i j)
  let B := Matrix.of b
  have hb' : B.map origin=L := Matrix.ext fun i j => hb i j
  refine ⟨B,(origin_unit _).mpr ?_⟩
  rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,hb',hl',Matrix.det_one]
  exact one_ne_zero

theorem residual_finite (A : Matrix J I IntegralSheet)
    (h : ∀ v : I → ZMod 2, A.map origin *ᵥ v=0 → v=0) (π : IntegralSheet →+* k)
    (v : I → k) (hv : A.map π *ᵥ v=0) : v=0 := by
  obtain ⟨B,hB⟩ := residual_left A h
  have hu := hB.map π
  rw [RingHom.map_det,RingHom.mapMatrix_apply] at hu
  by_contra he
  apply hu.ne_zero
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  exact ⟨v,he,by rw [Matrix.map_mul,←mulVec_mulVec,hv,mulVec_zero]⟩

end DotsCurve.Evaluation
#print axioms DotsCurve.Evaluation.residual_finite

noncomputable section
namespace DotsCurve.Evaluation
open Matrix
open scoped Classical

variable {I J : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k]

theorem residual_rows (A : Matrix J I IntegralSheet)
    (h : ∀ v : I → ZMod 2, A.map origin *ᵥ v=0 → v=0) (π : IntegralSheet →+* k)
    (v : I → k) (hv : A.map π *ᵥ v=0) : v=0 := by
  let L := Set.range (A.map origin)
  let t (r : L) : J := r.property.choose
  let B : Matrix L I IntegralSheet := Matrix.of fun r => A (t r)
  have hB (w : I → ZMod 2) (hw : B.map origin *ᵥ w=0) : w=0 := by
    apply h
    funext j
    let r : L := ⟨A.map origin j,j,rfl⟩
    have hr : A.map origin (t r)=A.map origin j := r.property.choose_spec
    change A.map origin j ⬝ᵥ w=0
    rw [←hr]
    exact congrFun hw r
  exact residual_finite B hB π v (funext fun r => congrFun hv (t r))

end DotsCurve.Evaluation
#print axioms DotsCurve.Evaluation.residual_rows

/-! CP254c. No fixed evaluation list is postulated. If each residual
stage separates cochains, testing *all sequences* does so even after
specializing to a height-one field. -/
noncomputable section
namespace DotsCurve.Evaluation
open PowerSeries Filter Matrix
open scoped Classical Topology PowerSeries.WithPiTopology

attribute [local instance] compact_sheet

variable {I G A : Type*} [Fintype A] [DecidableEq A] {k : Type*} [Field k]

theorem residue_eventual {u : Filter I} {x : I → IntegralSheet} {y : IntegralSheet}
    (h : Tendsto x u (𝓝 y)) : ∀ᶠ i in u, origin (x i)=origin y := by
  have hc := (WithPiTopology.continuous_constantCoeff ℤ_[2]).comp
    (WithPiTopology.continuous_constantCoeff (PowerSeries ℤ_[2]))
  have ht := Metric.tendsto_nhds.mp ((hc.tendsto _).comp h) 1 zero_lt_one
  filter_upwards [ht] with i hi
  rw [dist_eq_norm] at hi
  apply sub_eq_zero.mp
  rw [←map_sub]
  by_contra he
  have hu := (origin_unit _).mpr he
  rw [isUnit_iff_constantCoeff,isUnit_iff_constantCoeff,PadicInt.isUnit_iff,map_sub,map_sub] at hu
  exact hi.ne hu

def entries (u : Ultrafilter I) (f : I → G → Matrix (Fin 2) A IntegralSheet)
    (x : I → G) : Matrix (Fin 2) A IntegralSheet :=
  Matrix.of fun r j => atU u fun i => f i (x i) r j

def Separates (f : G → Matrix (Fin 2) A IntegralSheet) : Prop :=
  ∀ v : A → ZMod 2, (∀ g, (f g).map origin *ᵥ v=0) → v=0

omit [DecidableEq A] in
theorem separates_entries [Nonempty G] (u : Ultrafilter I)
    (f : I → G → Matrix (Fin 2) A IntegralSheet)
    (h : ∀ᶠ i in (u:Filter I), Separates (f i)) : Separates (entries u f) := by
  intro v hv
  by_contra hn
  have hm (i : I) : ∃ g, Separates (f i) → (f i g).map origin *ᵥ v≠0 := by
    by_cases hh : Separates (f i)
    · have he := mt (hh v) hn
      obtain ⟨g,hg⟩ := not_forall.mp he
      exact ⟨g,fun _ => hg⟩
    · exact ⟨Classical.arbitrary _,fun e => (hh e).elim⟩
  choose x hx using hm
  have he : ∀ᶠ i in (u:Filter I), ∀ r j, origin (f i (x i) r j)=origin (entries u f x r j) :=
    eventually_all.mpr fun r => eventually_all.mpr fun j =>
      residue_eventual (toU u (fun i => f i (x i) r j))
  obtain ⟨i,hi,heq⟩ := (h.and he).exists
  have hz : (f i (x i)).map origin = (entries u f x).map origin := Matrix.ext heq
  exact hx i hi (by rw [hz,hv])

theorem Separates.specialize {f : G → Matrix (Fin 2) A IntegralSheet} (h : Separates f)
    (π : IntegralSheet →+* k) (v : A → k) (hv : ∀ g, (f g).map π *ᵥ v=0) : v=0 := by
  let W : Matrix (G × Fin 2) A IntegralSheet := Matrix.of fun p j => f p.1 p.2 j
  exact residual_rows W (fun w hw => h w (fun g => funext fun r => congrFun hw (g,r))) π v
    (funext fun p => congrFun (hv p.1) p.2)

end DotsCurve.Evaluation
#print axioms DotsCurve.Evaluation.separates_entries
#print axioms DotsCurve.Evaluation.Separates.specialize

/-! CP254d. A model evaluation needs only genuine cochain equations
and residual separation. The two field conditions on representatives
are cycle compatibility and no kernel modulo degree-zero images. -/
noncomputable section
namespace DotsCurve.Evaluation
open Matrix
open scoped Classical

variable {G A B k : Type*} [Group G] [Fintype A] [DecidableEq A]
    [Fintype B] [Field k] {ρ : G →* M k}
    {E : G → Matrix (Fin 2) A IntegralSheet}
    {D₀ : Matrix A (Fin 2) k} {D₁ : Matrix B A k}
    {π : IntegralSheet →+* k} {w : A → k}

def read (E : G → Matrix (Fin 2) A IntegralSheet) (π : IntegralSheet →+* k)
    (w : A → k) (g : G) := (E g).map π *ᵥ w

theorem Separates.boundary_iff (h : Separates E)
    (h₀ : ∀ g, (E g).map π * D₀=ρ g-1) :
    Boundary ρ (read E π w) ↔ ∃ v, D₀ *ᵥ v=w := by
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨v,sub_eq_zero.mp (h.specialize π _ ?_)⟩
    intro g
    rw [mulVec_sub,mulVec_mulVec,h₀,sub_mulVec,one_mulVec]
    exact sub_eq_zero.mpr (hv g).symm
  · rintro ⟨v,rfl⟩
    exact ⟨v,fun g => by rw [read,mulVec_mulVec,h₀,sub_mulVec,one_mulVec]⟩

omit [DecidableEq A] in
theorem read_cross
    (h₁ : ∀ g b, ∃ H : Matrix (Fin 2) B k,
      (E (g*b)).map π = (E g).map π + ρ g*(E b).map π + H*D₁)
    (hw : D₁ *ᵥ w = 0) :
    Cross ρ (read E π w) := by
  intro g b
  obtain ⟨H,hH⟩ := h₁ g b
  rw [read,read,read,hH,add_mulVec,add_mulVec,←mulVec_mulVec,←mulVec_mulVec,hw,
    mulVec_zero,add_zero]

end DotsCurve.Evaluation
#print axioms DotsCurve.Evaluation.Separates.boundary_iff
#print axioms DotsCurve.Evaluation.read_cross
