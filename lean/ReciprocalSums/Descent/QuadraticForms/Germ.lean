import ReciprocalSums.Descent.QuadraticForms.Orbit
import ReciprocalSums.Descent.QuadraticForms.Push

/-! Restricting embeddings along a quadratic tower, on the same absolute
algebraic closure. The split criterion is membership in the downstairs
hull and is independent of the chosen embedding representing a place. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Fibre
open ReciprocalSums.Selmer IntermediateField Module
open scoped Classical

variable {K L F:Type} [Field K] [Field L] [Field F] [CharZero K] [CharZero F]

def turn (g:Γ F) (x:View F K) : View F K:=
  (g.toRingEquiv.toRingHom.comp x.toRingHom).toRatAlgHom

theorem mem_turn {z:Ω F} {g:Γ F} {x y:View F K} (hg:∀a,g (x a)=y a)
    (hz:z∈hull x) : g z∈hull y:=by
  exact IntermediateField.adjoin_induction F (s:=Set.range x) (motive:=fun w _=>g w∈hull y)
    (by rintro _ ⟨a,rfl⟩;rw [hg];exact contains _ _)
    (fun a=>by rw [g.commutes];exact (hull y).algebraMap_mem _)
    (fun _ _ _ _ e f=>by rw [map_add];exact add_mem e f)
    (fun _ _ e=>by rw [map_inv₀];exact inv_mem e)
    (fun _ _ _ _ e f=>by rw [map_mul];exact mul_mem e f) hz

theorem in_hull {x:View F K} {a b:K} :
    BinaryNorm (ingress x a) (ingress x b) ↔
    ∃u∈hull x,∃v∈hull x,u^2-x a*v^2=x b:=by
  constructor
  · rintro ⟨u,v,h⟩
    exact ⟨u,u.property,v,v.property,by
      have e:=congrArg (hull x).val h
      rw [map_sub,map_pow,map_mul,map_pow] at e
      exact e⟩
  rintro ⟨u,hu,v,hv,h⟩
  refine ⟨⟨u,hu⟩,⟨v,hv⟩,?_⟩
  apply (hull x).val.injective
  rw [map_sub,map_pow,map_mul,map_pow]
  exact h

theorem transport {x y:View F K} (he:spot x=spot y) {a b:K} :
    BinaryNorm (ingress x a) (ingress x b) → BinaryNorm (ingress y a) (ingress y b):=by
  obtain ⟨g,hg⟩:=same.mp he
  rw [in_hull,in_hull]
  rintro ⟨u,hu,v,hv,h⟩
  exact ⟨g u,mem_turn hg hu,g v,mem_turn hg hv,by
    simpa only [map_sub,map_pow,map_mul,hg] using congrArg g h⟩

def localSign (v:Place F K) (a b:K) : ZMod 2:=
  symbol (ingress (head v) a) (ingress (head v) b)

theorem localSign_at {x:View F K} (a b:K) :
    localSign (spot x) a b=symbol (ingress x a) (ingress x b):=by
  unfold localSign symbol
  rw [show BinaryNorm (ingress (head (spot x)) a) (ingress (head (spot x)) b) ↔
      BinaryNorm (ingress x a) (ingress x b) from
      ⟨transport (realized _),transport (realized _).symm⟩]

variable [Algebra K L] [CharZero L]

def lower (K:Type) [Field K] [CharZero K] [Algebra K L] (y:View F L) : View F K :=
  y.comp (algebraMap K L).toRatAlgHom

theorem lower_apply (y:View F L) (a:K) : lower K y a=y (algebraMap K L a):=rfl

def below (K:Type) [Field K] [CharZero K] [Algebra K L] :
    Place F L → Place F K :=
  Quotient.map (lower K) (by
    rintro y z ⟨g,hg⟩
    exact ⟨g,fun a=>hg _⟩)

theorem below_spot (y:View F L) : below K (spot y)=spot (lower K y):=rfl

theorem extension (x:View F K) [Algebra.IsAlgebraic K L] :
    ∃ y:View F L,lower K y=x:=by
  let : Algebra K (Ω F):=x.toRingHom.toAlgebra
  let z:L→ₐ[K]Ω F:=IsAlgClosed.lift
  exact ⟨z.toRingHom.toRatAlgHom,AlgHom.ext z.commutes⟩

theorem line {x:View F K} {v:Place F L} (he:below K v=spot x) :
    ∃y:View F L,spot y=v ∧ lower K y=x:=by
  let z:=head v
  have h:spot (lower K z)=spot x:=by rw [←below_spot,show spot z=v from realized v,he]
  obtain ⟨g,hg⟩:=same.mp h
  exact ⟨turn g z,(same.mpr ⟨g⁻¹,fun a=>g.symm_apply_apply _⟩).trans (realized v),
    AlgHom.ext hg⟩

theorem lower_le {x:View F K} {y:View F L} (he:lower K y=x) :
    hull x≤hull y:=by
  subst x
  exact IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨a,rfl⟩;exact contains y _)

variable [Algebra.IsQuadraticExtension K L] {δ:K} {r:L}
local notation "ι" => algebraMap K L

omit [CharZero K] [CharZero L] [Algebra.IsQuadraticExtension K L] in
theorem nonzero (hd:¬IsSquare δ) (hr:r^2=ι δ) : r≠0:=by
  intro h
  exact nontrivial_root hd hr 0 ((map_zero ι).trans h.symm)

omit [CharZero L] in
theorem conjugate (hd:¬IsSquare δ) (hr:r^2=ι δ) : ∃g:L≃ₐ[K]L,g r= -r:=by
  have : Module.Finite K L:=Module.finite_of_finrank_eq_succ
    (n:=1) (Algebra.IsQuadraticExtension.finrank_eq_two K L)
  have hn:r∉(⊥:IntermediateField K L):=by
    rintro ⟨c,hc⟩
    exact nontrivial_root hd hr c hc
  rw [InfiniteGalois.mem_bot_iff_fixed,not_forall] at hn
  obtain ⟨g,hg⟩:=hn
  have he:(g r)^2=r^2:=by rw [←map_pow,hr,g.commutes]
  exact ⟨g,(sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left hg⟩

theorem agree (hd:¬IsSquare δ) (hr:r^2=ι δ) {y z:View F L}
    (he:lower K y=lower K z) (h:y r=z r) : y=z:=by
  have hl (a:K) : y (ι a)=z (ι a):=DFunLike.congr_fun he _
  apply AlgHom.ext
  intro a
  obtain ⟨b,c,rfl⟩:=coordinates hd hr a
  simp only [Algebra.smul_def,map_add,map_mul,hl,h]

theorem second (hd:¬IsSquare δ) (hr:r^2=ι δ) (y:View F L) :
    ∃z:View F L,lower K z=lower K y ∧ z r= -y r:=by
  obtain ⟨g,hg⟩:=conjugate hd hr
  exact ⟨y.comp g.toAlgHom.toRingHom.toRatAlgHom,AlgHom.ext fun a=>congrArg y (g.commutes a),
    (congrArg y hg).trans (map_neg y r)⟩

omit [Algebra.IsQuadraticExtension K L] in
theorem split_iff (hr:r^2=ι δ) {x:View F K} {y:View F L} (he:lower K y=x) :
    IsSquare (ingress x δ) ↔ y r∈hull x:=by
  have h:(y r)^2=x δ:=by rw [←map_pow,hr,←he];rfl
  rw [isSquare_iff_exists_sq]
  constructor
  · rintro ⟨t,ht⟩
    have hc:(y r)^2=(t:Ω F)^2:=h.trans ((congrArg (hull x).val ht).trans (map_pow _ t 2))
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc with he|he
    · rw [he];exact t.property
    rw [he];exact neg_mem t.property
  intro hy
  exact ⟨⟨y r,hy⟩,(hull x).val.injective (by rw [map_pow];exact h.symm)⟩

theorem same_pair (hd:¬IsSquare δ) (hr:r^2=ι δ) {x:View F K} {y z:View F L}
    (hy:lower K y=x) (hz:lower K z=x) (he:z r= -y r) :
    spot y=spot z ↔ ¬IsSquare (ingress x δ):=by
  rw [split_iff hr hy]
  constructor
  · intro h hm
    obtain ⟨g,hg⟩:=same.mp h
    have hm':g∈(hull x).fixingSubgroup:=stab.mpr fun a=>by
      exact (congrArg g (DFunLike.congr_fun hy a).symm).trans
        ((hg (ι a)).trans (DFunLike.congr_fun hz a))
    have eq: y r= -y r:=((IntermediateField.mem_fixingSubgroup_iff _ _).mp hm' _ hm).symm.trans
      ((hg r).trans he)
    have hf:y r=0:=by linear_combination (norm:=ring) eq / 2
    exact nonzero hd hr (y.injective (hf.trans y.map_zero.symm))
  intro h
  have hn:y r∉IntermediateField.fixedField (hull x).fixingSubgroup:=by
    rw [InfiniteGalois.fixedField_fixingSubgroup];exact h
  rw [IntermediateField.mem_fixedField_iff] at hn
  push Not at hn
  obtain ⟨g,hg,hne⟩:=hn
  have ht:lower K (turn g y)=x:=by
    apply AlgHom.ext
    intro a
    exact (congrArg g (DFunLike.congr_fun hy a)).trans (stab.mp hg _)
  have ha:(g (y r))^2=(y r)^2:=by
    rw [←map_pow,←map_pow,hr,←lower_apply,hy,stab.mp hg]
  have hc:turn g y=z:=agree hd hr (ht.trans hz.symm)
    (((sq_eq_sq_iff_eq_or_eq_neg.mp ha).resolve_left hne).trans he.symm)
  exact same.mpr ⟨g,fun a=>DFunLike.congr_fun hc _⟩

end ReciprocalSums.EllipticCurves.Tower.Binary.Fibre
