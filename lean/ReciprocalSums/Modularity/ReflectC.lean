import ReciprocalSums.LocalConditions.Against
import ReciprocalSums.HeckeOperators.OddTwin

/-! Reorient an actual descended table, including its division points,
the abelian corrections, and all odd-place inertia relations. The same
clock is retained by reversing the address and the group action together. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid.ReturnRow
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Derivative
open ReciprocalSums.TateModule ReciprocalSums.EllipticCurves.TateImage Filter ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.OnePlace
open scoped Classical Topology
variable {I:Type} [AddCommGroup I] {χ:Quad ℚ} {m:ℚ} {e:ℕ} {b:GI→I}
  {P Q:I→Geom m} {z:GI→I→Geom m} {γ:GI}

def turn (χ:Quad ℚ) (γ:GI):cutGroup χ→*cutGroup χ where
  toFun g:=⟨γ*g.val*γ⁻¹,by
    change χ (γ*g.val*γ⁻¹)=1
    rw [map_mul,map_mul,map_inv,show χ g.val=1 from g.property,mul_one,mul_inv_cancel]⟩
  map_one':=Subtype.ext (by change γ*1*γ⁻¹=1;group)
  map_mul' g f:=Subtype.ext (by
    change γ*(g.val*f.val)*γ⁻¹=(γ*g.val*γ⁻¹)*(γ*f.val*γ⁻¹)
    group)

lemma turn_near (χ:Quad ℚ) (γ:GI):Continuous (turn χ γ) := by
  exact Continuous.subtype_mk (show Continuous (fun g:cutGroup χ=>γ*g.val*γ⁻¹) by fun_prop) _

lemma abelian_turn (γ:GI) {x:Geom m} (h:AbelianAt χ x) :
    AbelianAt χ (actHom m γ⁻¹ x) := by
  let U:=commutator (cutGroup χ)
  have he:U.map (turn χ γ) ≤ U:=by
    unfold U
    rw [map_commutator_eq]
    exact Subgroup.commutator_mono le_top le_top
  have hC:U.topologicalClosure ≤ U.topologicalClosure.comap (turn χ γ) :=
    U.topologicalClosure_minimal
      (Subgroup.map_le_iff_le_comap.mp (he.trans U.le_topologicalClosure))
      (U.isClosed_topologicalClosure.preimage (turn_near χ γ))
  intro g hg
  have h':=h (turn χ γ g) (hC hg)
  change act m (γ*g.val*γ⁻¹) x=x at h'
  change act m g.val (act m γ⁻¹ x)=act m γ⁻¹ x
  rw [←act_mul,show g.val*γ⁻¹=γ⁻¹*(γ*g.val*γ⁻¹) by group,act_mul,h']

lemma back_forth (γ:GI) (x:Geom m) : actHom m γ⁻¹ (actHom m γ x)=x:=by
  change act m γ⁻¹ (act m γ x)=x
  rw [←act_mul,inv_mul_cancel,act_one]

lemma forth_back (γ:GI) (x:Geom m) : actHom m γ (actHom m γ⁻¹ x)=x:=by
  change act m γ (act m γ⁻¹ x)=x
  rw [←act_mul,mul_inv_cancel,act_one]

lemma reflect_move (γ:GI) (g:GI) (x:Geom m):
    actHom m γ⁻¹ (act m (γ*g*γ⁻¹) x)=act m g (actHom m γ⁻¹ x):=by
  change act m γ⁻¹ (act m (γ*g*γ⁻¹) x)=act m g (act m γ⁻¹ x)
  rw [←act_mul,←act_mul,show γ⁻¹*(γ*g*γ⁻¹)=g*γ⁻¹ by group]

lemma turn_move (γ:GI) (g:cutGroup χ) (x:Geom m):
    actHom m γ⁻¹ (move m (turn χ γ g) x)=move m g (actHom m γ⁻¹ x):=
  reflect_move γ g.val x

def point (γ:GI) (P:I→Geom m) (j:I):Geom m := actHom m γ⁻¹ (P (-j))
def row (γ:GI) (z:GI→I→Geom m) (g:GI):I→Geom m := point γ (z (γ*g*γ⁻¹))

lemma turn_index (hanti:Reflects χ b) (hγ:γ∉cutGroup χ) (g:cutGroup χ) (j:I) :
    -j+b (turn χ γ g).val = -(j+b g.val) := by
  change -j+b (γ*g.val*γ⁻¹)=_
  rw [hanti γ hγ _ g.property,neg_add]

lemma threaded (h:Thread (cutGroup χ) b e z) (hanti:Reflects χ b)
    (hγ:γ∉cutGroup χ) : Thread (cutGroup χ) b e (row γ z) := by
  refine ⟨fun g hg j=>?_,fun j g=>?_,fun g hg f hf j=>?_⟩
  · have ht:=h.apt _ (turn χ γ ⟨g,hg⟩).property (-j)
    exact (map_nsmul (actHom m γ⁻¹) _ _).symm.trans
      ((congrArg (actHom m γ⁻¹) ht).trans (map_zero _))
  · have hp:Continuous (fun g:GI=>γ*g*γ⁻¹):=by fun_prop
    filter_upwards [(hp.tendsto g).eventually (h.near (-j) _)] with v hv
    exact congrArg (actHom m γ⁻¹) hv
  · have ht:=h.law _ (turn χ γ ⟨g,hg⟩).property _ (turn χ γ ⟨f,hf⟩).property (-j)
    change z ((γ*g*γ⁻¹)*(γ*f*γ⁻¹)) (-j) =
      act m (γ*g*γ⁻¹) (z (γ*f*γ⁻¹) (-j+b (γ*g*γ⁻¹))) + z (γ*g*γ⁻¹) (-j) at ht
    rw [show (γ*g*γ⁻¹)*(γ*f*γ⁻¹)=γ*(g*f)*γ⁻¹ by group,hanti _ hγ _ hg,←neg_add] at ht
    simpa only [row,point,map_add,reflect_move] using congrArg (actHom m γ⁻¹) ht

theorem descend (h:TwistedDescent χ b e P Q z) (hanti:Reflects χ b)
    (hγ:γ∉cutGroup χ) : TwistedDescent χ b e (point γ P) (point γ Q) (row γ z) := by
  refine ⟨threaded h.thread hanti hγ,fun j=>?_,fun j=>abelian_turn γ (h.abelian (-j)),?_,?_⟩
  · rw [point,point,←map_nsmul,h.division]
  · intro g j
    obtain ⟨A,ha,he⟩:=h.admits (turn χ γ g) (-j)
    refine ⟨actHom m γ⁻¹ A,abelian_turn γ ha,?_⟩
    rw [←map_nsmul,he,turn_index hanti hγ,map_sub,turn_move]
    rfl
  intro g j A ha he
  have ha':AbelianAt χ (actHom m γ A):=by
    simpa only [inv_inv] using abelian_turn γ⁻¹ ha
  have he':(2:ℕ)^e • (actHom m γ A)=
      move m (turn χ γ g) (P (-j+b (turn χ γ g).val))-P (-j):=by
    rw [turn_index hanti hγ,←map_nsmul,he,point,point,map_sub,forth_back]
    have hp:=congrArg (actHom m γ) (turn_move γ g (P (-(j+b g.val))))
    rw [forth_back] at hp
    rw [←hp]
  have hl:=congrArg (actHom m γ⁻¹) (h.formula (turn χ γ g) (-j) _ ha' he')
  rw [turn_index hanti hγ,map_nsmul,map_sub,map_sub,turn_move,back_forth] at hl
  exact hl

lemma inertia_turn {q:ℕ} [Fact q.Prime] (γ:GI) (g:cutGroup χ)
    (hg:AtInertia q g.val):AtInertia q (turn χ γ g).val := by
  exact ReciprocalSums.RayClassGroups.at_conj hg γ

theorem odd_fix {q:ℕ} [Fact q.Prime] (γ:GI)
    (h:∀g:cutGroup χ,AtInertia q g.val→∀j,∃n:ℕ,Odd n ∧ move m (g^n) (P j)=P j) :
    ∀g:cutGroup χ,AtInertia q g.val→∀j,∃n:ℕ,Odd n ∧ move m (g^n) (point γ P j)=point γ P j:=by
  intro g hg j
  obtain ⟨n,hn,he⟩:=h (turn χ γ g) (inertia_turn γ g hg) (-j)
  rw [←map_pow] at he
  exact ⟨n,hn,(turn_move γ (g^n) (P (-j))).symm.trans (congrArg (actHom m γ⁻¹) he)⟩

theorem fixed {q:ℕ} [Fact q.Prime] (γ:GI)
    (h:∀g:cutGroup χ,AtInertia q g.val→∀j,move m g (P j)=P j) :
    ∀g:cutGroup χ,AtInertia q g.val→∀j,move m g (point γ P j)=point γ P j:=by
  intro g hg j
  have he:=h (turn χ γ g) (inertia_turn γ g hg) (-j)
  exact (turn_move γ g (P (-j))).symm.trans (congrArg (actHom m γ⁻¹) he)


/-! The reverse row keeps the same power-of-two prefactor and can be
shifted by an arbitrary scalar of the lower algebra. -/
open ReciprocalSums.DescentCohomology.Weave
theorem reverse [Fintype I] {V:Type} [CommRing V] {C:ℕ} {Y:GI→V→+Geom m}
    (hanti:Reflects χ b) (hγ:γ∉cutGroup χ)
    (hy:OddDeck.Represents χ b e C z Y) (x:V) :
    OddDeck.Represents χ b e C (row γ z) (shiftBy x (against γ Y)) := by
  intro v
  obtain ⟨f,w,hw,h⟩:=hy (x*v)
  refine ⟨fun j=>f (-j),actHom m γ⁻¹ w,?_,?_⟩
  · rw [←map_nsmul,hw,map_zero]
  intro g hg h₀
  have hz:b (γ*g*γ⁻¹)=0:=by rw [hanti γ hγ g hg,h₀,neg_zero]
  change actHom m γ⁻¹ (Y (γ*g*γ⁻¹) (x*v))=_
  rw [h (γ*g*γ⁻¹) (turn χ γ ⟨g,hg⟩).property hz,map_sub,map_sum,map_sub,reflect_move]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg I) _ _ (fun j=>?_)
  simp only [row,point,Equiv.neg_apply,neg_neg,map_nsmul]

theorem return_at [Fintype I] {q:ℕ} [Fact q.Prime] {V:Type} [CommRing V] {C:ℕ} {Y:GI→V→+Geom m}
    (hanti:Reflects χ b) (hγ:γ∉cutGroup χ)
    (hz:TwistedDescent χ b e P Q z) (hf:OddDeck.Fixed χ q P)
    (hy:OddDeck.Represents χ b e C z Y) (x:V) :
    TwistedDescent χ b e (point γ P) (point γ Q) (row γ z) ∧
    OddDeck.Fixed χ q (point γ P) ∧
    OddDeck.Represents χ b e C (row γ z) (shiftBy x (against γ Y)) :=
  ⟨descend hz hanti hγ,odd_fix γ hf,reverse hanti hγ hy x⟩

end ReciprocalSums.DescentCohomology.Braid.ReturnRow
end
