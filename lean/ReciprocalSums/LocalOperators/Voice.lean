import ReciprocalSums.DescentCohomology.CTScalar
import ReciprocalSums.LocalOperators.Placed
import ReciprocalSums.LocalOperators.Core

/-! Matching the strict quadratic count to the same
binary transfer complex, and erasing the chosen dyadic splitting
without reintroducing any forbidden odd inertia. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Repair
open ReciprocalSums.RayClassGroups ReciprocalSums.Frobenius ReciprocalSums.OnePlace NumberField IsDedekindDomain Ideal IntermediateField
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Arithmetic.Scalar ReciprocalSums.TameSymbols Filter ReciprocalSums.DescentCohomology.Support
open ReciprocalSums.ResidualRepresentations ReciprocalSums.DescentCohomology.Wires ReciprocalSums.DescentCohomology.Block ReciprocalSums.DescentCohomology.First
open ReciprocalSums.DescentCohomology.Tame (speaker)
open Multiplicative
open scoped Pointwise Classical Topology

variable {L:Type} [Field L] {K : IntermediateField ℚ AA}
  {ρ : Γ K →* K.fixingSubgroup} {r:ℕ} {F : K →+* ℚ_[2]} {S : Finset ℕ}

def heard (φ:Quad L) (g:Γ L) : ZMod 2 := (speaker.symm (φ g)).toAdd
theorem heard_one (φ:Quad L) {g:Γ L} (h:φ g=1) : heard φ g=0 := by
  rw [heard,h,map_one];rfl
theorem heard_mul (φ:Quad L) (g h:Γ L) : heard φ (g*h)=heard φ g+heard φ h := by
  unfold heard
  rw [map_mul,map_mul];rfl
theorem heard_near (φ:Quad L) : Loc (heard φ) := by
  intro g
  have hg:∀ᶠ h in 𝓝 g,φ h=φ g:=φ.continuous.continuousAt.eventually
    ((isOpen_discrete ({φ g}:Set ℤˣ)).eventually_mem (Set.mem_singleton _))
  filter_upwards [hg] with h hh
  exact congrArg (fun v=> (speaker.symm v).toAdd) hh

def speak (b:Γ L→ZMod 2) (hb:Loc b) (hm:∀g h,b (g*h)=b g+b h) : Quad L where
  toFun g:=speaker (ofAdd (b g))
  map_one':=by
    have he:=hm 1 1
    rw [one_mul] at he
    have h:b 1=0:=add_left_cancel (he.symm.trans (add_zero _).symm)
    rw [h,ofAdd_zero,map_one]
  map_mul' g h:=by rw [hm,ofAdd_add,map_mul]
  continuous_toFun:=by
    apply continuous_iff_continuousAt.mpr
    intro g
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [hb g] with h hh
    exact congrArg (fun t=>speaker (ofAdd t)) hh

theorem speak_zero {b:Γ L→ZMod 2} {hb:Loc b} {hm:∀g h,b (g*h)=b g+b h}
    {g:Γ L} (h:b g=0) : speak b hb hm g=1:=by
  change speaker (ofAdd (b g))=1
  rw [h,ofAdd_zero,map_one]

theorem plain_law {b:Γ L→ZMod 2} (he:delta (binary L) b=0) (g h:Γ L) :
    b (g*h)=b g+b h := by
  exact (sub_eq_zero.mp (show b g+b h-b (g*h)=0 from congrFun (congrFun he g) h)).symm

theorem on_odd [CharZero L] {b:Γ L→ZMod 2} (hb:Loc b) (he:∀g h,b (g*h)=b g+b h)
    {g:Γ L} (hg:g∈TopOdd (Γ L)) : b g=0 := by
  have h:=he 1 1
  rw [one_mul] at h
  exact odd_split hb (add_left_cancel (h.symm.trans (add_zero _).symm))
    (fun x _=>he x) hg

theorem same_base (ρ:Γ K→*K.fixingSubgroup) (r:ℕ) (S:Finset ℕ) (F:K→+*ℚ_[2]) :
    Nonempty (ScalarKer ρ r S F ≃ Block.First (placed (outside ρ r S) F) (binary K)) := by
  refine ⟨{ toFun:=fun φ=>⟨heard φ.val,?_,?_⟩
            invFun:=fun b=>⟨speak b.val b.property.1.near (plain_law b.property.2),?_,?_⟩
            left_inv:=?_
            right_inv:=?_ }⟩
  · refine ⟨heard_near φ.val,?_,?_⟩
    · rintro _ ⟨s,rfl⟩
      exact heard_one _ (φ.property.2 s)
    intro g hg h
    have he:heard φ.val g=0:=by
      rcases hg with hh|hh
      · exact heard_one _ (φ.property.1 g hh)
      exact on_odd (heard_near _) (heard_mul _) hh
    rw [heard_mul,heard_mul,he,zero_add,add_zero]
    exact ⟨rfl,rfl⟩
  · funext g h
    change heard φ.val g+heard φ.val h-heard φ.val (g*h)=0
    rw [heard_mul,sub_self]
  · intro g hg
    apply speak_zero
    have hx:=b.property.1.coset g (Or.inl hg) 1
    have ht:=b.property.1.strict 1 (Subgroup.one_mem _)
    simpa only [mul_one,ht] using hx.1
  · intro s
    exact speak_zero (b.property.1.strict _ ⟨s,rfl⟩)
  · intro φ
    apply Subtype.ext
    apply ContinuousMonoidHom.ext
    intro g
    change speaker (speaker.symm (φ.val g))=φ.val g
    exact speaker.apply_symm_apply _
  intro b
  apply Subtype.ext
  funext g
  exact congrArg Multiplicative.toAdd (speaker.symm_apply_apply (ofAdd (b.val g)))

def FreeOn (I:Set (Γ K)) (c:Γ K→Γ K→ZMod 2) : Prop :=
  ∃ b:Γ K→ZMod 2, Loc b ∧ (∀ g∈I,b g=0) ∧ delta (binary K) b=c

theorem erase_local {c:Γ K→Γ K→ZMod 2}
    (hc:Two (placed (outside ρ r S) F) (binary K) c)
    (ho:∀η:Quad ℚ_[2],∃φ:Quad K,(∀g∈outside ρ r S,φ g=1) ∧ ∀s,φ (resGal F s)=η s)
    (h:FreeOn (outside ρ r S) c) :
    Trivial (placed (outside ρ r S) F) (binary K) c := by
  obtain ⟨b,hb,hi,rfl⟩:=h
  let v:Γ ℚ_[2]→ZMod 2:=b ∘ resGal F
  have hv:Loc v:=hb.pre (resGal F).continuous
  have hm:∀s t,v (s*t)=v s+v t:=by
    intro s t
    unfold v
    simp only [Function.comp_apply,map_mul]
    exact (sub_eq_zero.mp
      (show b (resGal F s)+b (resGal F t)-b ((resGal F s)*(resGal F t))=0 from
        hc.strict _ ⟨s,rfl⟩ _ ⟨t,rfl⟩)).symm
  obtain ⟨φ,hφ,hφ'⟩:=ho (speak v hv hm)
  let w:=b-heard φ
  have hw:Loc w:=by
    intro g
    filter_upwards [hb g,heard_near φ g] with h hh he
    exact congrArg₂ (·-·) hh he
  have eqw:delta (binary K) w=delta (binary K) b:=by
    funext x y
    change (b x-heard φ x)+(b y-heard φ y)-(b (x*y)-heard φ (x*y))=b x+b y-b (x*y)
    rw [heard_mul];abel
  have law' (x:Γ K) (hx:x∈(placed (outside ρ r S) F).outside) (y:Γ K) :
      w (x*y)=w x+w y ∧ w (y*x)=w y+w x:=by
    have e:=hc.inert x hx y
    rw [←eqw] at e
    exact ⟨(sub_eq_zero.mp e.1).symm,(sub_eq_zero.mp e.2).symm⟩
  have hstrict : ∀ x∈(placed (outside ρ r S) F).strict,w x=0:=by
    rintro _ ⟨s,rfl⟩
    apply sub_eq_zero.mpr
    change v s=(speaker.symm (φ (resGal F s))).toAdd
    rw [hφ']
    change v s=(speaker.symm (speaker (ofAdd (v s)))).toAdd
    rw [MulEquiv.symm_apply_apply];rfl
  refine ⟨w,⟨hw,hstrict,?_⟩,eqw⟩
  intro x hx y
  have he:w x=0:=by
    rcases hx with hh|hh
    · exact sub_eq_zero.mpr ((hi x hh).trans (heard_one φ (hφ x hh)).symm)
    exact odd_split hw (hstrict 1 (Subgroup.one_mem _))
      (fun i hi j=>(law' i (Or.inr hi) j).1) hh
  simpa only [he,zero_add,add_zero] using law' x hx y

end ReciprocalSums.DescentCohomology.Repair
end
