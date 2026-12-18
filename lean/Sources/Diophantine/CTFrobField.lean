import DotsCTFrobBall
import DotsCTFrobOrbit

/-!
# A genuine unramified lift at two

No Frobenius axiom: compactness gives one element of the absolute
Galois group simultaneously squaring *every* odd root. On the
subfield fixed by their common kernel its precision is a full mod 2.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace DotsCT.LocalTwo.Unram
open DotsCurve DotsCurve.Center.Receiver
open AstraSelmer Filter
open scoped Classical Topology
local notation "C" => ℂ_[2]
local notation "A" => PadicAlgCl 2
local notation "G" => Γ ℚ_[2]

def cyclo (k:ℕ) (g:G) : Prop :=
  ∀ (n:ℕ),Odd n→∀ζ:A,ζ^n=1 → g ζ=ζ^k

def inertia : Subgroup G where
  carrier := { g | ∀(n:ℕ),Odd n→∀ζ:A,ζ^n=1 → g ζ=ζ }
  one_mem' _ _ _ _ := rfl
  mul_mem' {g h} hg hh n hn ζ hζ := by
    rw [AlgEquiv.mul_apply,hh n hn ζ hζ,hg n hn ζ hζ]
  inv_mem' {g} hg n hn ζ hζ := g.symm_apply_eq.mpr (hg n hn ζ hζ).symm

def L : IntermediateField ℚ_[2] A := IntermediateField.fixedField inertia

theorem in_L {x:A} : x∈L ↔ ∀g∈inertia,g x=x :=
  IntermediateField.mem_fixedField_iff _ _

theorem normal_odd (g:G) {h:G} (hh:h∈inertia) : g⁻¹*h*g ∈inertia := by
  intro n hn ζ hζ
  have ht:(g ζ)^n=1 := by rw [←map_pow,hζ,map_one]
  rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,hh n hn _ ht]
  exact g.symm_apply_apply _

theorem stable (g:G) {x:A} (hx:x∈L) : g x∈L := by
  rw [in_L]
  intro h hh
  have he := in_L.mp hx _ (normal_odd g hh)
  have he' := congrArg g he
  rw [←AlgEquiv.mul_apply,←mul_assoc,mul_inv_cancel_left,AlgEquiv.mul_apply] at he'
  exact he'

theorem const_germ (σ:G) (x:A) : ∀ᶠ τ in 𝓝 σ, τ x=σ x := by
  have hs : ∀ᶠ τ in 𝓝 σ, (σ⁻¹*τ) ∈ MulAction.stabilizer G x := by
    have h := (stabilizer_isOpen_of_isIntegral (K:=ℚ_[2]) x).mem_nhds
      (show σ⁻¹*σ ∈ MulAction.stabilizer G x by rw [inv_mul_cancel];exact Subgroup.one_mem _)
    exact (continuous_const.mul continuous_id).continuousAt (x:=σ) h
  filter_upwards [hs] with τ hτ
  have hh : (σ⁻¹*τ) x=x := hτ
  simpa only [←AlgEquiv.mul_apply,mul_inv_cancel_left] using congrArg σ hh

theorem pin_odd {S:Set G} (hc:IsCompact S) (k:ℕ)
    (h:∀g∈S,¬ cyclo k g) :
    ∃n:ℕ,Odd n ∧ ∀g∈S,∃ζ:A,ζ^n=1 ∧ g ζ≠ζ^k := by
  let I:={n:ℕ//Odd n}
  let U:I→Set G:=fun n=>{g|∃ζ:A,ζ^n.val=1 ∧ g ζ≠ζ^k}
  have : Nonempty I := ⟨⟨1,odd_one⟩⟩
  suffices ∃i:I,S⊆U i by
    obtain ⟨i,hi⟩:=this
    exact ⟨i.val,i.property,fun _ hg=>hi hg⟩
  apply hc.elim_directed_cover
  · intro i
    apply isOpen_iff_mem_nhds.mpr
    rintro g ⟨ζ,hζ,hg⟩
    filter_upwards [const_germ g ζ] with τ hτ
    exact ⟨ζ,hζ,fun he=>hg (hτ.symm.trans he)⟩
  · intro g hg
    by_contra he
    apply h g hg
    intro n hn ζ hζ
    by_contra hne
    exact he (Set.mem_iUnion.mpr ⟨⟨n,hn⟩,ζ,hζ,hne⟩)
  intro i j
  refine ⟨⟨i.val*j.val,i.property.mul j.property⟩,?_,?_⟩
  · rintro g ⟨ζ,hζ,hg⟩
    exact ⟨ζ,by rw [pow_mul,hζ,one_pow],hg⟩
  rintro g ⟨ζ,hζ,hg⟩
  exact ⟨ζ,by change ζ^(i.val*j.val)=1;rw [mul_comm,pow_mul,hζ,one_pow],hg⟩

theorem arithmetic_frob : ∃σ:G, cyclo 2 σ := by
  by_contra h
  obtain ⟨n,hn,hh⟩:=pin_odd isCompact_univ 2 (fun g _ hg=>h ⟨g,hg⟩)
  obtain ⟨g,hg⟩:=finite_frob hn
  obtain ⟨ζ,hζ,hg'⟩:=hh g (Set.mem_univ _)
  exact hg' (hg _ hζ)

theorem stabilizes {x:A} (hx:x∈L) :
    ∃n:ℕ,Odd n ∧ ∃ζ:A,IsPrimitiveRoot ζ n ∧ ∀g:G,g ζ=ζ → g x=x := by
  have hs : IsClosed {g:G|g x≠x} :=
    (stabilizer_isOpen_of_isIntegral (K:=ℚ_[2]) x).isClosed_compl
  obtain ⟨n,hn,hh⟩:=pin_odd hs.isCompact 1 (by
    intro g hg h
    have hneq:g x≠x:=hg
    apply hneq
    apply in_L.mp hx g
    intro n hn ζ hζ
    exact (h n hn ζ hζ).trans (pow_one _))
  have h0:n≠0:=by obtain ⟨i,hi⟩:=hn;omega
  have : NeZero n:=⟨h0⟩
  obtain ⟨ζ,hζ⟩:=HasEnoughRootsOfUnity.exists_isPrimitiveRoot A n
  refine ⟨n,hn,ζ,hζ,?_⟩
  intro g hg
  by_contra he
  obtain ⟨u,hu,hg'⟩:=hh g he
  obtain ⟨j,_,rfl⟩:=hζ.eq_pow_of_pow_eq_one hu
  exact hg' (by rw [map_pow,hg,pow_one])

def toC : L →+* C := evaluate2.comp L.val.toRingHom

def run (g:G) : L →+* L where
  toFun x := ⟨g x.val,stable g x.property⟩
  map_zero' := Subtype.ext (map_zero g)
  map_one' := Subtype.ext (map_one g)
  map_mul' _ _ := Subtype.ext (map_mul g _ _)
  map_add' _ _ := Subtype.ext (map_add g _ _)

theorem real_lift {g:G} (hg:cyclo 2 g) : Lift toC (run g) := by
  refine ⟨fun x=>gal_norm g x.val,?_⟩
  intro x hx
  obtain ⟨n,hn,ζ,hζ,h⟩:=stabilizes x.property
  obtain ⟨R⟩:=row hn hζ h
  have H:=R.square_pair hn hζ.pow_eq_one hx
  rw [←hg n hn ζ hζ.pow_eq_one,R.shift] at H
  exact H.close

/-- Transport the instance used by the universal field statement to
the decidable equality inherited from an intermediate field. -/
theorem uniform_dec {F:Type*} [Field F] [df:DecidableEq F]
    {K:ℕ} {ε d:ℚ} (s:Sample K ε d) {κ:F→+*C} {f:F→+*F}
    (hf:Lift κ f) {m₀:F} (hd:κ m₀=(d:C)) (he:f m₀=m₀) (P:Points m₀) :
    let φ:=pointHom f he
    Tube.ball (1/2) (pointHom κ hd ((4:ℕ) • (P+P+φ P+φ (φ P)))) := by
  have h : df = Classical.typeDecidableEq F := Subsingleton.elim _ _
  subst df
  exact uniform s hf hd he P

theorem actual {K:ℕ} {ε m:ℚ} (s:Sample K ε m) :
    ∃g:G,cyclo 2 g ∧ Lift toC (run g) ∧
      ∀ P:Points (m:L),
        let φ:=pointHom (run g) (map_ratCast (run g) m)
        Tube.ball (1/2) (pointHom toC (map_ratCast toC m)
          ((4:ℕ) • (P+P+φ P+φ (φ P)))) := by
  obtain ⟨g,hg⟩:=arithmetic_frob
  refine ⟨g,hg,real_lift hg,?_⟩
  intro P
  exact uniform_dec s (real_lift hg) (map_ratCast toC m) (map_ratCast (run g) m) P

end DotsCT.LocalTwo.Unram
#print axioms DotsCT.LocalTwo.Unram.stable
#print axioms DotsCT.LocalTwo.Unram.pin_odd
#print axioms DotsCT.LocalTwo.Unram.arithmetic_frob
#print axioms DotsCT.LocalTwo.Unram.stabilizes
#print axioms DotsCT.LocalTwo.Unram.real_lift
#print axioms DotsCT.LocalTwo.Unram.uniform_dec
#print axioms DotsCT.LocalTwo.Unram.actual
end