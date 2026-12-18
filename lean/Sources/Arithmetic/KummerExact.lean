import AstraHOne
import AstraSelmer

/-!
# The Kummer exact sequence through H¹(k,E)[2]

The sign characters classify every continuous two-torsion valued
cocycle.  For a class killed by two, subtract the coboundary of a
geometric half of the witness to obtain such a cocycle.
-/
noncomputable section
namespace AstraSelmer
open DotsCover DotsCurve Filter
open scoped Classical Topology
variable {k : Type} [Field k] [CharZero k] {m : k} (hm : m≠0) (hl : m≠1)

omit [CharZero k] in
private theorem char_eventually (χ : Quad k) : ∀ᶠ σ : Γ k in 𝓝 1, χ σ=1 := by
  have h : Tendsto χ (𝓝 1) (𝓝 1) := by
    have hc : Continuous χ := χ.continuous
    simpa only [ContinuousAt,map_one] using hc.continuousAt (x:=1)
  exact h.eventually ((isOpen_discrete ({1} : Set ℤˣ)).mem_nhds (by rfl : (1:ℤˣ) ∈ ({1} : Set ℤˣ)))

def signZ (z : Quad k × Quad k) : ZOne m :=
  ⟨fun σ => geomTor hm hl (z.1 σ) (z.2 σ),by
    constructor
    · intro σ τ
      dsimp only
      rw [geomTor_fixed,add_comm,map_mul,map_mul]
      exact torsion_mul _ _ _ _ _ _
    filter_upwards [char_eventually z.1,char_eventually z.2] with σ h1 h2
    rw [h1,h2,geomTor,tor11]⟩

theorem signZ_apply (z : Quad k × Quad k) (σ : Γ k) :
    (signZ hm hl z).val σ = geomTor hm hl (z.1 σ) (z.2 σ) := rfl

theorem signZ_mul (z w : Quad k × Quad k) :
    signZ hm hl (z*w) = signZ hm hl z + signZ hm hl w := by
  apply Subtype.ext
  funext σ
  exact torsion_mul (emb_zero hm) (emb_one hl) (z.1 σ) (z.2 σ) (w.1 σ) (w.2 σ)

theorem signZ_two (z : Quad k × Quad k) : signZ hm hl z + signZ hm hl z = 0 := by
  apply Subtype.ext
  funext σ
  exact geomTor_double hm hl (z.1 σ) (z.2 σ)

theorem signZ_injective : Function.Injective (signZ hm hl) := by
  intro z w h
  have he (σ : Γ k) : z.1 σ = w.1 σ ∧ z.2 σ = w.2 σ :=
    torsion_injective (emb_zero hm) (emb_one hl)
      (congrFun (congrArg Subtype.val h) σ)
  exact Prod.ext (ContinuousMonoidHom.ext fun σ => (he σ).1)
    (ContinuousMonoidHom.ext fun σ => (he σ).2)

theorem signZ_recover (f : ZOne m) (h : f+f=0) :
    ∃ z : Quad k × Quad k, signZ hm hl z=f := by
  have ex (σ : Γ k) : ∃ w : ℤˣ × ℤˣ, geomTor hm hl w.1 w.2 = f.val σ := by
    have ht : f.val σ + f.val σ = 0 := congrFun (congrArg Subtype.val h) σ
    obtain ⟨u,v,he⟩ := torsion_surjective (emb_zero hm) (emb_one hl) _ ht
    exact ⟨(u,v),he⟩
  choose z hz using ex
  have hi {x y : ℤˣ × ℤˣ} (he : geomTor hm hl x.1 x.2 = geomTor hm hl y.1 y.2) :
      x=y := Prod.ext (torsion_injective (emb_zero hm) (emb_one hl) he).1
        (torsion_injective (emb_zero hm) (emb_one hl) he).2
  have h0 (σ : Γ k) (hσ : f.val σ = 0) : z σ = 1 :=
    hi ((hz σ).trans (hσ.trans (tor11 _ _).symm))
  have h1 : z 1=1 := h0 1 (mem_of_mem_nhds (continuous_near_one f))
  let F : Γ k →* ℤˣ × ℤˣ := {
    toFun := z
    map_one' := h1
    map_mul' := by
      intro σ τ
      apply hi
      rw [hz,cocycle,←hz τ,←hz σ,geomTor_fixed,add_comm]
      exact (torsion_mul (emb_zero hm) (emb_one hl)
        (z σ).1 (z σ).2 (z τ).1 (z τ).2).symm }
  have hc : Continuous F := by
    apply continuous_of_continuousAt_one F
    rw [ContinuousAt,map_one]
    apply Filter.Tendsto.congr' _ (tendsto_const_nhds (x:=(1:ℤˣ × ℤˣ)))
    filter_upwards [continuous_near_one f] with σ hσ
    exact (h0 σ hσ).symm
  let χ : Quad k := ⟨(MonoidHom.fst ℤˣ ℤˣ).comp F,continuous_fst.comp hc⟩
  let ψ : Quad k := ⟨(MonoidHom.snd ℤˣ ℤˣ).comp F,continuous_snd.comp hc⟩
  exact ⟨(χ,ψ),Subtype.ext (funext hz)⟩

def kummerToH : Additive (Quad k × Quad k) →+ HOne m where
  toFun z := cl m (signZ hm hl z.toMul)
  map_zero' := by
    have h0 : signZ hm hl (1:Quad k × Quad k) = 0 := by
      apply Subtype.ext
      funext σ
      exact tor11 (emb_zero hm) (emb_one hl)
    exact (congrArg (cl m) h0).trans (map_zero _)
  map_add' z w := (congrArg (cl m) (signZ_mul hm hl z.toMul w.toMul)).trans (map_add _ _ _)

theorem kummerToH_apply (z : Quad k × Quad k) :
    kummerToH hm hl (Additive.ofMul z) = cl m (signZ hm hl z) := rfl

theorem kummerToH_zero_iff (z : Quad k × Quad k) :
    kummerToH hm hl (Additive.ofMul z) = 0 ↔ z ∈ trivialSub hm hl := by
  rw [kummerToH_apply,cl_zero_iff,trivialSub_iff,Trivial]
  exact exists_congr fun P => forall_congr' fun σ => by
    rw [signZ_apply,sub_eq_iff_eq_add,add_comm]

theorem kummerToH_two (z : Quad k × Quad k) :
    kummerToH hm hl (Additive.ofMul z) + kummerToH hm hl (Additive.ofMul z) = 0 := by
  rw [kummerToH_apply,←map_add,signZ_two,map_zero]

theorem recover_two_class (x : HOne m) (h : x+x=0) :
    ∃ z : Quad k × Quad k, kummerToH hm hl (Additive.ofMul z)=x := by
  obtain ⟨f,rfl⟩ := cl_surjective x
  rw [←map_add] at h
  obtain ⟨P,hP⟩ := (cl_zero_iff _).mp h
  have hP' : boundary m P = f+f := Subtype.ext (funext hP)
  obtain ⟨R,hR⟩ := geometric_half hm hl P
  have htwo : f-boundary m R + (f-boundary m R) = 0 := by
    rw [sub_add_sub_comm,←map_add,hR,hP',sub_self]
  obtain ⟨z,hz⟩ := signZ_recover hm hl _ htwo
  exact ⟨z,by rw [kummerToH_apply,hz,map_sub,cl_boundary,sub_zero]⟩

end AstraSelmer
#print axioms AstraSelmer.signZ_recover
#print axioms AstraSelmer.kummerToH_zero_iff
#print axioms AstraSelmer.recover_two_class
