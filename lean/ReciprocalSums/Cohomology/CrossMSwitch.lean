import ReciprocalSums.Cohomology.CrossMWidth2
import ReciprocalSums.PrincipalSeries.Switch
open ReciprocalSums.DescentCohomology.Shore (SoleFibre PrincipalClock dyadic_linear readAt LineRecord Killed)
open ReciprocalSums.CrossPrime.Triad.Braid (PricedAt)


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 960000
namespace ReciprocalSums.CrossPrime.Triad.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix IsLocalRing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.CrossPrime.Triad.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Braid ReciprocalSums.EllipticCurves.Tower ReciprocalSums.ResidualRepresentations
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.WeilPairing
open scoped Classical Topology
local notation "O" => ℤ_[2]
local notation "K" => ℚ_[2]
variable {χ:Quad ℚ} {I J R k:Type} [Fintype J] [CommRing R] [Algebra O R]
    {u:Ultrafilter I} {m₀ m₁:ℚ} {U:Axes (Geom m₀ m₁)}
    {lam0:(I→cutGroup χ)→R} {N:Set (I→cutGroup χ)}
    {f g:World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O} [Field k] [Algebra O k]
    {q:R →ₐ[O] k} {z y:(I→cutGroup χ)→ReciprocalSums.EllipticCurves.Evaluation.V k}

section
variable {X Y H:Type} [AddCommGroup X] [AddCommGroup Y] [Module O X] [Module O Y] [Module.IsTorsionFree O X] [Module.IsTorsionFree O Y]

theorem force_injection (T:X→ₗ[O]Y) (L:Submodule O X) [Module.Finite O L]
    (w:Fin (Module.finrank O L)→X) (hw:∀j,w j∈L)
    (hi:LinearIndependent O (fun j=>T (w j)))
    (x:X) (hx:x∈L) (hz:T x=0): x=0 := by
  by_contra hn
  let J:=Fin (Module.finrank O L)
  let v : Option J → L:=fun j=>j.elim ⟨x,hx⟩ (fun i=>⟨w i,hw i⟩)
  have hv:LinearIndependent O v := by
    rw [Fintype.linearIndependent_iff]
    intro a h
    rw [Fintype.sum_option] at h
    have h₁:=congrArg L.subtype h
    simp only [map_add,map_smul,map_sum,map_zero] at h₁
    change a none • x + ∑i:J, a (some i) • w i = 0 at h₁
    have h₂:=congrArg T h₁
    simp only [map_add,map_smul,map_sum,map_zero,hz,smul_zero,zero_add] at h₂
    have he:=Fintype.linearIndependent_iff.mp hi (fun i=>a (some i)) h₂
    simp only [he,zero_smul,Finset.sum_const_zero,add_zero] at h₁
    rintro (_|j)
    · exact (smul_eq_zero.mp h₁).resolve_right hn
    exact he j
  have hle:=hv.fintype_card_le_finrank
  simp only [J,Fintype.card_option,Fintype.card_fin] at hle
  omega

theorem occupy_image [Fintype H] (T:X→ₗ[O]Y) (L:Submodule O X) [Module.Finite O L]
    (w:H→X) (hw:∀j,w j∈L) (hi:LinearIndependent O (fun j=>T (w j))) :
    Fintype.card H ≤ Module.finrank O (L.map T) := by
  let v:H→L.map T:=fun j=>⟨_,Submodule.mem_map.mpr ⟨w j,hw j,rfl⟩⟩
  have hv:LinearIndependent O v := by
    rw [Fintype.linearIndependent_iff]
    intro a h
    apply Fintype.linearIndependent_iff.mp hi a
    have h₁:=congrArg (L.map T).subtype h
    simp only [map_sum,map_smul,map_zero] at h₁
    exact h₁
  exact hv.fintype_card_le_finrank
end
variable {C E D:Type} [CommRing C] [IsLocalRing C] [Fintype D]
    [CommMonoid E] [TopologicalSpace E] [T1Space E] {n p : ℕ} {τ : Γ ℚ}

theorem new_probe (M:Dial J R) (Y:Submodule O (World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O)) [Module.Finite O Y]
    (hd:Fintype.card J < Module.finrank O Y)
    (he:Y≤envelope U u lam0 N)
    (hs:Y ≤ staged χ R u)
    {w₀:World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O} (hw₀:w₀∈Y)
    (ht:∀ c:R,translates (he hw₀) c ∈ Y)
    (hwn:w₀≠0)
    (d : RealBase m₀ m₁ U χ τ) (hα:m₀≠0) (hm:m₁≠0) (hl:m₀≠m₁)
    (hp : 0 < p) (hχ : Cuts (-(p:ℚ)) χ)
    (π : ArithmeticFiber n →+* ResidueField C)
    {θ : cutGroup χ →* E} (φ : (I → E) →* ResidueField C)
    (hc : Continuous θ) (ha : ∀ g, θ g*θ (reflect χ τ g)=1)
    {r : ℕ} (hr : r+2 ≤ n) (hζ : ∃ x, ReciprocalSums.EllipticCurves.TateImage.weight θ φ x = ζAt π ^ (2^r))
    (q : letI := (coeffTo π).toAlgebra; R →ₐ[O] ResidueField C)
    (hQ : letI := (coeffTo π).toAlgebra; SoleFibre q)
    (hψ : ∀ x, q (lam0 x) = ReciprocalSums.EllipticCurves.TateImage.weight θ φ x)
    {t:R} {a:ℕ} (hw:letI := (coeffTo π).toAlgebra; PrincipalClock q t a)
    (hz : ∃ x : I → cutGroup χ, x*x ∈ N ∧ lam0 (x*x) = -1) :
    ∀ ν : I → ℕ, Tendsto ν (u:Filter I) atTop → ∀ b : I → ℕ,
    ∃ (l : I → ℕ) (γ : I → Γ ℚ),
      (∀ i, Auxiliary U χ τ p (ν i) (b i) (l i) (γ i)) ∧
      (∀ i, ∀ x : Geom m₀ m₁, (2^(ν i):ℕ) • x=0 → G5.CTSk.act (stable m₀ m₁) (γ i ^ 2) x=x) ∧
      (Module.finrank O (LinearMap.range (translates (he hw₀))) <
        Module.finrank O (Y.map (readAt (atSquare χ γ)))) ∧
      (∀ c:R, readAt (atSquare χ γ) (translates (he hw₀) c)=0 → translates (he hw₀) c=0) := by
  let B:=Module.finBasis O Y
  let f:Fin (Module.finrank O Y)→World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O := fun i=>(B i).val
  have hY:∀i,f i∈Y:=fun i=>(B i).property
  have hi:LinearIndependent O f :=
    B.linearIndependent.map' Y.subtype (LinearMap.ker_eq_bot.mpr Y.subtype_injective)
  intro ν hν b
  obtain ⟨l,γ,h₁,h₂,W,hn,hw',hi'⟩:=growth_at M f (by rwa [Fintype.card_fin])
    (rational_free _ hi) (fun i=>he (hY i)) (fun i=>hs (hY i))
    (he hw₀) (hs hw₀) hwn d hα hm hl hp hχ π φ hc ha hr hζ q hQ hψ hw hz ν hν b
  let L:=translates (he hw₀)
  let T:=readAt (R:=R) (atSquare χ γ)
  letI : Module.Finite O R:=Module.Finite.of_basis M.b
  letI : Module.Finite O (LinearMap.range L):=
    Module.Finite.of_surjective L.rangeRestrict L.surjective_rangeRestrict
  have hW:∀i,W i∈Y:=by
    rintro (_|i)
    · exact (Submodule.span_le.mpr (Set.range_subset_iff.mpr hY)) hn
    obtain ⟨c,hc'⟩:=hw' i
    rw [hc']
    exact ht c
  have hli:=integer_independent hi'
  refine ⟨l,γ,h₁,h₂,?_,?_⟩
  · have hk:=occupy_image T Y W hW hli
    rw [Fintype.card_option,Fintype.card_fin] at hk
    exact hk
  · intro c h
    refine force_injection T (LinearMap.range L) (fun j=>W (some j)) ?_ ?_
      (L c) ⟨c,rfl⟩ h
    · intro i
      obtain ⟨b,hb⟩:=hw' i
      exact ⟨b,hb.symm⟩
    exact hli.comp some (fun _ _ h'=>Option.some.inj h')


end ReciprocalSums.CrossPrime.Triad.Shore
end


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 960000
namespace ReciprocalSums.CrossPrime.Triad.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix IsLocalRing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.CrossPrime.Triad.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Braid ReciprocalSums.EllipticCurves.Tower ReciprocalSums.ResidualRepresentations
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.WeilPairing
open scoped Classical Topology
local notation "O" => ℤ_[2]
local notation "K" => ℚ_[2]
variable {χ:Quad ℚ} {I J R k:Type} [Fintype J] [CommRing R] [Algebra O R]
    {u:Ultrafilter I} {m₀ m₁:ℚ} {U:Axes (Geom m₀ m₁)}
    {lam0:(I→cutGroup χ)→R} {N:Set (I→cutGroup χ)}
    {f g:World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O} [Field k] [Algebra O k]
    {q:R →ₐ[O] k} {z y:(I→cutGroup χ)→ReciprocalSums.EllipticCurves.Evaluation.V k}


section
variable {X A B:Type} [AddCommGroup X] [Module O X]
    [AddCommGroup A] [Module O A] [AddCommGroup B] [Module O B]

theorem debit_rank (Y:Submodule O X) [Module.Finite O Y] (G:X→ₗ[O]A) :
    Module.finrank O (Y.map G) + Module.finrank O (LinearMap.ker (G.domRestrict Y)) =
      Module.finrank O Y := by
  have h:=(LinearMap.ker (G.domRestrict Y)).finrank_quotient_add_finrank
  rwa [LinearEquiv.finrank_eq (G.domRestrict Y).quotKerEquivRange,LinearMap.range_domRestrict] at h

theorem keep_core (Y Z:Submodule O X) [Module.Finite O Y] [Module.Finite O Z]
    (G:X→ₗ[O]A) (J:X→ₗ[O]B)
    (h:Y ⊓ LinearMap.ker G ≤ Z ⊓ LinearMap.ker J) :
    Module.finrank O Y + Module.finrank O (Z.map J) ≤
        Module.finrank O Z + Module.finrank O (Y.map G) := by
  have keep (x:LinearMap.ker (G.domRestrict Y)) : x.val.val ∈ Z ⊓ LinearMap.ker J :=
    h ⟨x.val.property,x.property⟩
  let i : LinearMap.ker (G.domRestrict Y) →ₗ[O] LinearMap.ker (J.domRestrict Z) :=
    { toFun := fun x => ⟨⟨x.val.val,(keep x).1⟩,(keep x).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective i :=
    fun _ _ e=>Subtype.ext (Subtype.ext (congrArg (fun y=>y.val.val) e))
  have hle:=LinearMap.finrank_le_finrank_of_injective hi
  have hY:=debit_rank Y G
  have hZ:=debit_rank Z J
  omega

theorem transfer_excess (Y Z:Submodule O X) [Module.Finite O Y] [Module.Finite O Z]
    (G:X→ₗ[O]A) (J:X→ₗ[O]B)
    {k r s d:ℕ}
    (hin:2*(k*d)<Module.finrank O Y+r*d)
    (hu:r*d<Module.finrank O (Y.map G))
    (hcap:Module.finrank O (Y.map G) ≤ s*d)
    (hout:r*d≤Module.finrank O (Z.map J))
    (h:Y ⊓ LinearMap.ker G ≤ Z ⊓ LinearMap.ker J) :
    r<s ∧ 2*(k*d)<Module.finrank O Z+s*d := by
  have hlt:r<s:= lt_of_not_ge (fun hle=>hu.not_ge
    (hcap.trans (Nat.mul_le_mul_right d hle)))
  have hsub:=keep_core Y Z G J h
  exact ⟨hlt,by omega⟩
end

section
variable {D:Type} [Fintype D]

def whole {w:World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O} (hw:w ∈ envelope U u lam0 N)
    (d:D→World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O) : Submodule O (World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O) :=
  Submodule.span O (Set.range d) ⊔ LinearMap.range (translates hw)

theorem whole_le {w:World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O} (hw:w ∈ envelope U u lam0 N)
    (d:D→World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O) (X:Submodule O (World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O))
    (hd:∀i,d i∈X) (hx:∀a:R,translates hw a∈X) : whole hw d ≤ X := by
  refine sup_le (Submodule.span_le.mpr (Set.range_subset_iff.mpr hd)) ?_
  rintro _ ⟨a,rfl⟩
  exact hx a

theorem whole_finite (B:Module.Basis J O R)
    {w:World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O} (hw:w ∈ envelope U u lam0 N)
    (d:D→World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O) : Module.Finite O (whole hw d) := by
  letI : Module.Finite O R:=Module.Finite.of_basis B
  let L:=translates hw
  letI : Module.Finite O (LinearMap.range L):=
    Module.Finite.of_surjective L.rangeRestrict L.surjective_rangeRestrict
  letI : Module.Finite O (Submodule.span O (Set.range d)) :=
    Module.Finite.span_of_finite O (Set.finite_range d)
  unfold whole
  infer_instance

structure Band (U:Axes (Geom m₀ m₁)) (u:Ultrafilter I) (lam0:(I→cutGroup χ)→R)
    (N:Set (I→cutGroup χ)) (t:R) (r d:ℕ)
    (w:World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O) (Y:Submodule O (World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O)) : Prop where
  finite : Module.Finite O Y
  inside : Y≤envelope U u lam0 N
  stagedAt : Y ≤ staged χ R u
  killed : Y≤Killed χ I (t^r)
  line : w∈Y
  nonzero : w≠0
  orbit : ∀ c:R,translates (inside line) c∈Y
  width : Module.finrank O (LinearMap.range (translates (inside line)))=r*d

theorem full_band (B:Module.Basis J O R)
    {t:R} {r d:ℕ} {w:World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O} (hw:w ∈ envelope U u lam0 N)
    (hs:w∈staged χ R u) (hk:w∈Killed χ I (t^r))
    (hn:w≠0) (hwidth:Module.finrank O (LinearMap.range (translates hw))=r*d)
    (a:D→World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O)
    (hi:LinearIndependent K (fun i=>rational (a i)))
    (h₁:∀i,a i∈envelope U u lam0 N) (h₂:∀i,a i∈staged χ R u)
    (h₃:∀i x v,a i (x,t^r*v)=0) :
    Band U u lam0 N t r d w (whole hw a) ∧
      Fintype.card D≤Module.finrank O (whole hw a) := by
  let Y:=whole hw a
  letI : Module.Finite O Y:=whole_finite B hw a
  have htr (c:R): translates hw c ∈Y:= (le_sup_right :
    LinearMap.range (translates hw) ≤ Y) (LinearMap.mem_range_self _ c)
  have hY (i:D):a i∈Y:= (le_sup_left : Submodule.span O (Set.range a) ≤ Y)
    (Submodule.subset_span (Set.mem_range_self i))
  constructor
  · refine ⟨whole_finite B hw a,whole_le hw a _ h₁ (translates_inside hw),
      whole_le hw a _ h₂ (translates_staged hw hs),whole_le hw a _ h₃ ?_,?_,hn,htr,hwidth⟩
    · intro c x v
      change w (x,c*(t^r*v))=0
      rw [mul_left_comm c]
      exact hk x _
    · have e:translates hw 1=w:=by funext x; change w (x.1,1*x.2)=w x;rw [one_mul]
      have hr₁:=htr 1
      rw [e] at hr₁
      exact hr₁
  · let v:D→Y:=fun j=>⟨_,hY j⟩
    have hv:LinearIndependent O v := by
      rw [Fintype.linearIndependent_iff]
      intro c h
      apply Fintype.linearIndependent_iff.mp (integer_independent hi) c
      have h₁:=congrArg Y.subtype h
      simp only [map_sum,map_smul,map_zero] at h₁
      exact h₁
    exact hv.fintype_card_le_finrank


end

variable {C E:Type} [CommRing C] [IsLocalRing C]
    [CommMonoid E] [TopologicalSpace E] [T1Space E] {n p : ℕ} {τ : Γ ℚ}
    {t:R} {k₀ d:ℕ}

def Winning (U:Axes (Geom m₀ m₁)) (u:Ultrafilter I) (lam0:(I→cutGroup χ)→R)
    (N:Set (I→cutGroup χ)) (t:R) (k₀ d:ℕ)
    (lawfulRows : ℕ→LineRecord χ I R→Submodule O (LineRecord χ I R)→Prop) (r:ℕ) : Prop :=
  ∃ w Y, Band U u lam0 N t r d w Y ∧ lawfulRows r w Y ∧
    2*(k₀*d)<Module.finrank O Y+r*d

theorem switch_obstruction (M:Dial J R) (hcJ:Fintype.card J=k₀*d)
    (D₀ : RealBase m₀ m₁ U χ τ) (hα:m₀≠0) (hm:m₁≠0) (hl:m₀≠m₁)
    (hp : 0 < p) (hχ : Cuts (-(p:ℚ)) χ)
    (π : ArithmeticFiber n →+* ResidueField C)
    {θ : cutGroup χ →* E} (φ : (I → E) →* ResidueField C)
    (hc : Continuous θ) (ha : ∀ g, θ g*θ (reflect χ τ g)=1)
    {e₀ : ℕ} (hr : e₀+2 ≤ n) (hζ : ∃ x, ReciprocalSums.EllipticCurves.TateImage.weight θ φ x = ζAt π ^ (2^e₀))
    (q₀ : letI := (coeffTo π).toAlgebra; R →ₐ[O] ResidueField C)
    (hQ : letI := (coeffTo π).toAlgebra; SoleFibre q₀)
    (hψ : ∀ x, q₀ (lam0 x) = ReciprocalSums.EllipticCurves.TateImage.weight θ φ x)
    (hw:letI := (coeffTo π).toAlgebra; PrincipalClock q₀ t k₀)
    (hz : ∃ x : I → cutGroup χ, x*x ∈ N ∧ lam0 (x*x) = -1)
    (lawfulRows : ℕ→LineRecord χ I R→Submodule O (LineRecord χ I R)→Prop)
    {r₀:ℕ} (hr₀:r₀≤k₀) (h:Winning U u lam0 N t k₀ d lawfulRows r₀) :
    ∃ (r:ℕ) (w:LineRecord χ I R) (Y:Submodule O (LineRecord χ I R)),
      r≤k₀ ∧ ∃ hY:Band U u lam0 N t r d w Y, lawfulRows r w Y ∧
      2*(k₀*d)<Module.finrank O Y+r*d ∧
      ∀ ν : I → ℕ, Tendsto ν (u:Filter I) atTop → ∀ b : I → ℕ,
      ∃ (l : I → ℕ) (γ : I → Γ ℚ),
        (∀ i, Auxiliary U χ τ p (ν i) (b i) (l i) (γ i)) ∧
        (∀ i, ∀ x : Geom m₀ m₁, (2^(ν i):ℕ) • x=0 → G5.CTSk.act (stable m₀ m₁) (γ i ^ 2) x=x) ∧
        (∀ c:R, readAt (atSquare χ γ) (translates (hY.inside hY.line) c)=0 →
            translates (hY.inside hY.line) c=0) ∧
        r*d < Module.finrank O (Y.map (readAt (atSquare χ γ))) ∧
        ∀ s w' Z, s≤k₀ → Band U u lam0 N t s d w' Z → lawfulRows s w' Z →
          ∀ σ:I→cutGroup χ,
          Y ⊓ LinearMap.ker (readAt (atSquare χ γ)) ≤ Z ⊓ LinearMap.ker (readAt σ) →
          r*d≤Module.finrank O (Z.map (readAt σ)) →
          s*d<Module.finrank O (Y.map (readAt (atSquare χ γ))) := by
  classical
  let P:=Winning U u lam0 N t k₀ d lawfulRows
  let r:=Nat.findGreatest P k₀
  have hmax:P r:=Nat.findGreatest_spec (P:=P) hr₀ h
  have hr':r≤k₀:=Nat.findGreatest_le (P:=P) k₀
  obtain ⟨w,Y,hY,had,hy⟩:=hmax
  letI := hY.finite
  refine ⟨r,w,Y,hr',hY,had,hy,?_⟩
  intro ν hν b
  have hrd:=Nat.mul_le_mul_right d hr'
  have hd:Fintype.card J < Module.finrank O Y:=by rw [hcJ];omega
  obtain ⟨l,γ,haux,hfix,hloc,hinj⟩:=new_probe M Y hd hY.inside hY.stagedAt
    hY.line hY.orbit hY.nonzero D₀ hα hm hl hp hχ π φ hc ha hr hζ q₀ hQ hψ hw hz ν hν b
  rw [hY.width] at hloc
  refine ⟨l,γ,haux,hfix,hinj,hloc,?_⟩
  intro s w' Z hs hZ had' σ hcore hout
  letI:=hZ.finite
  by_contra! hcap
  obtain ⟨hrs,hwin⟩:=transfer_excess Y Z (readAt (atSquare χ γ)) (readAt σ) hy hloc hcap hout hcore
  exact Nat.findGreatest_is_greatest (P:=P) hrs hs ⟨w',Z,hZ,had',hwin⟩


end ReciprocalSums.CrossPrime.Triad.Shore
end
