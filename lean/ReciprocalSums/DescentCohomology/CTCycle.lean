import ReciprocalSums.DescentCohomology.CTPlaces
import ReciprocalSums.DescentCohomology.CTRelative
import ReciprocalSums.Diophantine.TorsionSigns

/-!
# The residual split curve, with the strict local trivialization

Here the coefficient group consists of actual geometric two-torsion
points of the Legendre model over K.  The coordinates are fixed by
the torsion points (1,0) and (0,0); there is no assumption on an
isogeny between integral Selmer complexes.  All coefficients use the
same anticyclotomic character and precision.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.Split
open ReciprocalSums.EllipticCurves ReciprocalSums.Selmer PowerSeries ReciprocalSums.TameSymbols ReciprocalSums.RayClassGroups ReciprocalSums.EllipticCurves.Tower Filter
open ReciprocalSums.DescentCohomology.Relative ReciprocalSums.DescentCohomology.First ReciprocalSums.OnePlace ReciprocalSums.Frobenius
open scoped Classical Pointwise Topology

section Coordinates
variable {k : Type} [Field k] [CharZero k] {m : k} (hm : m≠0) (hl : m≠1)

def unit (a : ZMod 2) : ℤˣ := if a=0 then 1 else -1

theorem unit_add : ∀ a b, unit (a+b)=unit a*unit b := by decide

theorem unit_onto (u : ℤˣ) : ∃ a, unit a=u := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨0,by decide⟩
  exact ⟨1,by decide⟩

def point : (Bool → ZMod 2) →+ GeomTwo m where
  toFun v := ⟨geomTor hm hl (unit (v false)) (unit (v true)),by
    change (2:ℕ) • geomTor hm hl _ _=0
    rw [two_smul,geomTor_double]⟩
  map_zero' := by
    apply Subtype.ext
    change geomTor hm hl (unit 0) (unit 0) = 0
    rw [show unit 0 = 1 by decide,geomTor,tor11]
  map_add' v w := by
    apply Subtype.ext
    change geomTor hm hl (unit (v false+w false)) (unit (v true+w true))=_
    rw [unit_add,unit_add]
    exact torsion_mul (emb_zero hm) (emb_one hl) _ _ _ _

def signs : GeomTwo m ≃+ (Bool → ZMod 2) :=
  (AddEquiv.ofBijective (point hm hl) (by
    constructor
    · intro v w hv
      have hinj : ∀ x y, unit x=unit y → x=y := by decide
      have he := torsion_injective (emb_zero hm) (emb_one hl)
        (show torsion (emb_zero hm) (emb_one hl) (unit (v false)) (unit (v true))=
          torsion (emb_zero hm) (emb_one hl) (unit (w false)) (unit (w true))
          from congrArg Subtype.val hv)
      funext t
      cases t
      · exact hinj _ _ he.1
      exact hinj _ _ he.2
    intro P
    obtain ⟨u,v,h⟩ := torsion_surjective (emb_zero hm) (emb_one hl) P.val
      (by rw [←two_smul ℕ];exact P.property)
    obtain ⟨a,rfl⟩ := unit_onto u
    obtain ⟨b,rfl⟩ := unit_onto v
    exact ⟨fun t => if t then b else a,Subtype.ext h⟩)).symm

def geo (σ : Γ k) (x : GeomTwo m) : GeomTwo m :=
  ⟨act m σ x.val,by
    change (2:ℕ) • act m σ x.val=0
    rw [two_smul,geom_fixed_of_two hm hl _ (by rw [←two_smul ℕ];exact x.property)]
    rw [←two_smul ℕ];exact x.property⟩

theorem geo_eq (σ : Γ k) (x : GeomTwo m) : geo hm hl σ x=x :=
  Subtype.ext (geom_fixed_of_two hm hl _ (by rw [←two_smul ℕ];exact x.property) σ)

end Coordinates

section FiniteRing
variable {k M : Type} [Field k] [AddCommGroup M] (e : M ≃+ (Bool → ZMod 2))
  {r n N : ℕ}

abbrev Vec (M : Type) (r : ℕ) := Fin (r+1) → M

def read (x : Vec M r) (w : Bool) : PS :=
  PowerSeries.mk (fun j => if h : j ≤ r then e (x ⟨j,Nat.lt_succ_of_le h⟩) w else 0)

def pack (r : ℕ) (v : Bool → PS) : Vec M r :=
  fun i => e.symm (fun w => coeff i.val (v w))

theorem axis (x : Vec M r) (w : Bool) (i : Fin (r+1)) :
    coeff i.val (read e x w)=e (x i) w := by
  rw [read,coeff_mk,dite_eq_left (Nat.le_of_lt_succ i.isLt)]

theorem beyond (x : Vec M r) (w : Bool) (i : ℕ) (hi : r < i) :
    coeff i (read e x w)=0 := by
  rw [read,coeff_mk,dite_eq_right (not_le.mpr hi)]

theorem read_add (x y : Vec M r) (w : Bool) :
    read e (x+y) w=read e x w+read e y w := by
  apply PowerSeries.ext
  intro j
  simp only [map_add,read,coeff_mk]
  split
  · simp
  exact (zero_add _).symm

theorem read_zero (w : Bool) : read e (0 : Vec M r) w=0 := by
  apply PowerSeries.ext
  intro j
  simp [read]

theorem axis_pack (v : Bool → PS) (w : Bool) {j : ℕ} (hj : j≤r) :
    coeff j (read e (pack e r v) w)=coeff j (v w) := by
  rw [read,coeff_mk,dite_eq_left hj,pack]
  simp

theorem detect {x y : Vec M r}
    (h : ∀ w j, j≤r → coeff j (read e x w)=coeff j (read e y w)) : x=y := by
  funext i
  apply e.injective
  funext w
  rw [←axis e x w i,←axis e y w i]
  exact h w i.val (Nat.le_of_lt_succ i.isLt)

theorem coeff_left {x y : PS} {j : ℕ} (h : ∀ u ≤ j, coeff u x=coeff u y) (z : PS) :
    coeff j (z*x)=coeff j (z*y) := by
  rw [mul_comm z,mul_comm z,coeff_right h]

def times (r : ℕ) (a : PS) : Module.End ℤ (Vec M r) :=
  AddMonoidHom.toIntLinearMap {
    toFun x := pack e r (fun w => a*read e x w)
    map_zero' := by funext i; simp [read_zero,pack]; rfl
    map_add' := by
      intro x y
      funext i
      simp only [read_add,mul_add,pack,map_add,Pi.add_apply]
      rw [←map_add]
      rfl }

theorem multiply (a : PS) (x : Vec M r) (w : Bool) {j : ℕ} (hj : j≤r) :
    coeff j (read e (times e r a x) w)=coeff j (a*read e x w) :=
  axis_pack e (fun b => a*read e x b) w hj

theorem times_one : times e r 1=1 := by
  apply LinearMap.ext
  intro x
  change times e r 1 x=x
  apply detect e
  intro w j hj
  rw [multiply _ _ _ _ hj,one_mul]

variable {P : Γ k → PS} (hp : ActTo r P) (h1 : P 1=1)

def spin : Γ k →* Module.End ℤ (Vec M r) where
  toFun σ := times e r (P σ)
  map_one' := by rw [h1,times_one]
  map_mul' σ τ := by
    apply LinearMap.ext
    intro x
    change times e r (P (σ*τ)) x=times e r (P σ) (times e r (P τ) x)
    apply detect e
    intro w j hj
    rw [multiply _ _ _ _ hj,multiply _ _ _ _ hj,
      coeff_right (a':=P σ*P τ) (fun i hi => (hp.2 i (hi.trans hj)).2 σ τ),
      mul_assoc]
    exact (coeff_left (fun i hi => multiply e (P τ) x w (hi.trans hj)) (P σ)).symm

theorem spin_mul (σ : Γ k) (x : Vec M r) (w : Bool) {j : ℕ} (hj : j≤r) :
    coeff j (read e (spin e hp h1 σ x) w)=coeff j (P σ*read e x w) :=
  multiply e _ _ _ hj

theorem spin_local (x : Vec M r) : Loc (fun σ => spin e hp h1 σ x) := by
  intro σ
  have h : ∀ᶠ τ in 𝓝 σ, ∀ j : Fin (r+1), coeff j.val (P τ)=coeff j.val (P σ) :=
    eventually_all.mpr (fun i => (hp.2 i.val (Nat.le_of_lt_succ i.isLt)).1 σ)
  filter_upwards [h] with τ ht
  apply detect e
  intro w j hj
  rw [spin_mul _ _ _ _ _ _ hj,spin_mul _ _ _ _ _ _ hj]
  exact coeff_right (fun i hi => ht ⟨i,Nat.lt_succ_of_le (hi.trans hj)⟩) _

end FiniteRing

section Representatives
variable {k M : Type} [Field k] [AddCommGroup M]
  (A : Γ k →* Module.End ℤ M) (I : Set (Γ k)) (F : k →+* ℚ_[2])

abbrev Based := {c : Γ k → M // Loc c ∧
    (∀ σ τ, c (σ*τ)=c σ+A σ (c τ)) ∧
    (∀ σ∈I, c σ=0) ∧ ∀ σ, c (resGal F σ)=0}

def section0 (x : Based A I F) : cycles A I F :=
  ⟨(x.val,0),x.property.1,x.property.2.1,x.property.2.2.1,by
    intro σ
    change x.val (resGal F σ)=A _ 0-0
    rw [x.property.2.2.2,map_zero,sub_zero]⟩

def class0 (x : Based A I F) : H A I F := QuotientAddGroup.mk (section0 A I F x)

theorem based_bij (hA : ∀ b, Loc (fun σ => A σ b)) (hI : ∀ σ∈I, A σ=1) :
    Function.Bijective (class0 A I F) := by
  constructor
  · intro x y he
    have hz := sub_eq_zero.mpr he
    change QuotientAddGroup.mk (section0 A I F x) - QuotientAddGroup.mk (section0 A I F y) =
      (0 : H A I F) at hz
    rw [←QuotientAddGroup.mk_sub,QuotientAddGroup.eq_zero_iff] at hz
    obtain ⟨b,hb⟩ := hz
    have h0 : b=0 := (show b=(0:M)-0 from congrArg Prod.snd hb).trans (sub_zero _)
    rw [h0,map_zero] at hb
    exact Subtype.ext (sub_eq_zero.mp (congrArg Prod.fst hb.symm))
  intro y
  refine QuotientAddGroup.induction_on y ?_
  intro x
  let B := boundary A x.val.2
  have hB : B∈cycles A I F := coboundary A hA hI
    (show B∈(boundary A).range from ⟨x.val.2,rfl⟩)
  let z := x.val-B
  have hz : z∈cycles A I F := (cycles A I F).sub_mem x.property hB
  have hz0 : z.2=0 := sub_self _
  let w : Based A I F := ⟨z.1,hz.1,hz.2.1,hz.2.2.1,by
    intro σ
    have h := hz.2.2.2 σ
    rw [hz0,map_zero,sub_zero] at h
    exact h⟩
  refine ⟨w,Eq.symm (sub_eq_zero.mp ?_)⟩
  change QuotientAddGroup.mk x - QuotientAddGroup.mk (section0 A I F w)=
    (0 : H A I F)
  rw [←QuotientAddGroup.mk_sub,QuotientAddGroup.eq_zero_iff]
  refine ⟨x.val.2,?_⟩
  change B=x.val-(section0 A I F w).val
  rw [show (section0 A I F w).val=z from Prod.ext rfl hz0.symm]
  exact (sub_sub_cancel x.val B).symm

end Representatives

section ScalarReduction
variable {K : IntermediateField ℚ AA} {M : Type} [AddCommGroup M]
  (e : M ≃+ (Bool → ZMod 2)) {r n N : ℕ}
  {P : Γ K → PS} (hp : ActTo r P) (h1 : P 1=1)
  {ρ : Γ K →* K.fixingSubgroup} {F : K →+* ℚ_[2]}

abbrev Fiber := Based (spin e hp h1) (away ρ N) F

def toAxis (x : Fiber (ρ:=ρ) (F:=F) (N:=N) e hp h1) (w : Bool) :
    Tame.Scalar r P ρ N F := by
  refine ⟨fun σ => read e (x.val σ) w,?_,?_,?_,fun σ j hj => beyond e (x.val σ) w j hj⟩
  · intro j hj
    constructor
    · intro σ
      filter_upwards [x.property.1 σ] with τ ht
      rw [ht]
    intro σ τ
    change coeff j (read e (x.val (σ*τ)) w)=coeff j (read e (x.val σ) w+P σ*read e (x.val τ) w)
    rw [x.property.2.1,read_add,map_add,map_add,spin_mul _ _ _ _ _ _ hj]
  · intro σ hi
    change read e (x.val σ) w=0
    rw [x.property.2.2.1 σ hi,read_zero]
  intro σ
  change read e (x.val (resGal F σ)) w=0
  rw [x.property.2.2.2,read_zero]

theorem ax_inj :
    Function.Injective (toAxis (ρ:=ρ) (F:=F) (N:=N) e hp h1) := by
  intro x y h
  apply Subtype.ext
  funext σ
  apply detect e
  intro w j _
  exact congrArg (fun c : Tame.Scalar r P ρ N F => coeff j (c.val σ)) (congrFun h w)

def fromAxis (x : Bool → Tame.Scalar r P ρ N F) (σ : Γ K) : Vec M r :=
  pack e r (fun w => (x w).val σ)

theorem section_axis (x : Bool → Tame.Scalar r P ρ N F) (σ : Γ K) (w : Bool) :
    read e (fromAxis e x σ) w=(x w).val σ := by
  apply PowerSeries.ext
  intro j
  by_cases hj : j≤r
  · exact axis_pack e (fun b => (x b).val σ) w hj
  rw [beyond _ _ _ _ (not_le.mp hj),(x w).property.2.2.2 σ j (not_le.mp hj)]

theorem ax_surj :
    Function.Surjective (toAxis (ρ:=ρ) (F:=F) (N:=N) e hp h1) := by
  intro x
  refine ⟨⟨fromAxis e x,?_,?_,?_,?_⟩,funext (fun w => Subtype.ext
    (funext (fun σ => section_axis e x σ w)))⟩
  · intro σ
    have h : ∀ᶠ τ in 𝓝 σ, ∀ w : Bool, ∀ j : Fin (r+1),
        coeff j.val ((x w).val τ)=coeff j.val ((x w).val σ) :=
      eventually_all.mpr fun w => eventually_all.mpr fun j =>
        ((x w).property.1 j.val (Nat.le_of_lt_succ j.isLt)).1 σ
    filter_upwards [h] with τ ht
    apply detect e
    intro w j hj
    rw [section_axis,section_axis]
    exact ht w ⟨j,Nat.lt_succ_of_le hj⟩
  · intro σ τ
    apply detect e
    intro w j hj
    rw [read_add,map_add,spin_mul _ _ _ _ _ _ hj,section_axis,section_axis,
      section_axis,((x w).property.1 j hj).2 σ τ,map_add]
  · intro σ hi
    apply detect e
    intro w j _
    rw [section_axis,(x w).property.2.1 σ hi,read_zero]
  intro σ
  apply detect e
  intro w j _
  rw [section_axis,(x w).property.2.2.1 σ,read_zero]

def strict_equiv (N : ℕ) (F : K →+* ℚ_[2]) (hI : ∀ σ∈away ρ N, P σ=1) :
    H (spin e hp h1) (away ρ N) F ≃ (Bool → Tame.Scalar r P ρ N F) :=
  (Equiv.ofBijective _ (based_bij _ _ _ (spin_local e hp h1)
    (fun σ hi => show times e r (P σ)=1 by rw [hI σ hi,times_one]))).symm.trans
      (Equiv.ofBijective (toAxis e hp h1) ⟨ax_inj _ _ _,ax_surj _ _ _⟩)

end ScalarReduction

section Split
variable {K : IntermediateField ℚ AA} {S : Finset ℕ} {n r N : ℕ} {m : K}
  {ρ : Γ K →* K.fixingSubgroup} {θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic}
  (hm : m≠0) (hl : m≠1)
  (hρ : Continuous ρ) (hθ : Visible K.fixingSubgroup S θ) (hr : r<2^n)

def pull : Γ K →* Module.End ℤ (Vec (GeomTwo m) r) :=
  spin (signs hm hl)
    (action_to (show Continuous (Tame.dir ρ θ n) from (shave_cont _).comp (hθ.1.comp hρ)) hr)
    (series_one (map_one _))

theorem geometric (σ : Γ K) (x : Vec (GeomTwo m) r) (w : Bool) {j : ℕ} (hj : j≤r) :
    coeff j (read (signs hm hl) (pull hm hl hρ hθ hr σ x) w) =
      coeff j (series (Tame.dir ρ θ n) σ *
        read (signs hm hl) (fun i => geo hm hl σ (x i)) w) := by
  simp only [geo_eq]
  exact multiply (signs hm hl) _ x w hj

def strict_split (N : ℕ) (F : K →+* ℚ_[2]) :
    H (pull hm hl hρ hθ hr) (away ρ N) F ≃
      (Bool → Tame.Scalar r (series (Tame.dir ρ θ n)) ρ N F) :=
  strict_equiv (signs hm hl) _ _ N F (fun σ hi => series_one (by
    rw [Tame.dir,MonoidHom.comp_apply,MonoidHom.comp_apply,
      Tame.odd_one hθ (smaller hi),map_one]))

end Split
end ReciprocalSums.DescentCohomology.Split
end


/-!
# Arithmetic coordinates, one genuine inertia element per odd place

The cardinality argument alone does not specify any test maps.  We use it
here to force a nonzero test at each actual place and show that its value
is independent of both the absolute lifting and the choice of a detecting
inertia element.  The action of the first anticyclotomic step is the
geometric permutation of these coordinates.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.Label
open ReciprocalSums.RayClassGroups ReciprocalSums.Frobenius ReciprocalSums.OnePlace NumberField IsDedekindDomain Ideal IntermediateField
open ReciprocalSums.Selmer ReciprocalSums.TameSymbols ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.Support ReciprocalSums.DescentCohomology.Two ReciprocalSums.DescentCohomology.First
open scoped Pointwise Classical Topology

variable {K L : IntermediateField ℚ AA} [NumberField L] {N : ℕ}
  {θ : Γ K → ZMod 2} {i : AA ≃ₐ[K] Ω K} {ρ : Γ K →* K.fixingSubgroup}
  {F : K →+* ℚ_[2]} {s σ : Γ K} {Q : Ideal ZI} {w : OddPlaces L N}

theorem finite_places (hN : N≠0) : Finite (OddPlaces L N) := by
  have h : (span {(N : 𝓞 L)} : Ideal (𝓞 L))≠0 :=
    Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hN)
  have hv := Ideal.finite_factors h
  simp_rw [Ideal.dvd_span_singleton] at hv
  let V := {w : Place L | (N:𝓞 L)∈w.asIdeal ∧ (2:𝓞 L)∉w.asIdeal}
  have hV : V.Finite := hv.subset fun _ hh => hh.1
  exact hV

def AtPlace (ρ : Γ K →* K.fixingSubgroup)
    (w : OddPlaces L N) (Q : Ideal ZI) (σ : Γ K) : Prop :=
  Q.IsPrime ∧ Q.under (𝓞 L)=w.val.asIdeal ∧ InQ Q (ρ σ).val

theorem AtPlace.odd (h : AtPlace ρ w Q σ) : (2:ZI)∉Q := by
  have hz := w.property.2
  rw [←h.2.1,mem_under,map_ofNat] at hz
  exact hz

theorem AtPlace.above (h : AtPlace ρ w Q σ) : (N:ZI)∈Q := by
  have hz := w.property.1
  rw [←h.2.1,mem_under,map_natCast] at hz
  exact hz

theorem AtPlace.good (h : AtPlace ρ w Q σ) : σ∈away ρ 1 :=
  ⟨Q,h.1,by rw [Nat.cast_one,mul_one];exact h.odd,h.2.2⟩

theorem exists_over (ρ : Γ K →* K.fixingSubgroup) [Q.IsPrime]
    (ho : (2:ZI)∉Q) (hN : (N:ZI)∈Q) (hN' : N≠0)
    (hg : InQ Q (ρ σ).val) : ∃ w : OddPlaces L N, AtPlace ρ w Q σ := by
  have hw : (N:𝓞 L)∈Q.under (𝓞 L) := by rwa [mem_under,map_natCast]
  let v : Place L := ⟨Q.under (𝓞 L),inferInstance,by
    intro he
    rw [he,Ideal.mem_bot] at hw
    exact Nat.cast_ne_zero.mpr hN' hw⟩
  have hv : (2:𝓞 L)∉v.asIdeal := by
    change (2:𝓞 L)∉Q.under (𝓞 L)
    rwa [mem_under,map_ofNat]
  exact ⟨⟨v,hw,hv⟩,inferInstance,rfl,hg⟩

abbrev mark (w : OddPlaces L N) (v : Lˣ) : ZMod 2 :=
  ((w.val.valuationOfNeZero v).toAdd : ZMod 2)

theorem silent (hc : Cut ρ θ L) (hr : ∀ σ∈away ρ 1, θ σ=0)
    (h : AtPlace ρ w Q σ) {v : Lˣ} {z : AA} {q : Γ K → ZMod 2}
    (ha : Ray ρ θ q z) (hv : z^2=((v:L):AA)) (he : mark w v=0) :
    q σ=0 := by
  have hθ := hr σ h.good
  have : Q.IsPrime := h.1
  have ht := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp he
  have heq := fixed_even h.odd h.2.2 ((hc.2 σ).mp hθ) h.2.1 ht hv
  apply sgnB_inj (k:=ℚ)
  apply mul_right_cancel₀ ha.1
  rw [←ha.2 σ hθ,heq]
  simp [sgnB]

theorem match_mark (hc : Cut ρ θ L) (hr : ∀ σ∈away ρ 1, θ σ=0)
    (h : AtPlace ρ w Q σ) {v v' : Lˣ} {z z' : AA} {q q' : Γ K → ZMod 2}
    (ha : Ray ρ θ q z) (hv : z^2=((v:L):AA))
    (ha' : Ray ρ θ q' z') (hv' : z'^2=((v':L):AA))
    (he : mark w v=mark w v') : q σ=q' σ := by
  have hmul : mark w (v*v')=0 := by
    unfold mark at *
    rw [map_mul,toAdd_mul,Int.cast_add,he]
    exact (by decide : ∀ z : ZMod 2, z+z=0) _
  have h0 : q σ+q' σ=0 :=
    silent hc hr h (ha.mul ha') (by rw [mul_pow,hv,hv'];rfl) hmul
  exact (by decide : ∀ a b : ZMod 2, a+b=0 → a=b) _ _ h0

abbrev value (x : Strict ρ θ N F) (σ : Γ K) : ZMod 2 := x.val.val.2 σ

omit [NumberField L] in
theorem detects (hz : Separated ρ F) (hs : θ s=1) (hr : ∀ σ∈away ρ 1, θ σ=0)
    {x y : Strict ρ θ N F} (h : ∀ σ∈away ρ 1, value x σ=value y σ) : x=y := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply two_zero hz
  · apply quiet_of_restriction hs (fun σ hσ => ⟨hr σ hσ,away_conj hσ s⟩)
    exact fun σ hσ => sub_eq_zero.mpr (h σ hσ)
  rw [map_sub,x.property.2,y.property.2,sub_zero]

omit [NumberField L] in
theorem radical (he : Intertwines i ρ) (hc : Cut ρ θ L) (hθ : CharOn ⊤ θ)
    (x : Strict ρ θ N F) : ∃ (z : AA) (v : Lˣ),
      Ray ρ θ (value x) z ∧ z^2=((v:L):AA) := by
  obtain ⟨z,hz⟩ := from_cell he hθ x.val
  obtain ⟨v,hv⟩ := hz.down he hc
  exact ⟨z,v,hz,hv⟩

def Tests (ρ : Γ K →* K.fixingSubgroup) (θ : Γ K → ZMod 2)
    (N : ℕ) (F : K →+* ℚ_[2]) (Q : OddPlaces L N → Ideal ZI) (g : OddPlaces L N → Γ K) : Prop :=
  (∀ w, AtPlace ρ w (Q w) (g w)) ∧
  Function.Bijective (fun x : Strict ρ θ N F => fun w => value x (g w)) ∧
  ∀ w P τ, AtPlace ρ w P τ →
    (∃ x : Strict ρ θ N F, value x τ≠0) →
    ∀ x : Strict ρ θ N F, value x τ=value x (g w)

theorem tests (he : Intertwines i ρ) (hc : Cut ρ θ L)
    (hz : Separated ρ F) (hθ : CharOn ⊤ θ) (hs : θ s=1) (hr : ∀ σ∈away ρ 1, θ σ=0)
    (hN : N≠0) [Finite (Strict ρ θ N F)]
    (hcard : Nat.card (Strict ρ θ N F)=2^Nat.card (OddPlaces L N)) :
    ∃ (Q : OddPlaces L N → Ideal ZI) (g : OddPlaces L N → Γ K), Tests ρ θ N F Q g := by
  let : Finite (OddPlaces L N) := finite_places hN
  let := Fintype.ofFinite (OddPlaces L N)
  let := Fintype.ofFinite (Strict ρ θ N F)
  choose z v ha hv using fun x : Strict ρ θ N F => radical he hc hθ x
  let code := fun (x : Strict ρ θ N F) (w : OddPlaces L N) => mark w (v x)
  have hi : Function.Injective code := by
    intro x y hh
    apply detects hz hs hr
    exact parity hc (ha x) (hv x) (ha y) (hv y) hr (N:=N)
      (fun τ hτ => (x.property.1 _ hτ).2.trans (y.property.1 _ hτ).2.symm)
      (fun w hw h₂ => congrFun hh ⟨w,hw,h₂⟩)
  have hb : Function.Bijective code := by
    refine (Fintype.bijective_iff_injective_and_card code).mpr ⟨hi,?_⟩
    rw [←Nat.card_eq_fintype_card,hcard,Nat.card_eq_fintype_card,
      Fintype.card_fun,ZMod.card]
  have valid (w : OddPlaces L N) (P : Ideal ZI) (τ : Γ K)
      (h : AtPlace ρ w P τ) (hdet : ∃ x : Strict ρ θ N F, value x τ≠0)
      (x : Strict ρ θ N F) : value x τ=code x w := by
    obtain ⟨y,hy⟩ := hdet
    have hh : code y w≠0 := fun h' => hy (silent hc hr h (ha y) (hv y) h')
    by_cases hx : code x w=0
    · exact (silent hc hr h (ha x) (hv x) hx).trans hx.symm
    have heq := (by decide : ∀ a b : ZMod 2, a≠0 → b≠0 → a=b) _ _ hx hh
    exact (match_mark hc hr h (ha x) (hv x) (ha y) (hv y) heq).trans
      ((by decide : ∀ a b : ZMod 2, a≠0 → b≠0 → a=b) _ _ hy hx)
  have pick (w : OddPlaces L N) : ∃ (P : Ideal ZI) (τ : Γ K),
      AtPlace ρ w P τ ∧ ∃ x : Strict ρ θ N F, value x τ≠0 := by
    obtain ⟨x,hx⟩ := hb.2 (fun v => if v=w then 1 else 0)
    obtain ⟨y,hy⟩ := hb.2 0
    have hne : x≠y := by
      intro heq
      rw [heq,hy] at hx
      exact zero_ne_one (by simpa using congrFun hx w : (0:ZMod 2)=1)
    have ha' : ¬ ∀ σ∈away ρ 1, value x σ=value y σ := fun h => hne (detects hz hs hr h)
    push Not at ha'
    obtain ⟨τ,hτ,hne'⟩ := ha'
    obtain ⟨P,hP,h₂,hPτ⟩ := hτ
    rw [Nat.cast_one,mul_one] at h₂
    have hp : (N:ZI)∈P := by
      by_contra hn
      have hq : τ∈away ρ N := ⟨P,hP,fun h => hn ((hP.mem_or_mem h).resolve_left h₂),hPτ⟩
      exact hne' ((x.property.1 τ hq).2.trans (y.property.1 τ hq).2.symm)
    obtain ⟨v',h'⟩ := exists_over (L:=L) ρ h₂ hp hN hPτ
    have heq : v'=w := by
      by_contra hn
      exact hne' (match_mark hc hr h' (ha x) (hv x) (ha y) (hv y)
        (show code x v'=code y v' by simp only [hx,hy,ite_eq_right hn,Pi.zero_apply]))
    subst v'
    exact ⟨P,τ,h',x,fun h => hne' (h.trans (silent hc hr h' (ha y) (hv y)
      (show code y w=0 by rw [hy];rfl)).symm)⟩
  choose Q g hQ hg using pick
  have hv' (w) (x) := valid w (Q w) (g w) (hQ w) (hg w) x
  refine ⟨Q,g,hQ,?_,fun w P τ h hτ x => (valid w P τ h hτ x).trans (hv' w x).symm⟩
  have heq : (fun x : Strict ρ θ N F => fun w => value x (g w))=code :=
    funext fun x => funext fun w => hv' w x
  exact heq.symm ▸ hb

omit [NumberField L] in
theorem turn (hs : θ s=1) (hr : ∀ σ∈away ρ 1, θ σ=0)
    (x : Strict ρ θ N F) (h : σ∈away ρ 1) :
    value x (s*σ*s⁻¹)=value x σ+x.val.val.1 σ := by
  have ha := x.val.property.2.2 s σ
  have hb := x.val.property.2.2 (s*σ*s⁻¹) s
  rw [hs,one_mul] at ha
  rw [hr _ (away_conj h s),zero_mul,inv_mul_cancel_right] at hb
  exact (by decide : ∀ a b c d e : ZMod 2, a=b+c-d → 0=e+b-d → e=c+a)
    _ _ _ _ _ ha hb

omit [NumberField L] in
theorem raised (x : Strict ρ θ N F) :
    ∃ y : Strict ρ θ N F, ∀ τ, value y τ=x.val.val.1 τ := by
  let v : Cell θ := ⟨(0,x.val.val.1),⟨fun _ => Filter.Eventually.of_forall (fun _ => rfl),
    fun _ _ _ _ => (zero_add _).symm⟩,x.val.property.1.1,by
      intro σ τ
      change θ σ*0=x.val.val.1 σ+x.val.val.1 τ-x.val.val.1 (σ*τ)
      rw [x.val.property.1.2 σ (Subgroup.mem_top _) τ (Subgroup.mem_top _),sub_self,mul_zero]⟩
  have hv : Two.localize θ F v=0 := by
    apply Subtype.ext
    exact Prod.ext rfl (funext fun σ => congrArg (fun y => y.val.1 σ) x.property.2)
  exact ⟨⟨v,fun σ h => ⟨rfl,(x.property.1 σ h).1⟩,hv⟩,fun _ => rfl⟩

omit [NumberField L] in
theorem first_stays (x : Strict ρ θ N F) (s σ : Γ K) :
    x.val.val.1 (s*σ*s⁻¹)=x.val.val.1 σ := by
  have hp := x.val.property.1.2
  have h₁ := hp (s*σ*s⁻¹) (Subgroup.mem_top _) s (Subgroup.mem_top _)
  rw [inv_mul_cancel_right,hp s (Subgroup.mem_top _) σ (Subgroup.mem_top _),add_comm] at h₁
  exact (add_right_cancel h₁).symm

omit [NumberField L] in
theorem turn2 (hs : θ s=1) (hr : ∀ σ∈away ρ 1, θ σ=0)
    (x : Strict ρ θ N F) (h : σ∈away ρ 1) :
    value x (s*(s*σ*s⁻¹)*s⁻¹)=value x σ := by
  rw [turn hs hr x (away_conj h s),turn hs hr x h,first_stays,add_assoc,
    (by decide : ∀ a : ZMod 2, a+a=0) _,add_zero]

variable {Q₀ : OddPlaces L N → Ideal ZI} {g : OddPlaces L N → Γ K}

theorem moved (hN : N≠0) (h : AtPlace ρ w Q σ) (s : Γ K) :
    ∃ v : OddPlaces L N, AtPlace ρ v ((ρ s).val • Q) (s*σ*s⁻¹) := by
  have : Q.IsPrime := h.1
  refine exists_over ρ ?_ ?_ hN ?_
  · rw [mem_pointwise_smul_iff_inv_smul_mem,show (ρ s).val⁻¹ • (2:ZI)=2 from i_nat _ 2]
    exact h.odd
  · rw [mem_pointwise_smul_iff_inv_smul_mem,i_nat]
    exact h.above
  rw [map_mul,map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv]
  exact InQ.conj h.2.2 _

theorem Tests.nonzero (h : Tests ρ θ N F Q₀ g) (w : OddPlaces L N) :
    ∃ x : Strict ρ θ N F, value x (g w)≠0 := by
  obtain ⟨x,hx⟩ := h.2.1.2 (fun _ => 1)
  exact ⟨x,ne_of_eq_of_ne (congrFun hx w) one_ne_zero⟩

theorem Tests.active (h : Tests ρ θ N F Q₀ g)
    (hs : θ s=1) (hr : ∀ σ∈away ρ 1, θ σ=0) (w : OddPlaces L N) :
    ∃ x : Strict ρ θ N F, value x (s*g w*s⁻¹)≠0 := by
  obtain ⟨x,hx⟩ := h.nonzero w
  let h₀ := (h.1 w).good
  by_contra! hz
  obtain ⟨y,hy⟩ := raised x
  have ht := turn2 hs hr x h₀
  rw [turn hs hr x (away_conj h₀ s),hz x,zero_add,←hy,hz y] at ht
  exact hx ht.symm

def Deck (s : Γ K) (ρ : Γ K →* K.fixingSubgroup) (θ : Γ K → ZMod 2)
    (N : ℕ) (F : K →+* ℚ_[2]) (Q : OddPlaces L N → Ideal ZI)
    (g : OddPlaces L N → Γ K) (d : OddPlaces L N → OddPlaces L N) : Prop :=
  Function.Involutive d ∧
  ∀ w, AtPlace ρ (d w) ((ρ s).val • Q w) (s*g w*s⁻¹) ∧
    ∀ x : Strict ρ θ N F, value x (g (d w))=value x (g w)+x.val.val.1 (g w)

theorem Tests.deck (h : Tests ρ θ N F Q₀ g)
    (hs : θ s=1) (hr : ∀ σ∈away ρ 1, θ σ=0) (hN : N≠0) :
    ∃ d : OddPlaces L N → OddPlaces L N, Deck s ρ θ N F Q₀ g d := by
  choose d hd using fun w => moved hN (h.1 w) s
  have hv (w) (x : Strict ρ θ N F) :
      value x (g (d w))=value x (g w)+x.val.val.1 (g w) :=
    (h.2.2 _ _ _ (hd w) (h.active hs hr w) x).symm.trans (turn hs hr x (h.1 w).good)
  refine ⟨d,?_,fun w => ⟨hd w,hv w⟩⟩
  intro w
  obtain ⟨x,hx⟩ := h.2.1.2 (fun z => if z=w then 1 else 0)
  have hp : x.val.val.1 (g (d w))=x.val.val.1 (g w) := by
    obtain ⟨y,hy⟩ := raised x
    have h' := h.2.2 _ _ _ (hd w) (h.active hs hr w) y
    rw [hy,hy] at h'
    exact h'.symm.trans (first_stays x s _)
  have heq : value x (g (d (d w)))=value x (g w) := by
    rw [hv,hv,hp,add_assoc,(by decide : ∀ a : ZMod 2, a+a=0) _,add_zero]
  by_contra hn
  have ha : value x (g (d (d w)))=0 := (congrFun hx _).trans (ite_eq_right hn)
  have hb : value x (g w)=1 := (congrFun hx _).trans (ite_eq_left rfl)
  exact zero_ne_one (ha.symm.trans (heq.trans hb))

end ReciprocalSums.DescentCohomology.Label
end


/-!
# Exact determinant on the labelled residual anticyclotomic axis

The entries below are readings of genuine geometric cochains, on
specified inertia elements over all the old odd places.  All rows
vanishing on the readings at precision k+2 are generated by a single
square matrix: the repeated deck operator plus the parameter times I.
No perfect-complex realization or isogeny invariance of determinants
is posited here.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.Cycle
open PowerSeries Matrix ReciprocalSums.TameSymbols
open scoped Classical

section Involution
variable {J U : Type} [Fintype J] [DecidableEq J] (p : J → J)

theorem twice (x : PS) : x+x=0 := by
  apply PowerSeries.ext
  intro i
  rw [map_add,map_zero]
  exact (by decide : ∀ a : ZMod 2, a+a=0) _

def deckMatrix : Matrix J J PS := Matrix.of (fun i j => if p i=j then 1 else 0)

def pencil : Matrix J J PS := (1 + deckMatrix p) + (X:PS) • 1

theorem deck_read (x : J → PS) (j : J) : (deckMatrix p *ᵥ x) j=x (p j) := by
  simp [deckMatrix,mulVec,dotProduct]

theorem line (x : J → PS) (j : J) :
    (pencil p *ᵥ x) j=(x j+x (p j))+X*x j := by
  rw [pencil,add_mulVec,add_mulVec,one_mulVec,smul_mulVec,one_mulVec,
    Pi.add_apply,Pi.add_apply,deck_read,Pi.smul_apply,smul_eq_mul]

theorem square (hp : Function.Involutive p) :
    pencil p * pencil p=(X:PS)^2 • (1:Matrix J J PS) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [←mulVec_mulVec,smul_mulVec,one_mulVec]
  funext j
  simp only [line,hp j,Pi.smul_apply,smul_eq_mul]
  calc
    _ = ((1+X)*(x j+x (p j))+(1+X)*(x j+x (p j)))+X^2*x j := by ring
    _ = _ := by rw [twice,zero_add]

theorem order (hp : Function.Involutive p) : (pencil p).det=(X:PS)^Fintype.card J := by
  have h := congrArg Matrix.det (square p hp)
  rw [det_mul,det_smul,det_one,mul_one,←pow_mul,mul_comm 2,pow_mul,sq] at h
  rcases mul_self_eq_mul_self_iff.mp h with h' | h'
  · exact h'
  rw [h']
  exact add_right_cancel ((neg_add_cancel _).trans (twice _).symm)

def measured (k : ℕ) (v : J → ZMod 2) : J → PS :=
  (X:PS)^k • (pencil p *ᵥ fun i => C (v i))

theorem tested (hp : Function.Involutive p) (k : ℕ) (B : Matrix U J PS) :
    (∀ v i, X^(k+2) ∣ (B *ᵥ measured p k v) i) ↔ ∃ W : Matrix U J PS, B=W*pencil p := by
  constructor
  · intro h
    have hd (i : U) (j : J) : (X:PS)^2 ∣ (B*pencil p) i j := by
      let v : J → ZMod 2 := fun t => if t=j then 1 else 0
      have he : (fun i => C (v i)) = (1 : Matrix J J PS).col j := by
        funext i
        simp [Matrix.col,Matrix.one_apply,v]
      obtain ⟨u,hu⟩ := h v i
      rw [measured,he,mulVec_smul,mulVec_mulVec,Pi.smul_apply,smul_eq_mul,pow_add,mul_assoc] at hu
      refine ⟨u,?_⟩
      have hx : ((B*pencil p) *ᵥ (1 : Matrix J J PS).col j) i=(B*pencil p) i j :=
        congrArg (fun W : Matrix U J PS => W i j) (Matrix.mul_one (B*pencil p))
      rw [hx] at hu
      exact mul_left_cancel₀ (pow_ne_zero k X_ne_zero) hu
    choose f hf using hd
    let W : Matrix U J PS := Matrix.of f
    have hW : B*pencil p=(X:PS)^2 • W := Matrix.ext hf
    have hm := congrArg (fun Z => Z*pencil p) hW
    change B*pencil p*pencil p=((X:PS)^2 • W)*pencil p at hm
    rw [Matrix.mul_assoc,square p hp,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul] at hm
    exact ⟨W,Matrix.ext fun i j => mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R:=ZMod 2)))
      (congrArg (fun W : Matrix U J PS => W i j) hm)⟩
  rintro ⟨W,rfl⟩ v i
  rw [measured,mulVec_smul,mulVec_mulVec,Matrix.mul_assoc,square p hp,Matrix.mul_smul,
      Matrix.mul_one,smul_mulVec,smul_smul,←pow_add,Pi.smul_apply,smul_eq_mul]
  exact dvd_mul_right _ _

def relations {V : Type} (k : ℕ) (read : V → J → PS) : Set PS :=
  {a | ∃ B : Matrix J J PS, (∀ y i, X^(k+2) ∣ (B *ᵥ read y) i) ∧ B.det=a}

theorem fitting {V : Type} (hp : Function.Involutive p) (k : ℕ)
    (read : V → J → PS) (e : V ≃ (J → ZMod 2))
    (he : ∀ y, read y=measured p k (e y)) :
    Ideal.span (relations k read)=Ideal.span {(X:PS)^Fintype.card J} := by
  have ht (B : Matrix J J PS) :
      (∀ y i, X^(k+2) ∣ (B *ᵥ read y) i) ↔ ∃ W : Matrix J J PS, B=W*pencil p := by
    rw [←tested p hp k B]
    constructor
    · intro h v i
      obtain ⟨y,rfl⟩ := e.surjective v
      rw [←he]
      exact h y i
    intro h y i
    rw [he]
    exact h _ _
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro a ⟨B,hB,rfl⟩
    obtain ⟨W,rfl⟩ := (ht B).mp hB
    apply Ideal.mem_span_singleton.mpr
    rw [det_mul,order p hp]
    exact dvd_mul_left _ _
  rw [Ideal.span_singleton_le_iff_mem]
  exact Ideal.subset_span ⟨pencil p, (ht _).mpr ⟨1,(Matrix.one_mul _).symm⟩,order p hp⟩

end Involution

section Arithmetic
set_option maxHeartbeats 1000000
open ReciprocalSums.RayClassGroups ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower ReciprocalSums.OnePlace ReciprocalSums.Frobenius
open ReciprocalSums.DescentCohomology.First ReciprocalSums.DescentCohomology.Label ReciprocalSums.DescentCohomology.Tame
variable {K L : IntermediateField ℚ AA} [NumberField L]
    {θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic}
    {ρ : Γ K →* K.fixingSubgroup} {S : Finset ℕ} {i : AA ≃ₐ[K] Ω K}
    {m : K} {n N k : ℕ} {F : K →+* ℚ_[2]} {s : Γ K}
    {Q : OddPlaces L N → Ideal ZI} {g : OddPlaces L N → Γ K}
    {d : OddPlaces L N → OddPlaces L N}

abbrev Axis (L : IntermediateField ℚ AA) [NumberField L] (N : ℕ) :=
  Bool × OddPlaces L N

def sheet (d : OddPlaces L N → OddPlaces L N) : Axis L N → Axis L N :=
  fun j => (j.1, d j.2)

theorem sheet_sq (h : Function.Involutive d) : Function.Involutive (sheet d) := by
  rintro ⟨b,w⟩
  exact Prod.ext rfl (h w)

def code (h : Tests ρ (bit ρ θ) N F Q g) :
    (Bool → Strict ρ (bit ρ θ) N F) ≃ (Axis L N → ZMod 2) where
  toFun x j := value (x j.1) (g j.2)
  invFun y b := (Equiv.ofBijective _ h.2.1).symm (fun w => y (b,w))
  left_inv x := funext fun b => (Equiv.ofBijective _ h.2.1).symm_apply_apply (x b)
  right_inv y := funext fun j => congrFun
    ((Equiv.ofBijective _ h.2.1).apply_symm_apply (fun w => y (j.1,w))) j.2

theorem readout [Fintype (OddPlaces L N)] [DecidableEq (OddPlaces L N)]
    (h : Tests ρ (bit ρ θ) N F Q g)
    (hd : Deck s ρ (bit ρ θ) N F Q g d)
    (x : Bool → Strict ρ (bit ρ θ) N F) (j : Axis L N) :
    (pencil (sheet d) *ᵥ (fun t => C (code h x t))) j=
      shape ((x j.1).val.val.1 (g j.2)) (value (x j.1) (g j.2)) := by
  rw [line,←map_add]
  change C (value (x j.1) (g j.2)+value (x j.1) (g (d j.2))) +
    X*C (value (x j.1) (g j.2))=_
  rw [shape,(hd.2 _).2,←add_assoc,(by decide : ∀ a : ZMod 2, a+a=0) _,zero_add]

variable (hm : m≠0) (hl : m≠1)
    (hρ : Continuous ρ) (hθ : Visible K.fixingSubgroup S θ) (hk : k+1<2^n)

abbrev Actual (F : K →+* ℚ_[2]) (N : ℕ) :=
  Relative.H (Split.pull hm hl hρ hθ hk) (away ρ N) F

def readings (F : K →+* ℚ_[2]) (g : OddPlaces L N → Γ K) (y : Actual hm hl hρ hθ hk F N)
    (j : Axis L N) : PS :=
  ((Split.strict_split hm hl hρ hθ hk N F y j.1).val (g j.2))

theorem actual [Fintype (OddPlaces L N)] [DecidableEq (OddPlaces L N)]
    (he : Intertwines i ρ) (hn : 2≤n) (hN : N≠0)
    (hs : ReciprocalSums.ResidualRepresentations.divisors N⊆S) (hz : Separated ρ F)
    (h : Tests ρ (bit ρ θ) N F Q g) (hd : Deck s ρ (bit ρ θ) N F Q g d) :
    ∃ e : Actual hm hl hρ hθ hk F N ≃ (Axis L N → ZMod 2),
      ∀ y, readings hm hl hρ hθ hk F g y=measured (sheet d) k (e y) := by
  let e₀ := Split.strict_split hm hl hρ hθ hk N F
  let P := series (dir ρ θ n)
  have h₀ : ∀ σ, coeff 0 (P σ)=1 := fun _ => twist_zero _
  have h₁ : ∀ σ, coeff 1 (P σ)=bit ρ θ σ := shave_bit (by omega)
  let e₁ : Strict ρ (bit ρ θ) N F ≃ Scalar (k+1) P ρ N F :=
    Equiv.ofBijective (topPair k h₀ h₁) ⟨topPair_injective _ _ _,
      topPair_onto he hρ hθ hn hN hs hz k⟩
  let e₂ := Equiv.piCongrRight (fun _ : Bool => e₁.symm)
  refine ⟨(e₀.trans e₂).trans (code h),fun y => funext fun j => ?_⟩
  let x : Bool → Strict ρ (bit ρ θ) N F := e₂ (e₀ y)
  have hr : e₁ (x j.1)=e₀ y j.1 := e₁.apply_symm_apply _
  change (e₀ y j.1).val (g j.2)=measured (sheet d) k (code h x) j
  rw [←hr,measured,Pi.smul_apply,smul_eq_mul,readout h hd]
  rfl

theorem exact_rows [Fintype (OddPlaces L N)] [DecidableEq (OddPlaces L N)]
    (he : Intertwines i ρ) (hn : 2≤n) (hN : N≠0)
    (hs : ReciprocalSums.ResidualRepresentations.divisors N⊆S) (hz : Separated ρ F)
    (h : Tests ρ (bit ρ θ) N F Q g) (hd : Deck s ρ (bit ρ θ) N F Q g d)
    {U : Type} (B : Matrix U (Axis L N) PS) :
    (∀ y i', X^(k+2) ∣ (B *ᵥ readings hm hl hρ hθ hk F g y) i') ↔
      ∃ W : Matrix U (Axis L N) PS, B=W*pencil (sheet d) := by
  obtain ⟨e,hv⟩ := actual hm hl hρ hθ hk he hn hN hs hz h hd
  rw [←tested _ (sheet_sq hd.1) k B]
  constructor
  · intro hB v u
    obtain ⟨y,rfl⟩ := e.surjective v
    rw [←hv]
    exact hB y _
  intro hB y u
  rw [hv]
  exact hB _ _

end Arithmetic
end ReciprocalSums.DescentCohomology.Cycle
end
