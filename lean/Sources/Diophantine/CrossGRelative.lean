import DotsCrossGArtin

/-!
# The two-term definition of strict H¹, at actual Artin precision

The second slot is a genuine local trivialization. The relation is
simultaneous change by a global coboundary and the same correction in
that slot, not division by the image of all local invariants. No
finiteness assertion on Galois groups is used.
-/
set_option autoImplicit false
noncomputable section
namespace DotsLift.CrossPrime.Triad.Relative
open AstraSelmer (Γ resGal)
open G5.AstraOnePlace Filter DotsCurve.Tower DotsLift.CrossPrime.Triad.Artin
open scoped Classical Topology

variable {K : Type} [Field K] {m D : K} {a b n h : ℕ}
  {I : Set (Γ K)} {F : K →+* ℚ_[2]}

section Fib
variable {M : Type} [AddCommGroup M] (A : Γ K →* Module.End ℤ M)
abbrev Pairs (K : Type) [Field K] (M : Type) := (Γ K → M) × M

def cycles (I : Set (Γ K)) (F : K →+* ℚ_[2]) : AddSubgroup (Pairs K M) where
  carrier := {x | Loc x.1 ∧
    (∀ σ τ, x.1 (σ*τ)=x.1 σ + A σ (x.1 τ)) ∧
    (∀ τ ∈ I, x.1 τ=0) ∧
    ∀ σ, x.1 (resGal F σ)=A (resGal F σ) x.2-x.2}
  zero_mem' := by
    refine ⟨fun _ => Eventually.of_forall (fun _ => rfl),?_,?_,?_⟩ <;> simp
  add_mem' := by
    rintro x y ⟨hx,cx,ix,fx⟩ ⟨hy,cy,iy,fy⟩
    refine ⟨fun σ => ?_,fun σ τ => ?_,fun σ hi => ?_,fun σ => ?_⟩
    · filter_upwards [hx σ,hy σ] with τ e e'
      exact congrArg₂ (·+·) e e'
    · simp only [Prod.fst_add,Pi.add_apply,cx,cy,map_add]
      abel
    · simp only [Prod.fst_add,Pi.add_apply,ix σ hi,iy σ hi,zero_add]
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,fx,fy,map_add]
    abel
  neg_mem' := by
    rintro x ⟨hx,cx,ix,fx⟩
    refine ⟨fun σ => ?_,fun σ τ => ?_,fun σ hi => ?_,fun σ => ?_⟩
    · filter_upwards [hx σ] with τ e
      exact congrArg Neg.neg e
    · simp only [Prod.fst_neg,Pi.neg_apply,cx,map_neg]
      abel
    · simp only [Prod.fst_neg,Pi.neg_apply,ix σ hi,neg_zero]
    simp only [Prod.fst_neg,Prod.snd_neg,Pi.neg_apply,fx,map_neg]
    abel

def boundary : M →+ Pairs K M where
  toFun b := (fun σ => A σ b-b,b)
  map_zero' := Prod.ext (funext fun _ => by simp) rfl
  map_add' b c := Prod.ext (funext fun σ => by
    change A σ (b+c)-(b+c)=A σ b-b+(A σ c-c)
    rw [map_add,sub_add_sub_comm]) rfl

abbrev H (I : Set (Γ K)) (F : K →+* ℚ_[2]) :=
  (cycles A I F) ⧸ ((boundary A).range.addSubgroupOf (cycles A I F))

theorem coboundary (hA : ∀ b, Loc (fun σ => A σ b))
    (hI : ∀ σ ∈ I, A σ=1) : (boundary A).range ≤ cycles A I F := by
  rintro _ ⟨b,rfl⟩
  refine ⟨fun σ => ?_,fun σ τ => ?_,fun σ hi => ?_,fun σ => rfl⟩
  · filter_upwards [hA b σ] with τ ht
    exact congrArg (·-b) ht
  · change A (σ*τ) b-b=A σ b-b + A σ (A τ b-b)
    rw [map_mul,mul_apply_eq_comp,map_sub]
    abel
  change A σ b-b=0
  rw [hI σ hi]
  exact sub_self _

end Fib

theorem near {c : Γ K → Artin.Slot m D a b n}
    (hc : ∀ i j, Loc (fun σ => (c σ).val i j)) : Loc c := by
  intro σ
  have hh : ∀ᶠ τ in 𝓝 σ, ∀ i : Fin (b+1), ∀ j : Fin (n+1),
      (c τ).val i j=(c σ).val i j :=
    eventually_all.mpr (fun i => eventually_all.mpr (fun j => hc i j σ))
  filter_upwards [hh] with τ ht
  apply Subtype.ext
  funext i j
  by_cases e : b < i ∨ n < j
  · rw [(c τ).property.2 i j e,(c σ).property.2 i j e]
  exact ht ⟨i,by omega⟩ ⟨j,by omega⟩

theorem geom_local (P : Geom m D) : Loc (fun σ => act m D σ P) := by
  intro σ
  have hc : Tendsto (fun τ : Γ K => σ⁻¹ * τ) (𝓝 σ) (𝓝 1) := by
    have h : Continuous (fun τ : Γ K => σ⁻¹ * τ) := by fun_prop
    simpa only [ContinuousAt,inv_mul_cancel] using h.continuousAt (x:=σ)
  filter_upwards [hc.eventually (act_stabilizer P)] with τ ht
  have he := act_mul σ (σ⁻¹ * τ) P
  rwa [mul_inv_cancel_left,ht] at he

variable (ξ ζ : Γ K →* Digit h) (hh : a+(b+1)≤h) (hn : a+(n+1)≤h)

theorem digit_local (hx : Continuous ξ) : Loc ξ := fun σ =>
  hx.continuousAt.eventually ((isOpen_discrete ({ξ σ}:Set (Digit h))).eventually_mem
    (Set.mem_singleton _))

theorem orbit_local (hx : Continuous ξ) (hy : Continuous ζ)
    (x : Artin.Slot m D a b n) : Loc (fun σ => orbit ξ ζ hh hn σ x) := by
  have ha : Loc (fun σ => σact σ x) := near (fun i j => geom_local (x.val i j))
  intro σ
  filter_upwards [digit_local ξ hx σ,digit_local ζ hy σ,ha σ] with τ e f hτ
  change ((1+S)^project ξ τ) (((1+W)^project ζ τ) (σact τ x)) =
    ((1+S)^project ξ σ) (((1+W)^project ζ σ) (σact σ x))
  simp only [DotsLift.CrossPrime.Triad.Artin.project,e,f,hτ]

abbrev Leaf (m D : K) (ξ ζ : Γ K →* Digit h)
    (I : Set (Γ K)) (F : K →+* ℚ_[2]) (a b n : ℕ) :=
  Strict m D (project ξ) (project ζ) I F a b n

def asSlot (x : Leaf m D ξ ζ I F a b n) (σ : Γ K) : Artin.Slot m D a b n :=
  ⟨x.val σ, x.property.1 σ,x.property.2.1 σ⟩

def straight : Leaf m D ξ ζ I F a b n →+ cycles (orbit (m:=m) (D:=D) ξ ζ hh hn) I F where
  toFun x := ⟨(asSlot ξ ζ x,0),by
    obtain ⟨_,_,hl,hi,hf,hc⟩ := x.property
    refine ⟨near (c:=asSlot ξ ζ x) hl,fun σ τ => ?_,fun σ hi' => Subtype.ext (hi σ hi'),fun σ => ?_⟩
    · apply Subtype.ext
      exact (hc σ τ).trans (congrArg (x.val σ+·) (orbit_apply ξ ζ hh hn σ
        (asSlot ξ ζ x τ)).symm)
    change asSlot ξ ζ x (resGal F σ) = orbit ξ ζ hh hn (resGal F σ) 0-0
    rw [map_zero,sub_zero]
    exact Subtype.ext (hf σ)⟩
  map_zero' := rfl
  map_add' _ _ := Subtype.ext (Prod.ext rfl (zero_add _).symm)

def represent : Leaf m D ξ ζ I F a b n →+ H (orbit (m:=m) (D:=D) ξ ζ hh hn) I F :=
  (QuotientAddGroup.mk' _).comp (straight ξ ζ hh hn)

theorem inject (x : Leaf m D ξ ζ I F a b n) (hx : represent ξ ζ hh hn x=0) :
    x=0 := by
  change QuotientAddGroup.mk (straight ξ ζ hh hn x) = (0:H (orbit (m:=m) (D:=D) ξ ζ hh hn) I F) at hx
  rw [QuotientAddGroup.eq_zero_iff] at hx
  obtain ⟨v,hv⟩ := hx
  have hv0 : v=0 := congrArg Prod.snd hv
  rw [hv0,map_zero] at hv
  apply Subtype.ext
  funext σ
  exact congrArg (fun y : Pairs K (Artin.Slot m D a b n) => (y.1 σ).val) hv.symm

theorem onto (hx : Continuous ξ) (hy : Continuous ζ)
    (hI : ∀ σ ∈ I, (orbit ξ ζ hh hn σ : EndSlot m D a b n)=1) :
    Function.Surjective (represent (m:=m) (D:=D) (I:=I) (F:=F) ξ ζ hh hn) := by
  intro y
  refine QuotientAddGroup.induction_on y ?_
  intro x
  let A := (orbit ξ ζ hh hn : Γ K →* EndSlot m D a b n)
  let B := boundary A x.val.2
  have hB : B∈cycles A I F := coboundary A (orbit_local ξ ζ hh hn hx hy) hI
    (show B∈(boundary A).range from ⟨x.val.2,rfl⟩)
  let z := x.val-B
  have hz : z∈cycles A I F := (cycles A I F).sub_mem x.property hB
  have hz0 : z.2=0 := sub_self _
  let c := fun σ => (z.1 σ).val
  have hc : c∈rows m D (project ξ) (project ζ) I F a b n := by
    refine ⟨fun σ => (z.1 σ).property.1,fun σ => (z.1 σ).property.2,fun i j σ => ?_,
      fun σ hi => ?_,fun σ => ?_,fun σ τ => ?_⟩
    · filter_upwards [hz.1 σ] with τ ht
      exact congrArg (fun t : Artin.Slot m D a b n => t.val i j) ht
    · exact congrArg Subtype.val (hz.2.2.1 σ hi)
    · have h := hz.2.2.2 σ
      rw [hz0,map_zero,sub_zero] at h
      exact congrArg Subtype.val h
    exact (congrArg Subtype.val (hz.2.1 σ τ)).trans
      (congrArg ((z.1 σ).val+·) (orbit_apply ξ ζ hh hn σ (z.1 τ)))
  let w : Leaf m D ξ ζ I F a b n := ⟨c,hc⟩
  refine ⟨w,Eq.symm (sub_eq_zero.mp ?_)⟩
  change QuotientAddGroup.mk x - QuotientAddGroup.mk (straight ξ ζ hh hn w)=
    (0 : H A I F)
  rw [←QuotientAddGroup.mk_sub,QuotientAddGroup.eq_zero_iff]
  refine ⟨x.val.2,?_⟩
  change B=x.val-(straight ξ ζ hh hn w).val
  have hw : (straight ξ ζ hh hn w).val=z := Prod.ext rfl hz0.symm
  rw [hw]
  exact (sub_sub_cancel x.val B).symm

def normalize (hx : Continuous ξ) (hy : Continuous ζ)
    (hI : ∀ σ ∈ I, (orbit ξ ζ hh hn σ : EndSlot m D a b n)=1) :
    Leaf m D ξ ζ I F a b n ≃+ H (orbit (m:=m) (D:=D) ξ ζ hh hn) I F :=
  AddEquiv.ofBijective (represent ξ ζ hh hn)
    ⟨(injective_iff_map_eq_zero _).mpr (inject ξ ζ hh hn),onto ξ ζ hh hn hx hy hI⟩

end DotsLift.CrossPrime.Triad.Relative
#print axioms DotsLift.CrossPrime.Triad.Relative.coboundary
#print axioms DotsLift.CrossPrime.Triad.Relative.orbit_local
#print axioms DotsLift.CrossPrime.Triad.Relative.inject
#print axioms DotsLift.CrossPrime.Triad.Relative.onto
#print axioms DotsLift.CrossPrime.Triad.Relative.normalize