import AstraOrderGenerator
import AstraTamePrime

/-!
# A global lower bound with actual support, without an odd class number

These are classes in the multiplicative group of the very same number
field.  When an extra place is admitted we minimize its positive order
among the enlarged S-units, *not* among elements supported at that one
place.  Hence a hidden square root cannot collapse the new coset even
when the ideal class number is even.
-/
set_option autoImplicit false
noncomputable section
namespace DotsCT.Support
open AstraScalar IsDedekindDomain Ideal UniqueFactorizationMonoid NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
abbrev Place (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

def ord (P : Place K) (x : Kˣ) : ℤ := -(P.valuationOfNeZero x).toAdd

theorem ord_mul (P : Place K) (x y : Kˣ) : ord P (x*y)=ord P x+ord P y := by
  simp only [ord,map_mul,toAdd_mul,neg_add]

def SU (S : Finset (Place K)) (x : Kˣ) : Prop :=
  ∀ P ∉ S, ord P x=0

def Source (S : Finset (Place K)) : Set (Classes K) :=
  { z | ∃ x : Kˣ, SU S x ∧ classMap K x=z }

theorem source_supported (S : Finset (Place K)) (x : Classes K)
    (hx : x∈Source S) : x∈supported K (S:Set (Place K)) := by
  obtain ⟨y,hy,rfl⟩ := hx
  intro P hP
  rw [val_mod_iff,show (P.valuationOfNeZero y).toAdd=0 from neg_eq_zero.mp (hy P hP)]
  exact dvd_zero _

theorem exists_supported (P : Place K) :
    ∃ x : Kˣ, SU {P} x ∧ 0<ord P x := by
  obtain ⟨y,hy⟩ := AstraQuadraticOrder.power_generator P.prime.ne_zero
  let x := AstraTame.unitOf K (AstraTame.generator_ne hy)
  have he (Q : Place K) : ord Q x=
      if Q=P then (Fintype.card (ClassGroup (𝓞 K)):ℤ) else 0 := by
    rw [ord,val_count Q (AstraTame.generator_ne hy) rfl,←hy,
      normalizedFactors_pow,normalizedFactors_irreducible P.prime.irreducible,
      normalize_eq,Multiset.count_nsmul]
    by_cases h : Q=P
    · subst Q
      simp
    have hh : Q.asIdeal≠P.asIdeal := fun e => h (HeightOneSpectrum.ext e)
    simp [h,hh]
  refine ⟨x,fun Q hQ => ?_,?_⟩
  · rw [he,ite_eq_right (by simpa using hQ)]
  rw [he,ite_eq_left rfl]
  exact_mod_cast Fintype.card_pos

theorem least (S : Finset (Place K)) (P : Place K) :
    ∃ x : Kˣ, SU (insert P S) x ∧ 0<ord P x ∧
      ∀ y : Kˣ, SU (insert P S) y → 0<ord P y → ord P x≤ord P y := by
  let L (n : ℕ) := ∃ x : Kˣ, SU (insert P S) x ∧ 0<ord P x ∧ (ord P x).toNat=n
  have hl : ∃ n, L n := by
    obtain ⟨x,hx,hpos⟩ := exists_supported P
    refine ⟨_,x,?_,hpos,rfl⟩
    exact fun Q hQ => hx Q (fun h => hQ (Finset.mem_insert.mpr
      (Or.inl (Finset.mem_singleton.mp h))))
  obtain ⟨x,hx,hpos,he⟩ := Nat.find_spec hl
  refine ⟨x,hx,hpos,fun y hy hp => ?_⟩
  have hu := Nat.find_min' hl (show L (ord P y).toNat from ⟨y,hy,hp,rfl⟩)
  omega

theorem new_coset (S : Finset (Place K)) (P : Place K) (hp : P∉S) :
    ∃ z ∈ Source (insert P S), ∀ x ∈ Source S, z*x∉Source S := by
  obtain ⟨z,hz,hpos,hm⟩ := least S P
  refine ⟨classMap K z,⟨z,hz,rfl⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have hh : classMap K (y⁻¹ * (z*x))=1 := by rw [map_mul,map_inv,map_mul,he,inv_mul_cancel]
  obtain ⟨w,hw⟩ := (QuotientGroup.eq_one_iff _).mp hh
  have eq : z*x=y*(w*w) := by
    have h : w*w=y⁻¹*(z*x) := (pow_two w).symm.trans hw
    rw [h,mul_inv_cancel_left]
  have ho (Q : Place K) : ord Q z + ord Q x=ord Q y+(ord Q w+ord Q w) := by
    rw [←ord_mul,eq,ord_mul,ord_mul]
  have hw' : SU (insert P S) w := by
    intro Q hQ
    have hQS : Q ∉ S := fun h => hQ (Finset.mem_insert_of_mem h)
    have hd := ho Q
    rw [hz Q hQ,hx Q hQS,hy Q hQS] at hd
    omega
  have hd := ho P
  rw [hx P hp,hy P hp] at hd
  have := hm w hw' (by omega)
  omega

theorem double {S : Finset (Place K)} {P : Place K} (hP : P∉S)
    (V : Finset (Classes K)) (hv : (V:Set (Classes K))⊆Source S) :
    ∃ W : Finset (Classes K), W.card=V.card*2 ∧ (W:Set (Classes K))⊆Source (insert P S) := by
  obtain ⟨z,hz,hn⟩ := new_coset S P hP
  let W := V.image (z*·)
  have hi : Function.Injective (fun x : Classes K => z*x) := by
    intro x y h
    have hu := congrArg (fun t : Classes K => z⁻¹*t) h
    exact (inv_mul_cancel_left z x).symm.trans (hu.trans (inv_mul_cancel_left z y))
  have hw : W.card=V.card := Finset.card_image_of_injective _ hi
  have hd : Disjoint V W := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,hyV,hxy⟩ := Finset.mem_image.mp (show x∈V.image (fun t : Classes K => z*t) from hy)
    apply hn _ (hv hyV)
    exact (show z*y=x from hxy).symm ▸ hv hx
  refine ⟨V∪W,by rw [Finset.card_union_of_disjoint hd,hw,mul_two],?_⟩
  intro x hx
  have h₀ : Source S⊆Source (insert P S) := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨y,fun Q hQ => hy Q (fun h => hQ (Finset.mem_insert_of_mem h)),rfl⟩
  rcases Finset.mem_union.mp hx with h|h
  · exact h₀ (hv h)
  obtain ⟨w,hwV,hxw⟩ := Finset.mem_image.mp (show x∈V.image (fun t : Classes K => z*t) from h)
  rw [←show z*w=x from hxw]
  obtain ⟨u,hu,rfl⟩ := hz
  obtain ⟨v,hv',rfl⟩ := h₀ (hv hwV)
  exact ⟨u*v,fun Q hQ => by rw [ord_mul,hu Q hQ,hv' Q hQ,add_zero],map_mul _ _ _⟩

open NumberField.Units

theorem nonsquare (K : Type) [Field K] [NumberField K] :
    ∃ z : torsion K, ∀ w : torsion K, w^2≠z := by
  by_contra! h
  have hi := Finite.injective_iff_surjective.mpr
    (show Function.Surjective (fun w : torsion K => w^2) from h)
  let e := (⟨-1, neg_one_mem_torsion⟩ : torsion K)
  have he : e = 1 := hi (show e^2=(1:torsion K)^2 by
    apply Subtype.ext
    change (-1 : (𝓞 K)ˣ)^2=1^2
    simp)
  have he' : (-1 : 𝓞 K)=1 := congrArg (fun w : torsion K => ((w:(𝓞 K)ˣ):𝓞 K)) he
  exact absurd he' (by norm_num)

abbrev Code (K : Type) [Field K] [NumberField K] :=
  Bool × (Fin (NumberField.Units.rank K) → Bool)

def readCode (z : torsion K) (x : Code K) : torsion K × (Fin (NumberField.Units.rank K) → ℤ) :=
  (if x.1 then z else 1, fun i => if x.2 i then 1 else 0)

def rep (y : torsion K × (Fin (NumberField.Units.rank K) → ℤ)) : (𝓞 K)ˣ :=
  (y.1 : (𝓞 K)ˣ) * ∏ i, (fundSystem K i) ^ (y.2 i)

theorem rep_inj : Function.Injective (rep (K:=K)) := by
  intro x y hx
  exact (exist_unique_eq_mul_prod K (rep x)).unique rfl hx

theorem rep_mul (p q : torsion K × (Fin (NumberField.Units.rank K) → ℤ)) :
    rep p * (rep q)^2=rep (p.1*q.1^2,fun i => p.2 i+2*q.2 i) := by
  simp only [rep,Subgroup.coe_mul,
    zpow_add,two_mul,Finset.prod_mul_distrib,pow_two]
  ac_rfl

def code (z : torsion K) (x : Code K) : (𝓞 K)ˣ := rep (readCode z x)

def toField (K : Type) [Field K] [NumberField K] : (𝓞 K)ˣ →* Kˣ :=
  Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K)

def stamp (z : torsion K) (x : Code K) : Classes K :=
  classMap K (toField K (code z x))

theorem code_mul {z : torsion K} (hz : ∀ w : torsion K, w^2≠z)
    {x y : Code K} {u : (𝓞 K)ˣ} (hh : code z x * u^2=code z y) :
    x=y := by
  obtain ⟨p,hp,_⟩ := exist_unique_eq_mul_prod K u
  have he := rep_inj (K:=K) ((rep_mul (readCode z x) p).symm.trans
    ((congrArg (fun w : (𝓞 K)ˣ => (code z x)*w^2) (show rep p=u from hp.symm)).trans hh))
  apply Prod.ext
  · have h : (if x.1 then z else 1)*p.1^2=(if y.1 then z else 1) := congrArg Prod.fst he
    cases hx : x.1 <;> cases hy : y.1 <;> try rfl
    · simp only [hx,hy,Bool.false_eq_true,ite_false,ite_true,one_mul] at h
      exact (hz _ h).elim
    · simp only [hx,hy,Bool.false_eq_true,ite_false,ite_true] at h
      have h' : z=(p.1^2)⁻¹ := eq_inv_of_mul_eq_one_left h
      exact (hz p.1⁻¹ ((inv_pow _ _).trans h'.symm)).elim
  funext i
  have h : (if x.2 i then (1:ℤ) else 0)+2*p.2 i=(if y.2 i then (1:ℤ) else 0) :=
    congrArg (fun t => t.2 i) he
  cases hx : x.2 i <;> cases hy : y.2 i <;> simp [hx,hy] at h ⊢ <;> omega

theorem stamp_inj {z : torsion K} (hz : ∀ w : torsion K, w^2≠z) :
    Function.Injective (stamp z) := by
  intro x y hxy
  let : Fact (0 < (2:ℕ)) := ⟨by decide⟩
  have h : (code z x)⁻¹ * code z y ∈
      (@selmerGroup.fromUnit (𝓞 K) _ _ K _ _ _ 2).ker := by
    apply Subtype.ext
    change classMap K (toField K ((code z x)⁻¹ * code z y))=1
    unfold stamp at hxy
    rw [map_mul,map_inv,map_mul,map_inv,hxy,inv_mul_cancel]
  rw [selmerGroup.fromUnit_ker] at h
  obtain ⟨u,hu⟩ := h
  apply code_mul hz (u:=u)
  rw [show u^2=(code z x)⁻¹*code z y from hu,mul_inv_cancel_left]

theorem many (K : Type) [Field K] [NumberField K] (S : Finset (Place K)) :
    ∃ W : Finset (Classes K), W.card=2^(NumberField.Units.rank K+1+S.card) ∧
      (W:Set (Classes K))⊆Source S := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨z,hz⟩ := nonsquare K
    refine ⟨Finset.univ.image (stamp z),?_,?_⟩
    · rw [Finset.card_image_of_injective _ (stamp_inj hz),Finset.card_univ]
      simp [Code,pow_succ,mul_comm]
    intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    refine ⟨toField K (code z y),?_,rfl⟩
    intro P _
    rw [ord,show P.valuationOfNeZero (toField K (code z y))=1 from
      P.valuation_of_unit_eq (K:=K) (code z y)]
    rfl
  | @insert P S hp ih =>
    obtain ⟨V,hc,hv⟩ := ih
    obtain ⟨W,hw,hw'⟩ := double hp V hv
    exact ⟨W,by rw [hw,hc,Finset.card_insert_of_notMem hp,←add_assoc,pow_succ],hw'⟩

theorem support_lower (K : Type) [Field K] [NumberField K] (S : Finset (Place K)) :
    ∃ W : Finset (Classes K), W.card=2^(Fintype.card (InfinitePlace K)+S.card) ∧
      ∀ x ∈ W, x∈supported K (S:Set (Place K)) := by
  obtain ⟨W,hw,hs⟩ := many K S
  refine ⟨W,?_,fun x hx => source_supported _ _ (hs hx)⟩
  have hp := Fintype.card_pos (α:=InfinitePlace K)
  rwa [NumberField.Units.rank,Nat.sub_add_cancel hp] at hw

end DotsCT.Support
#print axioms DotsCT.Support.new_coset
#print axioms DotsCT.Support.double
#print axioms DotsCT.Support.stamp_inj
#print axioms DotsCT.Support.many
#print axioms DotsCT.Support.support_lower
