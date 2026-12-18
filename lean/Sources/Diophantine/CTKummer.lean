import DotsCTLocalTorsion
import DotsLayer
import AstraPower
import DotsCotype

/-!
# A single generator for the actual local Kummer line

For the given m, the genuine local subgroup in the cohomology of the
geometric 2-primary group is built using coboundaries. Its order-two
subgroup has exactly two elements. Geometric divisibility then forces it
to be the full dyadic group. No finite generation of Q₂-points is used.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace DotsCT.LocalTwo
open DotsCurve AddSubgroup AstraSelmer AddCommGroup
open scoped Classical

variable {A:Type} [AddCommGroup A]

abbrev stops (A:Type) [AddCommGroup A] : Prop :=
  ∀ P:A, (8:ℕ)•P=0 → (4:ℕ)•P=0

theorem local_index (h:stops A) (hk:Nat.card (byTwo A).ker=4)
    (h8:(byTwo A).range.index=8) : (layer A 2 ⊔ (byTwo A).range).index=2 := by
  let B:=layer A 2
  let _ : Finite (byTwo A).ker := Nat.finite_of_card_ne_zero (hk.trans_ne (by decide))
  let _ : Finite B := (layer_growth A 2).1
  have he : (byTwo A).range.addSubgroupOf B=(byTwo B).range := by
    ext x
    constructor
    · rintro ⟨P,hP⟩
      have hy : (4:ℕ) • ((2:ℕ) • P)=0 := by
        change (2:ℕ) • P=x.val at hP
        rw [hP]
        exact x.property
      rw [←mul_smul,show (4:ℕ)*2=8 by decide] at hy
      exact ⟨⟨P,h P hy⟩,Subtype.ext hP⟩
    rintro ⟨y,rfl⟩
    exact ⟨y.val,rfl⟩
  have hker : Nat.card (byTwo B).ker=4 := by
    let f : (byTwo B).ker → (byTwo A).ker := fun x =>
      ⟨x.val.val,congrArg Subtype.val (show byTwo B x.val=0 from x.property)⟩
    rw [←hk]
    refine Nat.card_eq_of_bijective f ⟨fun _ _ he => Subtype.ext (Subtype.ext
       (congrArg (fun z : (byTwo A).ker => z.val) he)),?_⟩
    intro y
    have hy : (2:ℕ) • y.val = 0 := y.property
    have ht : (4:ℕ) • y.val = 0 := by
      rw [show (4:ℕ)=2*2 by decide,mul_smul,hy,smul_zero]
    exact ⟨⟨⟨y.val,ht⟩,Subtype.ext hy⟩,rfl⟩
  have hr : (byTwo A).range.relIndex B=4 := by
    rw [relIndex,he,←hker]
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := (byTwo B).range))
    rw [index_mul_card,mul_comm,←index_ker,index_mul_card]
  rw [←relIndex_mul_index (show (byTwo A).range≤B ⊔ (byTwo A).range from le_sup_right),
    relIndex_sup_right,hr] at h8
  change (B ⊔ (byTwo A).range).index=2
  omega

local notation "F" => ℚ_[2]
abbrev image (m:F) := (forgetPrimary m).ker
variable {m:F} {K:ℕ} {ε m₀:ℚ}

def emb (m:F) : Points m →+ Geom m := pointHom (ι F) rfl

theorem emb_inj : Function.Injective (emb m) := onPoints_injective (ι F) rfl

theorem emb_zero (P:Points m) : boundary m (emb m P)=0 := by
  apply Subtype.ext
  funext σ
  exact sub_eq_zero.mpr (act_base σ P)

theorem emb_of_boundary {R:Geom m} (hr:boundary m R=0) :
    ∃ P, emb m P=R := by
  apply (act_fixed R).mp
  intro σ
  exact sub_eq_zero.mp (congrFun (congrArg Subtype.val hr) σ)

theorem coboundary (x:image m) :
    ∃ (R:Geom m) (f:primaryZ m), f.val=boundary m R ∧ primaryClass m f=x.val := by
  obtain ⟨f,hf⟩ := primaryClass_surjective x.val
  have hz : forgetPrimary m x.val=0 := x.property
  rw [←hf,forget_class,cl_zero_iff] at hz
  obtain ⟨R,hR⟩ := hz
  exact ⟨R,f,Subtype.ext (funext (fun σ=>(hR σ).symm)),hf⟩

theorem halves (hm:m≠0) (hl:m≠1) :
    Function.Surjective (byTwo (image m)) := by
  intro x
  obtain ⟨R,f,hf,hx⟩ := coboundary x
  obtain ⟨T,hT⟩ := geometric_half hm hl R
  obtain ⟨n,hn⟩ := mem_primaryComponent.mp f.property
  have hb : boundary m T ∈ primaryZ m := by
    apply mem_primaryComponent.mpr
    exact ⟨n+1,by rw [pow_succ,mul_smul,two_smul,←map_add,hT,←hf,hn]⟩
  let g:primaryZ m := ⟨_,hb⟩
  have hg : g+g=f := Subtype.ext (show boundary m T+boundary m T=f.val by
    rw [←map_add,hT,hf])
  refine ⟨⟨primaryClass m g,?_⟩,Subtype.ext ?_⟩
  · change cl m (boundary m T)=0
    exact cl_boundary _
  change (2:ℕ) • primaryClass m g=x.val
  rw [two_smul,←map_add,hg,hx]

def Graph (P:Points m) (x:image m) : Prop :=
  ∃ (R:Geom m) (f:primaryZ m), R+R=emb m P ∧ f.val=boundary m R ∧ primaryClass m f=x.val

variable {P Q:Points m} {x y:image m}

theorem graph_exists (hm:m≠0) (hl:m≠1) (P:Points m) : ∃ x, Graph P x := by
  obtain ⟨R,hR⟩ := geometric_half hm hl (emb m P)
  have hb : boundary m R ∈ primaryZ m :=
    mem_primaryComponent.mpr ⟨1,by rw [pow_one,two_smul,←map_add,hR,emb_zero]⟩
  exact ⟨⟨primaryClass m ⟨_,hb⟩,cl_boundary _⟩,R,⟨_,hb⟩,hR,rfl,rfl⟩

theorem Graph.sub (h:Graph P x) (g:Graph Q y) : Graph (P-Q) (x-y) := by
  obtain ⟨R,f,hR,hf,hx⟩ := h
  obtain ⟨T,z,hT,hz,hy⟩ := g
  refine ⟨R-T,f-z,?_,?_,?_⟩
  · rw [map_sub,←hR,←hT];abel
  · change f.val-z.val=_
    rw [hf,hz,map_sub]
  rw [map_sub,hx,hy];rfl

theorem Graph.zero (h:Graph P x) (hp:P=0) : x=0 := by
  obtain ⟨R,f,hR,hf,hx⟩ := h
  rw [hp,map_zero] at hR
  apply Subtype.ext
  change x.val=0
  rw [←hx,primaryClass_zero]
  exact ⟨R,mem_primaryComponent.mpr ⟨1,by rw [pow_one,two_smul,hR]⟩,hf.symm⟩

theorem Graph.unique (h:Graph P x) (g:Graph P y) : x=y :=
  sub_eq_zero.mp ((h.sub g).zero (sub_self _))

def pull (hm:m≠0) (hl:m≠1) : Points m →+ image m :=
  let g := fun P => (graph_exists hm hl P).choose
  let hg : ∀ P, Graph P (g P) := fun P => (graph_exists hm hl P).choose_spec
  { toFun := g
    map_zero' := (hg 0).zero rfl
    map_add' := fun P Q => sub_eq_iff_eq_add.mp
      (((hg (P+Q)).sub (hg Q)).unique (by rw [add_sub_cancel_right];exact hg P)) }

theorem pulled (hm:m≠0) (hl:m≠1) (P:Points m) : Graph P (pull hm hl P) :=
  (graph_exists hm hl P).choose_spec

theorem pull_ker (hm:m≠0) (hl:m≠1) (h4:(1-m).valuation=4) :
    (pull hm hl).ker=layer (Points m) 2 ⊔ (byTwo (Points m)).range := by
  ext P
  obtain ⟨R,f,hR,hf,hx⟩ := pulled hm hl P
  rw [AddMonoidHom.mem_ker,Subtype.ext_iff]
  change (pull hm hl P).val=0 ↔ _
  rw [←hx,primaryClass_zero]
  constructor
  · rintro ⟨T,hT,hb⟩
    obtain ⟨Q,hQ⟩ := emb_of_boundary (R:=R-T) (by rw [map_sub,hb,hf,sub_self])
    obtain ⟨k,hk⟩ := mem_primaryComponent.mp hT
    have hq : (2:ℕ)^k • (P-(Q+Q))=0 := by
      apply emb_inj
      rw [map_nsmul,map_sub,map_add,hQ,←hR,
        show R+R-(R-T+(R-T))=T+T by abel,smul_add,hk,add_zero,map_zero]
    exact AddSubgroup.mem_sup.mpr ⟨P-(Q+Q),bounded hm hl h4 k _ hq,
      Q+Q,⟨Q,two_smul ℕ Q⟩,sub_add_cancel _ _⟩
  intro h
  obtain ⟨T,hT,_,⟨Q,rfl⟩,rfl⟩ := AddSubgroup.mem_sup.mp h
  have he : (2:ℕ) • (R-emb m Q)=emb m T := by
    change R+R = emb m (T+(2:ℕ)•Q) at hR
    rw [smul_sub,two_smul,hR,map_add,map_nsmul,add_sub_cancel_right]
  refine ⟨R-emb m Q,mem_primaryComponent.mpr ⟨2+1,?_⟩,?_⟩
  · rw [pow_succ,mul_smul,he,←map_nsmul,show (2:ℕ)^2 • T=0 from hT,map_zero]
  rw [map_sub,emb_zero,sub_zero,hf]

theorem pull_range (hm:m≠0) (hl:m≠1) :
    (pull hm hl).range=(byTwo (image m)).ker := by
  ext x
  constructor
  · rintro ⟨P,rfl⟩
    obtain ⟨R,f,hR,hf,hx⟩ := pulled hm hl P
    have hf' : f+f=0 := Subtype.ext (show f.val+f.val=0 by
      rw [hf,←map_add,hR,emb_zero])
    rw [AddMonoidHom.mem_ker]
    apply Subtype.ext
    change (2:ℕ) • (pull hm hl P).val=0
    rw [two_smul,←hx,←map_add,hf',map_zero]
  intro h
  obtain ⟨R,f,hf,hx⟩ := coboundary x
  have he : primaryClass m (f+f)=0 := by
    rw [map_add,hx]
    exact congrArg Subtype.val (show x+x=0 from (two_smul ℕ x).symm.trans h)
  obtain ⟨T,hT,hb⟩ := (primaryClass_zero _).mp he
  change boundary m T=f.val+f.val at hb
  obtain ⟨Z,hZ⟩ := geometric_half hm hl T
  obtain ⟨d,hD⟩ := mem_primaryComponent.mp hT
  have hz : Z ∈ primaryComponent (Geom m) 2 :=
    mem_primaryComponent.mpr ⟨d+1,by rw [pow_succ,mul_smul,two_smul,hZ,hD]⟩
  have hg : boundary m Z ∈ primaryZ m :=
    mem_primaryComponent.mpr ⟨d+1,by rw [←map_nsmul,pow_succ,mul_smul,two_smul,hZ,hD,map_zero]⟩
  let z:primaryZ m := ⟨_,hg⟩
  have hc : primaryClass m z=0 := (primaryClass_zero z).mpr ⟨Z,hz,rfl⟩
  obtain ⟨P,hP⟩ := emb_of_boundary (m:=m) (R:=(R+R)-T)
    (by rw [map_sub,map_add,hb,hf,sub_self])
  refine ⟨P,(pulled hm hl P).unique ⟨R-Z,f-z,?_,?_,?_⟩⟩
  · rw [hP,←hZ];abel
  · change f.val-boundary m Z=_
    rw [hf,map_sub]
  rw [map_sub,hx,hc,sub_zero]

theorem two_class (hm:m≠0) (hl:m≠1) (h4:(1-m).valuation=4) :
    Nat.card (byTwo (image m)).ker=2 := by
  have hk : Nat.card (byTwo (Points m)).ker=4 := by
    let e : (byTwo (Points m)).ker ≃ {P:Points m // P+P=0} :=
      { toFun := fun x => ⟨x.val, (two_smul ℕ x.val).symm.trans x.property⟩
        invFun := fun x => ⟨x.val, (two_smul ℕ x.val).trans x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans (AstraSelmer.torsion_card hm hl)
  rw [←pull_range hm hl,←index_ker,pull_ker hm hl h4]
  exact local_index (no_eight hm hl h4) hk (eight hm hl h4)

theorem dyadic_image (hm:m≠0) (hl:m≠1) (h4:(1-m).valuation=4) :
    Nonempty (image m ≃+ DotsCurve.Dyadic) := by
  have h₂ := two_class hm hl h4
  let _ : Finite (byTwo (image m)).ker := Nat.finite_of_card_ne_zero (h₂.trans_ne (by decide))
  have hp : TwoPrimary (image m) := by
    intro x
    obtain ⟨n,hn⟩ := primary_member x.val
    exact ⟨n,Subtype.ext hn⟩
  rcases dyadic_dichotomy hp h₂.le with h|h
  · have hi := Finite.injective_iff_surjective.mpr (halves hm hl)
    have hz : (byTwo (image m)).ker=⊥ := AddMonoidHom.ker_eq_bot _ hi
    rw [hz] at h₂
    simp at h₂
  exact h

theorem sample_kummer (s:Sample K ε m₀) :
    Nonempty ((forgetPrimary (m₀:F)).ker ≃+ DotsCurve.Dyadic) :=
  let h := data s
  dyadic_image h.1 h.2.1 h.2.2

end DotsCT.LocalTwo
#print axioms DotsCT.LocalTwo.local_index
#print axioms DotsCT.LocalTwo.halves
#print axioms DotsCT.LocalTwo.pull_ker
#print axioms DotsCT.LocalTwo.pull_range
#print axioms DotsCT.LocalTwo.two_class
#print axioms DotsCT.LocalTwo.dyadic_image
#print axioms DotsCT.LocalTwo.sample_kummer
end