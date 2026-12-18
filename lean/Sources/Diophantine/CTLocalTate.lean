import DotsCTKummer
import DotsTateMaps
import DotsDenominatorLimit
import DotsPointTate

/-!
# Localization at two on the actual covariant Tate modules

The group used here is exactly the kernel of the map from two-primary
cohomology to cohomology of the full geometric points.  Restriction uses
the existing compatible embeddings.  A rational point has the prescribed
local graph at EVERY finite denominator; the left hand map is not merely
an abstract linear map between spaces of dimensions at most one.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace DotsCT.LocalTwo
open DotsCurve DotsCurve.Center AstraSelmer AddCommGroup Module WeierstrassCurve
open scoped Classical TensorProduct
local notation "F" => ℚ_[2]
variable {m:F} {K:ℕ} {ε d:ℚ}

theorem is_primary (m:F) : TwoPrimary (image m) := by
  intro x
  obtain ⟨n,hn⟩ := primary_member x.val
  exact ⟨n,Subtype.ext hn⟩

scoped instance localModule (m:F) : Module ℤ_[2] (image m) :=
  primaryModule (is_primary m)

theorem local_tate (hm:m≠0) (hl:m≠1) (h4:(1-m).valuation=4) :
    Module.Finite ℤ_[2] (Tate (image m)) ∧ finrank ℤ_[2] (Tate (image m))=1 := by
  have h₂ := two_class hm hl h4
  let _ : Finite (byTwo (image m)).ker := Nat.finite_of_card_ne_zero (h₂.trans_ne (by decide))
  have hb (n:ℕ) : Finite (layer (image m) n) ∧ Nat.card (layer (image m) n)≤2^n := by
    simpa only [h₂] using layer_growth (image m) n
  obtain ⟨hf,hr⟩ := dual_two_corank (is_primary m) hb
  obtain ⟨e⟩ := dyadic_image hm hl h4
  obtain ⟨hfin,hR⟩ := tate_rank (S:=image m) (Or.inr ⟨e⟩)
  exact ⟨hfin,hR.trans (le_antisymm hr (dual_rank_infinite e))⟩

theorem local_line (L:Type*) [Field L] [Algebra ℤ_[2] L] (s:Sample K ε d) :
    FiniteDimensional L (RationalTate L (image (d:F))) ∧
    finrank L (RationalTate L (image (d:F)))=1 := by
  obtain ⟨hm,hl,h4⟩ := data s
  obtain ⟨hf,hr⟩ := local_tate hm hl h4
  let _ := tate_regular (S:=image (d:F))
  exact ⟨inferInstance,finrank_baseChange.trans hr⟩

/-- The graph of the 2^n denominator, in the direct-limit cohomology. -/
def Term (n:ℕ) (P:Points m) (x:image m) : Prop :=
  ∃ (R:Geom m) (f:primaryZ m), (2:ℕ)^n • R=emb m P ∧
    f.val=boundary m R ∧ primaryClass m f=x.val

variable {n:ℕ} {P Q:Points m} {x y:image m}

theorem term_exists (hm:m≠0) (hl:m≠1) (n:ℕ) (P:Points m) :
    ∃ x, Term n P x := by
  have hh (k:ℕ) : ∃ T:Geom m, (2:ℕ)^k • T=emb m P := by
    induction k with
    | zero => exact ⟨emb m P,by rw [pow_zero,one_smul]⟩
    | succ k ih =>
      obtain ⟨A,hA⟩ := ih
      obtain ⟨R,hR⟩ := geometric_half hm hl A
      exact ⟨R,by rw [pow_succ,mul_smul,two_smul,hR,hA]⟩
  obtain ⟨R,hR⟩ := hh n
  have hb : boundary m R ∈ primaryZ m :=
    mem_primaryComponent.mpr ⟨n,by rw [←map_nsmul,hR,emb_zero]⟩
  exact ⟨⟨primaryClass m ⟨_,hb⟩,cl_boundary _⟩,R,⟨_,hb⟩,hR,rfl,rfl⟩

theorem Term.sub (h:Term n P x) (g:Term n Q y) : Term n (P-Q) (x-y) := by
  obtain ⟨R,f,hR,hf,hx⟩ := h
  obtain ⟨T,z,hT,hz,hy⟩ := g
  refine ⟨R-T,f-z,by rw [smul_sub,hR,hT,map_sub],?_,?_⟩
  · change f.val-z.val=_
    rw [hf,hz,map_sub]
  rw [map_sub,hx,hy];rfl

theorem Term.zero (h:Term n P x) (hp:P=0) : x=0 := by
  obtain ⟨R,f,hR,hf,hx⟩ := h
  rw [hp,map_zero] at hR
  apply Subtype.ext
  change x.val=0
  rw [←hx,primaryClass_zero]
  exact ⟨R,mem_primaryComponent.mpr ⟨n,hR⟩,hf.symm⟩

theorem Term.unique (h:Term n P x) (g:Term n P y) : x=y :=
  sub_eq_zero.mp ((h.sub g).zero (sub_self _))

theorem Term.step (k:ℕ) (h:Term (n+k) P x) : Term n P ((2:ℕ)^k • x) := by
  obtain ⟨R,f,hR,hf,hx⟩ := h
  refine ⟨(2:ℕ)^k • R,(2:ℕ)^k • f,by rw [←mul_smul,←pow_add,hR],?_,?_⟩
  · change (2:ℕ)^k • f.val=_
    rw [hf,map_nsmul]
  rw [map_nsmul,hx];rfl

theorem Term.zero_iff (hm:m≠0) (hl:m≠1) (h4:(1-m).valuation=4) (h:Term n P x) :
    x=0 ↔ ∃ Q:Points m, (4:ℕ) • (P- (2:ℕ)^n • Q)=0 := by
  obtain ⟨R,f,hR,hf,hx⟩ := h
  rw [Subtype.ext_iff]
  change x.val=0 ↔ _
  rw [←hx,primaryClass_zero]
  constructor
  · rintro ⟨T,hT,hb⟩
    obtain ⟨Q,hQ⟩ := emb_of_boundary (R:=R-T) (by rw [map_sub,hb,hf,sub_self])
    obtain ⟨k,hk⟩ := mem_primaryComponent.mp hT
    refine ⟨Q,bounded hm hl h4 k _ ?_⟩
    apply emb_inj
    rw [map_nsmul,map_sub,map_nsmul,hQ,smul_sub _ R T,hR,sub_sub_cancel,
      ←mul_smul,mul_comm,mul_smul,hk,smul_zero,map_zero]
  rintro ⟨Q,hQ⟩
  refine ⟨R-emb m Q,mem_primaryComponent.mpr ⟨2+n,?_⟩,?_⟩
  · rw [pow_add,mul_smul,smul_sub,hR,←map_nsmul,←map_sub,←map_nsmul,
      show (2:ℕ)^2=4 by decide,hQ,map_zero]
  rw [map_sub,emb_zero,sub_zero,hf]

theorem point_exists (hm:m≠0) (hl:m≠1) (P:Points m) :
    ∃ g:Tate (image m), ∀ n, Term n P (g (dyadicModuleEquiv (denominator n))) := by
  choose a ha using fun n => term_exists hm hl n P
  have hz : a 0=0 := by
    obtain ⟨R,f,hR,hf,hx⟩ := ha 0
    rw [pow_zero,one_smul] at hR
    have he : f=0 := Subtype.ext (by rw [hf,hR,emb_zero];rfl)
    rw [he,map_zero] at hx
    exact Subtype.ext hx.symm
  obtain ⟨g,hg⟩ := lift_compatible a hz (fun n k => ((ha (n+k)).step k).unique (ha n))
  exact ⟨g,fun n=>by rw [hg]; exact ha n⟩

def linePoint (hm:m≠0) (hl:m≠1) : Points m →+ Tate (image m) :=
  let g := fun P => (point_exists hm hl P).choose
  let hg : ∀ P n, Term n P (g P (dyadicModuleEquiv (denominator n))) :=
    fun P => (point_exists hm hl P).choose_spec
  { toFun := g
    map_zero' := tate_ext (fun n => (hg 0 n).zero rfl)
    map_add' := fun P Q => tate_ext (fun n => sub_eq_iff_eq_add.mp
      (((hg (P+Q) n).sub (hg Q n)).unique (by rw [add_sub_cancel_right];exact hg P n))) }

theorem line_term (hm:m≠0) (hl:m≠1) (P:Points m) (n:ℕ) :
    Term n P (linePoint hm hl P (dyadicModuleEquiv (denominator n))) :=
  (point_exists hm hl P).choose_spec n

theorem line_zero (hm:m≠0) (hl:m≠1) (h4:(1-m).valuation=4) (P:Points m) :
    linePoint hm hl P=0 ↔ ∀ n:ℕ, ∃ Q:Points m, (4:ℕ) • (P-(2:ℕ)^n • Q)=0 := by
  constructor
  · intro he n
    exact (Term.zero_iff hm hl h4 (line_term hm hl P n)).mp (by rw [he];rfl)
  intro h
  exact tate_ext (fun n => (Term.zero_iff hm hl h4 (line_term hm hl P n)).mpr (h n))

def atTwo (d:ℚ) : Points d →+ Points (d:F) := pointHom (Rat.castHom F) rfl

theorem geom_atTwo (P:Points d) :
    mapGeom (Rat.castHom F) d (extendPoint d P)=emb (d:F) (atTwo d P) := by
  cases P with
  | zero => rfl
  | some x y h =>
    change Affine.Point.some (closureMap (Rat.castHom F) (ι ℚ x))
      (closureMap (Rat.castHom F) (ι ℚ y)) _ = Affine.Point.some (ι F (x:F)) (ι F (y:F)) _
    rw [Affine.Point.some.injEq]
    exact ⟨over_base (Rat.castHom F) x,over_base (Rat.castHom F) y⟩

def restrictZ (d:ℚ) : primaryZ d →+ primaryZ (d:F) where
  toFun z := ⟨resZ (Rat.castHom F) d z.val,by
    obtain ⟨k,hk⟩ := mem_primaryComponent.mp z.property
    exact mem_primaryComponent.mpr ⟨k,by rw [←map_nsmul,hk,map_zero]⟩⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ _ _)

def restrictH (d:ℚ) : primaryH d →+ primaryH (d:F) :=
  QuotientAddGroup.lift _ ((primaryClass (d:F)).comp (restrictZ d)) (by
    intro f hf
    obtain ⟨R,hR,hb⟩ := (primaryClass_zero f).mp ((QuotientAddGroup.eq_zero_iff f).mpr hf)
    obtain ⟨k,hk⟩ := mem_primaryComponent.mp hR
    refine (primaryClass_zero (restrictZ d f)).mpr
      ⟨mapGeom (Rat.castHom F) d R,mem_primaryComponent.mpr ⟨k,?_⟩,?_⟩
    · rw [←map_nsmul,hk,map_zero]
    change _=resZ (Rat.castHom F) d f.val
    rw [←hb,resZ_boundary];rfl)

theorem restrict_forget (x:primaryH d) :
    forgetPrimary (d:F) (restrictH d x)=resH (Rat.castHom F) d (forgetPrimary d x) := by
  obtain ⟨z,rfl⟩ := primaryClass_surjective x
  rfl

def locate (d:ℚ) : SelInf d →+ image (d:F) where
  toFun x := ⟨restrictH d x.val, by
    change forgetPrimary (d:F) (restrictH d x.val)=0
    rw [restrict_forget]
    exact ((selInf_mem x.val).mp x.property).2 2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ _ _)

theorem located {P:Points d} {x:SelInf d} (h:LevelGraph n P x.val) :
    Term n (atTwo d P) (locate d x) := by
  obtain ⟨R,f,hR,hf,hx⟩ := h
  refine ⟨mapGeom (Rat.castHom F) d R,restrictZ d f,?_,?_,?_⟩
  · rw [←map_nsmul,hR,geom_atTwo]
  · change resZ (Rat.castHom F) d f.val=_
    rw [hf,resZ_boundary];rfl
  change _=restrictH d x.val
  rw [←hx];rfl

theorem integral_square [AddGroup.FG (Points d)] (hd:d≠0) (hd':d≠1)
    (hm:(d:F)≠0) (hl:(d:F)≠1) (P:Points d) :
    tateMap (locate d) (pointTate hd hd' P)=linePoint hm hl (atTwo d P) := by
  apply tate_ext
  intro n
  change locate d (pointTate hd hd' P (dyadicModuleEquiv (denominator n)))=_
  rw [pointTate_level]
  exact (located (stageKummer_graph hd hd' n P).primary).unique (line_term _ _ _ _)

theorem scalar_square [AddGroup.FG (Points d)] (L:Type*) [Field L] [Algebra ℤ_[2] L]
    (hd:d≠0) (hd':d≠1) (hm:(d:F)≠0) (hl:(d:F)≠1) (P:Points d) :
    rationalMap L (locate d) (pointClass hd hd' L P)=
    (1:L) ⊗ₜ[ℤ_[2]] linePoint hm hl (atTwo d P) := by
  change rationalMap L (locate d) ((1:L) ⊗ₜ[ℤ_[2]] pointTate hd hd' P)=_
  rw [rationalMap_tmul]
  exact congrArg (fun g:Tate (image (d:F)) => (1:L) ⊗ₜ[ℤ_[2]] g)
    (integral_square hd hd' hm hl P)

end DotsCT.LocalTwo
#print axioms DotsCT.LocalTwo.local_tate
#print axioms DotsCT.LocalTwo.local_line
#print axioms DotsCT.LocalTwo.Term.zero_iff
#print axioms DotsCT.LocalTwo.line_zero
#print axioms DotsCT.LocalTwo.restrict_forget
#print axioms DotsCT.LocalTwo.located
#print axioms DotsCT.LocalTwo.integral_square
#print axioms DotsCT.LocalTwo.scalar_square
end