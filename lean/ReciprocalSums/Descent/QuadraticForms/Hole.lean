import ReciprocalSums.Descent.QuadraticForms.Relative
import ReciprocalSums.Descent.QuadraticForms.Germ
import ReciprocalSums.Diophantine.AllEmbeddings

/-! One missing place means one double coset. At a quadratic step
nontrivial on that local group the double coset is unchanged. If the
local finite image is trivial, every member of the double coset is
already split. No exceptional place is duplicated in either case. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.Selmer Filter IntermediateField Fibre
open scoped Classical Topology

abbrev site (p:ℕ) [Fact p.Prime]:Site:=some ⟨p,Fact.out⟩
abbrev dyad:Site:=site 2

def missing (H:Subgroup G) (a:G) (v:Site) (b:G) : Prop :=
  v=dyad ∧ ∃t∈H,∃s:Γ (atSite dyad),b=t*a*resGal (placeMap dyad) s

def localCopy (H:Subgroup G) (v:Site) (a:G) : View (atSite v) (fixedField H) :=
  (onFixed H v a).toRatAlgHom

theorem copy_eq (H:Subgroup G) (v:Site) (a:G) :
    hull (localCopy H v a)=generated H v a:=(generated_range _ _).symm

theorem exhaust {H:Subgroup G} (v:Site) (x:View (atSite v) (fixedField H)) :
    ∃a:G,localCopy H v a=x:=by
  obtain ⟨a,ha⟩:=embeddings_exhausted v x.toRingHom
  exact ⟨a,AlgHom.ext fun z=>DFunLike.congr_fun ha z⟩

variable {H J:Subgroup G} {a b:G} {c:Function2} {q r:G→Scalar} {x y:Ω ℚ}

theorem same_corner (h:missing H a dyad b) :
    spot (localCopy H dyad b)=spot (localCopy H dyad a):=by
  obtain ⟨_,t,ht,s,rfl⟩:=h
  apply same.mpr
  refine ⟨s,?_⟩
  intro z
  have he:t⁻¹ z.val=z.val:=(mem_fixedField_iff H _).mp z.property _ (H.inv_mem ht)
  change s (atRoot dyad (t*a*resGal (placeMap dyad) s) z.val)=atRoot dyad a z.val
  simp only [atRoot,mul_inv_rev,AlgEquiv.mul_apply,he]
  rw [←over_act,←AlgEquiv.mul_apply,mul_inv_cancel]
  rfl

theorem keep_corner (hq:IsBit H q) {s:Γ (atSite dyad)}
    (hs:s∈decomp H dyad a) (he:q (twistedRes dyad a s)=1) :
    ∀v b,missing H a v b→missing (cut hq) a v b:=by
  rintro _ _ ⟨rfl,t,ht,u,rfl⟩
  refine ⟨rfl,?_⟩
  by_cases hv:q t=0
  · exact ⟨t,⟨ht,hv⟩,u,rfl⟩
  have h':=bit_coset hq (show twistedRes dyad a s∈H from hs) he ht hv
  refine ⟨_,h',s*u,?_⟩
  change t*a*resGal _ u=t*(a*resGal _ s*a⁻¹)⁻¹*a*resGal _ (s*u)
  rw [map_mul]
  group

section
variable {Q:Type} [Group Q] {β:H→*Q}

def corner (H:Subgroup G) (a:G) : decomp H dyad a→*H where
  toFun s:=⟨twistedRes dyad a s.val,s.property⟩
  map_one':=Subtype.ext (map_one _)
  map_mul' s t:=Subtype.ext (map_mul _ _ _)

theorem corner_cont (H:Subgroup G) (a:G):Continuous (corner H a):=
  ((twistedRes dyad a).continuous.comp continuous_subtype_val).subtype_mk _

theorem drop_corner (hj:J≤H) (ha:Away (missing H a) H c)
    (hz:∀u v:H,β u=1→β v=1→c u.val v.val=0)
    (ht:∀u:decomp H dyad a,β (corner H a u)=1) :
    Away (missing J a) J c:=by
  intro v b _
  by_cases he:missing H a v b
  · obtain ⟨rfl,t,ht',s,rfl⟩:=he
    have hc (σ:Γ (atSite dyad)) (hσ:twistedRes dyad (t*a*resGal (placeMap dyad) s) σ∈J) :
        β ⟨_,hj hσ⟩=1:=by
      let w:=s*σ*s⁻¹
      have hw:twistedRes dyad a w=t⁻¹*twistedRes dyad (t*a*resGal (placeMap dyad) s) σ*t:=by
        change a*resGal _ (s*σ*s⁻¹)*a⁻¹=t⁻¹*((t*a*resGal _ s)*resGal _ σ*
          (t*a*resGal _ s)⁻¹)*t
        rw [map_mul,map_mul,map_inv]
        group
      have hw':w∈decomp H dyad a:=show twistedRes dyad a w∈H by
        rw [hw];exact H.mul_mem (H.mul_mem (H.inv_mem ht') (hj hσ)) ht'
      have hf:=ht ⟨w,hw'⟩
      let i:H:=⟨t,ht'⟩
      let j:H:=⟨_,hj hσ⟩
      rw [show corner H a ⟨w,hw'⟩=i⁻¹*j*i from Subtype.ext hw,
        map_mul,map_mul,map_inv] at hf
      change β j=1
      calc β j=β i*((β i)⁻¹*β j*β i)*(β i)⁻¹:=by group
           _=1:=by rw [hf,mul_one,mul_inv_cancel]
    refine ⟨fun _=>0,fun _=>Eventually.of_forall (fun _=>rfl),?_⟩
    intro σ hσ τ hτ
    rw [zero_add,sub_zero]
    exact hz _ _ (hc σ hσ) (hc τ hτ)
  obtain ⟨f,hf,h⟩:=ha v b he
  exact ⟨f,hf,fun σ hσ τ hτ=>h σ (hj hσ) τ (hj hτ)⟩

end

theorem verify_copy (ho:IsOpen (H:Set G)) (hq:IsBit H q) (hr:IsBit H r)
    (hx:Eigen H q x) (hy:Eigen H r y) (ha:Away (missing H a) H (Cup q r))
    (v:Site) (b:G) (hb:¬missing H a v b) :
    BinaryNorm (ingress (localCopy H v b) (entry hx))
      (ingress (localCopy H v b) (entry hy)):=by
  obtain ⟨u,w,hu,hw,e⟩:=norm_of_split (decomp_open ho v b)
    (char_at hq v b) (char_at hr v b) (root_at hx v b) (root_at hy v b) (ha v b hb)
  have hu':u∈hull (localCopy H v b):=by
    rw [copy_eq,generated_eq ho];exact (mem_fixedField_iff _ _).mpr hu
  have hw':w∈hull (localCopy H v b):=by
    rw [copy_eq,generated_eq ho];exact (mem_fixedField_iff _ _).mpr hw
  refine ⟨⟨u,hu'⟩,⟨w,hw'⟩,Subtype.ext ?_⟩
  change u^2-rootHom v b (x^2)*w^2=rootHom v b (y^2)
  rw [map_pow,map_pow]
  exact e

end ReciprocalSums.EllipticCurves.Tower.Binary
