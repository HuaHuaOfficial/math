import DotsWeilRaise

/- Red 139 / DotsWeilPair: static source joined before first elaboration. -/
/-! Remove the pro-2 splitting condition from the actual cohomological
test. The proof is internal to the subgroup H and only uses the
rationality of E[2], not a maximal pro-2 extension theorem. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace DotsWeil.Descent
open AstraSelmer DotsCurve DotsCurve.Tower Filter
open scoped Classical Topology

variable {F:Type} [Field F] [CharZero F] {m:F} (hm:m≠0) (hl:m≠1)
variable {H:Subgroup (Γ F)} {n:ℕ} {c:Γ F→Geom m}

include hm hl in
theorem zero_region (hH:IsClosed (H:Set (Γ F))) (hc:Loc c)
    (hn:∀g∈H,((2:ℕ)^n) • c g=0)
    (he:∀g∈H,∀h∈H,c (g*h)=act m g (c h)+c g) :
    ∃U:Subgroup H, IsOpen (U:Set H) ∧ U.Normal ∧ (∃ k:ℕ,U.index=2^k) ∧
      ∀ g∈U,c g.val=0:=by
  induction n generalizing c with
  | zero=>
    exact ⟨⊤,isOpen_univ,inferInstance,⟨0,by simp⟩,fun g _=>by simpa using hn g.val g.property⟩
  | succ n ih=>
    letI : CompactSpace H:=isCompact_iff_compactSpace.mp hH.isCompact
    let v (g:Γ F):=(2:ℕ) • c g
    have cv:Loc v:=fun g=>(hc g).mono fun j h=>congrArg (fun x:Geom m=>(2:ℕ) • x) h
    have kv (g:Γ F) (hg:g∈H):((2:ℕ)^n) • v g=0:=by
      simpa only [pow_succ,mul_smul,v] using hn g hg
    have ev (g:Γ F) (hg:g∈H) (h:Γ F) (hh:h∈H):
        v (g*h)=act m g (v h)+v g:=by
      simp only [v,two_smul,he g hg h hh,act_add]
      ac_rfl
    obtain ⟨U,hu,hn,hi,h⟩:=ih cv kv ev
    have h₂ (j:H) (hj:j∈U):c j.val+c j.val=0:=
      (two_smul ℕ (c j.val)).symm.trans (h j hj)
    have mul (g j:H) (hj:j∈U) : c (g*j).val=c j.val+c g.val:=by
      change c (g.val*j.val)=_
      rw [he g.val g.property j.val j.property,geom_fixed_of_two hm hl _ (h₂ j hj)]
    have h₁:c (1:H).val=0:=by
      have e:=mul 1 1 U.one_mem
      rw [one_mul,h₂ 1 U.one_mem] at e
      exact e
    let W:Subgroup H:={
      carrier:={g|g∈U ∧ c g.val=0}
      one_mem':=⟨U.one_mem,h₁⟩
      mul_mem':=by
        rintro g j ⟨hg,eg⟩ ⟨hj,ej⟩
        exact ⟨U.mul_mem hg hj,by rw [mul g j hj,eg,ej,zero_add]⟩
      inv_mem':=by
        rintro g ⟨hg,eg⟩
        have e:=mul g⁻¹ g hg
        rw [inv_mul_cancel,h₁,eg,zero_add] at e
        exact ⟨U.inv_mem hg,e.symm⟩ }
    have wo:IsOpen (W:Set H):=by
      apply W.isOpen_of_mem_nhds (g:=1)
      have e:Loc (fun g:H=>c g.val):=hc.pre continuous_subtype_val
      filter_upwards [hu.mem_nhds U.one_mem,e 1] with g hg eg
      exact ⟨hg,eg.trans h₁⟩
    have wp (g:H) (hg:g∈U) : g^2∈W:=by
      rw [pow_two]
      exact ⟨U.mul_mem hg hg,(mul g g hg).trans (h₂ g hg)⟩
    obtain ⟨ho,hk⟩:=dyadic_core U W hn hi wo wp
    exact ⟨W.normalCore,ho,inferInstance,hk,fun g hg=>(W.normalCore_le hg).2⟩
end DotsWeil.Descent

namespace DotsWeil.Descent
open AstraSelmer DotsCurve DotsCurve.Tower
open scoped Classical
variable {D:Site→Γ ℚ→Prop} {H:Subgroup (Γ ℚ)} {m:ℚ} (hm:m≠0) (hl:m≠1)
variable {n:ℕ} {c d:Γ ℚ→Geom m}

theorem cup_core (hH:IsClosed (H:Set (Γ ℚ))) (hd:Loc d)
    (hn:∀g∈H,((2:ℕ)^n) • d g=0)
    (he:∀g∈H,∀h∈H,d (g*h)=act m g (d h)+d g) :
    Core H (cup hm hl n c d):=by
  obtain ⟨U,ho,hN,hi,h⟩:=zero_region hm hl hH hd hn he
  refine ⟨U,ho,hN,hi,fun g _ j hj=>?_⟩
  rw [cup,h j hj,act_zero,pairing,Symbols.at_null]
  rfl

/-- The sole arithmetic hypothesis is a quadratic reciprocity test.
Both Kummer witnesses use exactly the same local place and conjugation. -/
theorem reciprocity (hH:IsClosed (H:Set (Γ ℚ))) (hb:Test D H 2)
    (h₁:Loc c) (h₂:Loc d)
    (hn:∀g∈H,((2:ℕ)^n) • c g=0 ∧ ((2:ℕ)^n) • d g=0)
    (hc:∀g∈H,∀h∈H,c (g*h)=act m g (c h)+c g)
    (hd:∀g∈H,∀h∈H,d (g*h)=act m g (d h)+d g)
    (ha:∀(v:Site) (a:Γ ℚ),¬D v a → ∃P Q:Geom (placeMap v m),
      (∀g:Γ (atSite v),twistedRes v a g∈H→
       twistedPoint v a m (c (twistedRes v a g))=act (placeMap v m) g P-P) ∧
      ∀g:Γ (atSite v),twistedRes v a g∈H→
       twistedPoint v a m (d (twistedRes v a g))=act (placeMap v m) g Q-Q) :
    Split H (2^n) (cup hm hl n c d):=by
  apply raise_levels hH hb n _ ⟨cup_loc hm hl n h₁ h₂,cup_law hm hl hn hc hd⟩
    (cup_core hm hl hH h₂ (fun g hg=>(hn g hg).2) hd)
  intro v a hv
  obtain ⟨P,Q,hp,hq⟩:=ha v a hv
  exact cup_split hm hl hn v a P Q hp hq

theorem everywhere {N:ℕ} {u:Γ ℚ→Γ ℚ→(Ω ℚ)ˣ} (h:Split H N u)
    (v:Site) (a:Γ ℚ) : Split (H.comap (twistedRes v a).toMonoidHom) N
      (fun g j=>Units.map (twistedMap v a).toMonoidHom (u (twistedRes v a g) (twistedRes v a j))):=by
  obtain ⟨b,hb,he⟩:=h
  let f:=twistedRes v a
  let e:=Units.map (twistedMap v a).toMonoidHom
  have mf (g:Γ (atSite v)) (x:(Ω ℚ)ˣ) :
      e (actU (f g) x)=actU g (e x):=Units.ext (twisted_scalar v a g x.val)
  refine ⟨fun g=>e (b (f g)),fun g=>((hb.pre f.continuous) g).mono fun j h=>congrArg e h,
    fun g hg=>⟨?_,fun j hj=>?_⟩⟩
  · rw [←map_pow,(he (f g) hg).1,map_one]
  · change e (u (f g) (f j))=_
    rw [(he (f g) hg).2 (f j) hj,boundary,boundary,map_div,map_mul,mf,←map_mul f]

#print axioms DotsWeil.Descent.zero_region
#print axioms DotsWeil.Descent.cup_core
#print axioms DotsWeil.Descent.reciprocity
#print axioms DotsWeil.Descent.everywhere
end DotsWeil.Descent
end

/- Red 140 / DotsWeilBinary: static source joined before first elaboration. -/
/-! Literal comparison with the additive ZMod 2 input. The comparison
is made on H and each twisted local subgroup, not at arbitrary pairs
outside H where a chosen extension need not have order two. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace DotsWeil.Descent
open AstraSelmer DotsCurve DotsCurve.Tower Filter
open scoped Classical Topology

def Binary (D:Site→G→Prop) (H:Subgroup G) : Prop :=
  ∀ c:Function2,Loc (fun p:G×G=>c p.1 p.2) →
    (∀σ∈H,∀τ∈H,∀υ∈H,c σ τ+c (σ*τ) υ=c τ υ+c σ (τ*υ)) →
    (∃U:Subgroup H,IsOpen (U:Set H) ∧ U.Normal ∧ (∃k:ℕ,U.index=2^k) ∧
      ∀σ∈U,∀τ∈U,c σ.val τ.val=0) →
    (∀v a,¬D v a→SplitOn (H.comap (twistedRes v a).toMonoidHom)
      (fun σ τ=>c (twistedRes v a σ) (twistedRes v a τ))) → SplitOn H c

variable {F:Type} [Field F] [CharZero F]
def decode (x:(Ω F)ˣ) : ZMod 2:=if x=1 then 0 else 1
def encode (F:Type) [Field F] (i:ZMod 2) : (Ω F)ˣ:=if i=0 then 1 else -1

theorem encode_add (i j:ZMod 2) : encode F (i+j)=encode F i*encode F j:=by
  have he:∀u:ZMod 2,u=0 ∨ u=1:=by decide
  rcases he i with hi|hi <;> rcases he j with hj|hj <;>
    simp [hi,hj,encode,show (1:ZMod 2)+1=0 by decide]

theorem encode_order (i:ZMod 2) : encode F i ^ 2=1:=by
  rw [pow_two,←encode_add,show i+i=0 from (by decide:∀u:ZMod 2,u+u=0) i]
  simp [encode]

theorem encode_sub (i j:ZMod 2) : encode F (i-j)=encode F i/encode F j:=by
  rw [eq_div_iff_mul_eq',←encode_add,sub_add_cancel]

theorem decode_encode (i:ZMod 2) : decode (encode F i)=i:=by
  have e:(-1:(Ω F)ˣ)≠1:=by
    intro h
    have he:-(1:Ω F)=1:=congrArg Units.val h
    norm_num at he
  rcases (by decide:∀u:ZMod 2,u=0 ∨ u=1) i with h|h <;> simp [h,decode,encode,e]

theorem encode_decode {x:(Ω F)ˣ} (hx:x^2=1) : encode F (decode x)=x:=by
  by_cases e:x=1
  · simp [e,decode,encode]
  have hv:x.val^2=1:=by rw [←Units.val_pow_eq_pow_val,hx];rfl
  have h:x.val= -1:=(sq_eq_one_iff.mp hv).resolve_left fun he=>e (Units.ext he)
  simp only [decode,ite_eq_right e]
  rw [encode,ite_eq_right one_ne_zero]
  exact Units.ext h.symm

theorem injective_encode (F:Type) [Field F] [CharZero F] : Function.Injective (encode F):=
  Function.LeftInverse.injective (show Function.LeftInverse decode (encode F) from decode_encode)

theorem encode_map {L:Type} [Field L] (f:Ω F→+*Ω L) (i:ZMod 2) :
    Units.map f.toMonoidHom (encode F i)=encode L i:=by
  unfold encode
  split
  · exact map_one _
  · exact Units.ext (show f (-1)= -1 by simp)

variable {D:Site→G→Prop} {H:Subgroup G}

theorem of_binary (h:Binary D H) : Test D H 2:=by
  intro c hc hp hs
  let u:Function2:=fun g j=>decode (c g j)
  have eu (g:G) (hg:g∈H) (j:G) (hj:j∈H):encode ℚ (u g j)=c g j:=
    encode_decode (hc.2 g hg j hj).1
  have cu:Loc (fun p:G×G=>u p.1 p.2):=fun p=>(hc.1 p).mono fun q e=>congrArg decode e
  have hu (g:G) (hg:g∈H) (j:G) (hj:j∈H) (k:G) (hk:k∈H) :
      u g j+u (g*j) k=u j k+u g (j*k):=by
    apply injective_encode ℚ
    rw [encode_add,encode_add,eu g hg j hj,eu _ (H.mul_mem hg hj) k hk,
      eu j hj k hk,eu g hg _ (H.mul_mem hj hk),(hc.2 g hg j hj).2 k hk,
      fixed_two (hc.2 j hj k hk).1]
  obtain ⟨U,ho,hn,hi,he⟩:=hp
  obtain ⟨b,hb,eb⟩:=h u cu hu
    ⟨U,ho,hn,hi,fun g hg j hj=>by simp [u,he g hg j hj,decode]⟩ (by
      intro v a hv
      obtain ⟨d,hd,ed⟩:=hs v a hv
      refine ⟨fun g=>decode (d g),fun g=>(hd g).mono fun j e=>congrArg decode e,?_⟩
      intro g hg j hj
      apply injective_encode (atSite v)
      have e:encode (atSite v) (u (twistedRes v a g) (twistedRes v a j))=
          boundary d g j:=by
        rw [←encode_map (twistedMap v a),eu (twistedRes v a g) hg (twistedRes v a j) hj]
        exact (ed g hg).2 j hj
      have hm:=(H.comap (twistedRes v a).toMonoidHom).mul_mem hg hj
      rw [e,encode_sub,encode_add,encode_decode (ed g hg).1,encode_decode (ed j hj).1,
        encode_decode (ed (g*j) hm).1,boundary,fixed_two (ed j hj).1])
  refine ⟨fun g=>encode ℚ (b g),fun g=>(hb g).mono fun j e=>congrArg (encode ℚ) e,
    fun g hg=>⟨encode_order _,fun j hj=>?_⟩⟩
  rw [←eu g hg j hj,eb g hg j hj,encode_sub,encode_add,boundary,fixed_two (encode_order _)]

theorem binary_powers (hH:IsClosed (H:Set G)) (h:Binary D H) (n:ℕ) :
    Test D H (2^n):=raise_levels hH (of_binary h) n

#print axioms DotsWeil.Descent.encode_decode
#print axioms DotsWeil.Descent.of_binary
#print axioms DotsWeil.Descent.binary_powers
end DotsWeil.Descent
end
