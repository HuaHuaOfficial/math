import ReciprocalSums.Descent.QuadraticForms.Global
import ReciprocalSums.Descent.QuadraticForms.Hole
import ReciprocalSums.Diophantine.SiteFields
import ReciprocalSums.WeilPairing.Low

/-! Transport one prescribed strict component to all representatives
of its double coset. We pass the actual unit-valued 2-cocycle, hence
no re-choice of local division points enters the operation. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Compass
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent Filter
open scoped Classical Topology

variable {χ:Quad ℚ} {d:ℚ} {N:ℕ} {H:Subgroup G} {a z:G}
variable {c:G→G→(Ω ℚ)ˣ}

theorem real_order : Nat.card (Γ ℝ)=2:=by
  letI : IsAlgClosure ℝ ℂ:=⟨inferInstance,inferInstance⟩
  let f:=IsAlgClosure.equiv ℝ (Ω ℝ) ℂ
  have : FiniteDimensional ℝ (Ω ℝ):=Module.Finite.of_injective f.toLinearMap f.injective
  rw [IsGalois.card_aut_eq_finrank,f.toLinearEquiv.finrank_eq,Complex.finrank_real_complex]

theorem real_bot (hd:d<0) (hχ:Cuts d χ) (b:G) :
    decomp (cutGroup χ) none b=⊥:=by
  let ψ:=ReciprocalSums.Selmer.restrict (Rat.castHom ℝ) χ
  have hn:ψ≠1:=by
    intro h
    have hs:=((hχ.restrict (Rat.castHom ℝ)).eq_iff cuts_one).mp h
    rw [div_one] at hs
    obtain ⟨u,hu⟩:=hs
    change (d:ℝ)=u*u at hu
    exact (show (d:ℝ)<0 by exact_mod_cast hd).not_ge (hu.symm ▸ mul_self_nonneg u)
  obtain ⟨y,_,hy⟩:=(Nat.card_eq_two_iff' 1).mp real_order
  have hh:ψ y≠1:=by
    intro he
    apply hn
    apply ContinuousMonoidHom.ext
    intro g
    by_cases hg:g=1
    · rw [hg,map_one] <;> rfl
    rw [hy g hg]
    exact he
  rw [site_decomp]
  refine eq_bot_iff.mpr (fun g hg=>?_ )
  by_contra hn
  have he:ψ g=1:=hg
  exact hh ((congrArg ψ (hy g hn)).symm.trans he)

abbrev localValue (v:Site) (a:G) (c:G→G→(Ω ℚ)ˣ)
    (g f:Γ (atSite v)) : (Ω (atSite v))ˣ :=
  Units.map (twistedMap v a).toMonoidHom (c (twistedRes v a g) (twistedRes v a f))

theorem blank (hc:Cycle H N c) (v:Site) (a:G) (hs:decomp H v a=⊥) :
    Split (decomp H v a) N (localValue v a c):=by
  rw [hs]
  let t:=localValue v a c 1 1
  refine ⟨fun _=>t,fun _=>Eventually.of_forall fun _=>rfl,fun g hg=>?_⟩
  obtain rfl: g=1:=hg
  constructor
  · dsimp only [t,localValue]
    rw [map_one,←map_pow,(hc.2 _ H.one_mem _ H.one_mem).1,map_one]
  intro f hf
  obtain rfl:f=1:=hf
  change t=t*t/t
  rw [mul_div_cancel_right]

/-- The correction for an inner automorphism. No normalized value of
the cocycle at (1,1) is assumed. -/
lemma change_rep (hc:Cycle H N c) (hz:z∈H) {g f u v:G}
    (hg:g∈H) (hf:f∈H) (hu:u∈H) (hv:v∈H)
    (hu':u*z=z*g) (hv':v*z=z*f) :
    c u v=actU z (c g f) * ((c u z/c z g)*actU u (c v z/c z f)/(c (u*v) z/c z (g*f))):=by
  have h1:=(hc.2 z hz g hg).2 f hf
  have h2:=(hc.2 u hu z hz).2 f hf
  have h3:=(hc.2 u hu v hv).2 z hz
  rw [hu'] at h2
  rw [hv'] at h3
  have e1:=eq_div_iff_mul_eq'.mpr ((mul_comm (c (z*g) f) (c z g)).trans h1)
  have e2:=eq_div_iff_mul_eq'.mpr ((mul_comm (c u (z*f)) (actU u (c z f))).trans h2.symm)
  have e3:=eq_div_iff_mul_eq'.mpr h3
  rw [e3,e2,e1,map_div]
  have reorder {R:Type} [CommGroup R] (a b c d e f r:R) :
      a*(b*(c*d/e)/f)/r=c*(b/e*(a/f)/(r/d)):=by
    simp only [div_eq_mul_inv,mul_inv,inv_inv]
    ac_rfl
  exact reorder _ _ _ _ _ _ _

private lemma turner (v:Site) (a z:G) (g:Γ (atSite v)) :
    twistedRes v (z*a) g*z=z*twistedRes v a g:=by
  change z*a*resGal (placeMap v) g*(z*a)⁻¹*z=z*(a*resGal (placeMap v) g*a⁻¹)
  group

theorem transfer (hc:Cycle H N c) (hz:z∈H) (v:Site)
    (ha:∀g,twistedRes v a g∈H) (hs:Split ⊤ N (localValue v a c)) :
    Split ⊤ N (localValue v (z*a) c):=by
  let r:=twistedRes v a
  let t:=twistedRes v (z*a)
  let A:=Units.map (twistedMap v a).toMonoidHom
  let B:=Units.map (twistedMap v (z*a)).toMonoidHom
  have ht (g:Γ (atSite v)) : t g∈H:=by
    have he:t g=z*r g*z⁻¹:=by
      exact (eq_mul_inv_iff_mul_eq).mpr (turner v a z g)
    rw [he]
    exact H.mul_mem (H.mul_mem hz (ha g)) (H.inv_mem hz)
  have hA (x:(Ω ℚ)ˣ) : B (actU z x)=A x:=by
    apply Units.ext
    change twistedMap v (z*a) (z x.val)=twistedMap v a x.val
    rw [twistedMap_apply,twistedMap_apply,←AlgEquiv.mul_apply,
      show (z*a)⁻¹*z=a⁻¹ by group]
  have hB (g:Γ (atSite v)) (x:(Ω ℚ)ˣ) :
      B (actU (t g) x)=actU g (B x):=Units.ext (twisted_scalar v (z*a) g x.val)
  let u:=fun g:Γ (atSite v)=>B (c (t g) z/c z (r g))
  have hu:Loc u:=by
    intro g
    filter_upwards [hc.1.pre (t.continuous.prodMk (continuous_const (y:=z))) g,
      hc.1.pre ((continuous_const (y:=z)).prodMk r.continuous) g] with f he hf
    exact congrArg B (congrArg₂ (·/·) he hf)
  have hu' (g:Γ (atSite v)) : (u g)^N=1:=by
    rw [show u g=B (c (t g) z/c z (r g)) from rfl,←map_pow,div_pow,
      (hc.2 _ (ht g) _ hz).1,(hc.2 _ hz _ (ha g)).1,one_div,inv_one,map_one]
  obtain ⟨b,hb,he⟩:=hs
  refine ⟨fun g=>b g*u g,?_,fun g _=>⟨?_,fun f _=>?_⟩⟩
  · intro g
    filter_upwards [hb g,hu g] with f h h'
    exact congrArg₂ (·*·) h h'
  · rw [mul_pow,(he g trivial).1,hu',mul_one]
  change B (c (t g) (t f))=_
  rw [change_rep hc hz (ha g) (ha f) (ht g) (ht f) (turner v a z g) (turner v a z f),
    map_mul,hA,←map_mul r,←map_mul t,map_div B,map_mul B,hB,d_mul]
  exact congrArg (fun y=>y * ReciprocalSums.WeilPairing.Descent.boundary u g f) ((he g trivial).2 f trivial)

theorem both (χ:Quad ℚ) (b:G) (hv:∀g,twistedRes dyad b g∈cutGroup χ) (a:G) :
    ∀g,twistedRes dyad a g∈cutGroup χ:=by
  intro g
  have he:=hv g
  change χ (b*resGal (placeMap dyad) g*b⁻¹)=1 at he
  change χ (a*resGal (placeMap dyad) g*a⁻¹)=1
  rw [map_mul,map_mul,map_inv,mul_comm (χ b),mul_assoc,mul_inv_cancel,mul_one] at he
  rw [map_mul,map_mul,map_inv,mul_comm (χ a),mul_assoc,mul_inv_cancel,mul_one]
  exact he

theorem other (hc:Cycle (cutGroup χ) N c) (a b:G) (ho:χ a≠χ b)
    (ht:∀g,twistedRes dyad b g∈cutGroup χ)
    (hs:Split ⊤ N (localValue dyad b c)) :
    ∀v:G,¬missing (cutGroup χ) a dyad v→Split ⊤ N (localValue dyad v c):=by
  intro v hv
  have hn:χ v≠χ a:=by
    intro h
    exact hv ⟨rfl,v*a⁻¹,show χ (v*a⁻¹)=1 by rw [map_mul,map_inv,h,mul_inv_cancel],
      1,by rw [map_one];group⟩
  have hh:χ v=χ b:=by
    rcases Int.units_eq_one_or (χ v) with hv'|hv' <;>
    rcases Int.units_eq_one_or (χ b) with hb'|hb' <;>
    rcases Int.units_eq_one_or (χ a) with ha'|ha' <;> simp_all
  have hz:v*b⁻¹∈cutGroup χ:=by
    change χ (v*b⁻¹)=1
    rw [map_mul,map_inv,hh,mul_inv_cancel]
  simpa only [inv_mul_cancel_right] using transfer hc hz dyad ht hs

end ReciprocalSums.EllipticCurves.Tower.Binary.Compass
end

/-! A single dyadic wall and the true odd-place splitting entail a
second-dyadic reciprocity test on every shifted row. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Compass
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent ReciprocalSums.WeilPairing.Clock ReciprocalSums.DescentCohomology.Bank
open scoped Classical Topology
variable {χ:Quad ℚ} {d m:ℚ} {N n e:ℕ} {a b:G}
variable {C D:Row m} {s t:G→ℕ}

theorem onto (h:∀σ,twistedRes dyad a σ∈cutGroup χ) :
    (cutGroup χ).comap (twistedRes dyad a).toMonoidHom=⊤:=
  top_unique (fun σ _=>h σ)

def OddZero (χ:Quad ℚ) (N:ℕ) (c:G→G→(Ω ℚ)ˣ) : Prop :=
  ∀p:ℕ,∀ [hp:Fact p.Prime], p≠2 → ∀b:G,
      Split (decomp (cutGroup χ) (site p) b) N (localValue (site p) b c)

theorem one_branch (hd:d<0) (hχ:Cuts d χ)
    (ht:∀σ,twistedRes dyad b σ∈cutGroup χ) (hn:χ a≠χ b)
    {c:G→G→(Ω ℚ)ˣ} (hc:Cycle (cutGroup χ) (2^e) c)
    (hu:Core (cutGroup χ) c) (ho:OddZero χ (2^e) c)
    (hw:Split ⊤ (2^e) (localValue dyad b c)) :
    Split ⊤ (2^e) (localValue dyad a c):=by
  have hcl:=(cutGroup χ).isClosed_of_isOpen (Center.cut_open χ)
  have hB:ReciprocalSums.WeilPairing.Descent.Binary (missing (cutGroup χ) a) (cutGroup χ):=
    binary_hasse hd hχ a
  suffices h:Split (cutGroup χ) (2^e) c by
    have e':=everywhere h dyad a
    rw [onto (both χ b ht a)] at e'
    exact e'
  refine binary_powers hcl hB e c hc hu ?_
  rintro (_|⟨p,hp⟩) z hz
  · exact blank hc none z (real_bot hd hχ z)
  have : Fact p.Prime:=⟨hp⟩
  by_cases he:p=2
  · subst p
    have h:=other hc a b hn ht hw z hz
    rw [←onto (both χ b ht z)] at h
    exact h
  exact ho p he z

variable (hm:m≠0) (hl:m≠1)

theorem at_mix (v:Site) (a:G) (ht:placeMap v m≠0) (hu:placeMap v m≠1)
    (s:G→ℕ) (n e:ℕ) (C D:Row m) :
    localValue v a (ReciprocalSums.WeilPairing.Clock.mix hm hl s n e C D)=
      ReciprocalSums.WeilPairing.Clock.mix ht hu (s ∘ twistedRes v a) n e (pass v a C) (pass v a D):=
  funext fun g=>funext fun f=>mix_twisted hm hl v a ht hu s n e C D g f

theorem twin_test (hd:d<0) (hχ:Cuts d χ)
    (ht:∀σ,twistedRes dyad b σ∈cutGroup χ) (hn:χ a≠χ b)
    (hs:Dual (cutGroup χ) t s n e)
    (hC:Ready (cutGroup χ) t n e C) (hD:Ready (cutGroup χ) s n e D)
    (ho:OddZero χ (2^e) (ReciprocalSums.WeilPairing.Clock.mix hm hl s n e C D))
    (hw:pass dyad b C∈Walls (placeMap dyad m) (t ∘ twistedRes dyad b) n e) :
    Split ⊤ (2^e) (ReciprocalSums.WeilPairing.Clock.mix (place_ne_zero dyad hm) (place_ne_one dyad hl)
      (s ∘ twistedRes dyad a) n e (pass dyad a C) (pass dyad a D)):=by
  have hcl:=(cutGroup χ).isClosed_of_isOpen (Center.cut_open χ)
  rw [←at_mix hm hl]
  apply one_branch hd hχ ht hn (mix_cycle hm hl hs hC hD) (mix_core hm hl hcl hD C) ho
  rw [at_mix hm hl dyad b (place_ne_zero dyad hm) (place_ne_one dyad hl),←onto ht]
  obtain ⟨x,hx,he,hxe⟩:=hw
  exact wall_left _ _ (hs.at_place dyad b) (hD.at_place dyad b) ⟨hx,he⟩
    (fun g _=>(congrFun hxe g).symm)

end ReciprocalSums.EllipticCurves.Tower.Binary.Compass
