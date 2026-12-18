import DotsWeilActual
import DotsConjugateSites
import AstraHRes

/-! Literal continuous 2-cocycle and split local Kummer specializations
for a common global cochain and the specified conjugated embeddings. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace DotsWeil
open DotsCurve AstraSelmer DotsCurve.Tower Filter
open scoped Classical Topology

variable {m:ℚ} (hm:m≠0) (hl:m≠1)
variable {H:Subgroup (Γ ℚ)} {n:ℕ} {c d:Γ ℚ→Geom m}

def cup (n:ℕ) (c d:Γ ℚ→Geom m) (g h:Γ ℚ) : (Ω ℚ)ˣ:=
  pairing hm hl n (c g) (act m g (d h))

private theorem fixed_at (P:Geom m) (g:Γ ℚ):
    ∀ᶠ h:Γ ℚ in 𝓝 g,act m h P=act m g P:=by
  have hc:Tendsto (fun h:Γ ℚ=>g⁻¹*h) (𝓝 g) (𝓝 1):=by
    have h:Continuous (fun t:Γ ℚ=>g⁻¹*t):=by fun_prop
    simpa only [ContinuousAt,inv_mul_cancel] using h.continuousAt (x:=g)
  filter_upwards [hc.eventually (act_stabilizer P)] with h he
  have H:=act_mul g (g⁻¹*h) P
  rw [mul_inv_cancel_left,he] at H
  exact H

theorem cup_loc (n:ℕ) (hc:Loc c) (hd:Loc d) :
    Loc (fun t:Γ ℚ×Γ ℚ=>cup hm hl n c d t.1 t.2):=by
  rintro ⟨g,h⟩
  have h₁:Tendsto (Prod.fst:Γ ℚ×Γ ℚ→Γ ℚ) (𝓝 (g,h)) (𝓝 g):=continuous_fst.tendsto _
  have h₂:Tendsto (Prod.snd:Γ ℚ×Γ ℚ→Γ ℚ) (𝓝 (g,h)) (𝓝 h):=continuous_snd.tendsto _
  filter_upwards [h₁.eventually (hc g),h₂.eventually (hd h),
    h₁.eventually (fixed_at (d h) g)] with t ht hu he
  change cup hm hl n c d t.1 t.2=cup hm hl n c d g h
  rw [cup,cup,ht,hu,he]

private lemma kills (g:Γ ℚ) {P:Geom m} (hp:((2:ℕ)^n) • P=0):
    ((2:ℕ)^n) • act m g P=0:=by
  change ((2:ℕ)^n) • actHom m g P=0
  rw [←map_nsmul,hp,map_zero]

theorem cup_law
    (hn:∀g∈H,((2:ℕ)^n) • c g=0 ∧ ((2:ℕ)^n) • d g=0)
    (hc:∀g∈H,∀h∈H,c (g*h)=act m g (c h)+c g)
    (hd:∀g∈H,∀h∈H,d (g*h)=act m g (d h)+d g) :
    ∀g∈H,∀h∈H,(cup hm hl n c d g h)^(2^n:ℕ)=1 ∧
      ∀u∈H,cup hm hl n c d g h*cup hm hl n c d (g*h) u=
        Units.map g.toRingHom.toMonoidHom (cup hm hl n c d h u) * cup hm hl n c d g (h*u):=by
  intro g hg h hh
  refine ⟨root hm hl (hn g hg).1 (kills g (hn h hh).2),?_⟩
  intro u hu
  have H₁:=kills g (hn h hh).1
  have H₂:=kills g (kills h (hn u hu).2)
  have H₃:=kills g (hn h hh).2
  unfold cup
  rw [hc g hg h hh,hd h hh u hu,act_mul,act_add,
    bi_left hm hl H₁ (hn g hg).1 H₂,equivariant,
    bi_right hm hl (hn g hg).1 H₂ H₃]
  ac_rfl

def twistedMap (v:Site) (a:Γ ℚ) : Ω ℚ →+* Ω (atSite v) :=
  (closureMap (placeMap v)).comp (a⁻¹).toRingHom

@[simp] theorem twistedMap_apply (v:Site) (a:Γ ℚ) (x:Ω ℚ) :
    twistedMap v a x=closureMap (placeMap v) ((a⁻¹) x):=rfl

theorem twisted_scalar (v:Site) (a:Γ ℚ) (g:Γ (atSite v)) (x:Ω ℚ) :
    twistedMap v a ((twistedRes v a g) x)=g (twistedMap v a x):=by
  change closureMap (placeMap v) ((a⁻¹*(a*resGal (placeMap v) g*a⁻¹)) x)=_
  rw [show a⁻¹*(a*resGal (placeMap v) g*a⁻¹)=resGal (placeMap v) g*a⁻¹ by group]
  exact over_act (placeMap v) g ((a⁻¹) x)

def twistedPoint (v:Site) (a:Γ ℚ) (m:ℚ) : Geom m →+ Geom (placeMap v m) :=
  (mapGeom (placeMap v) m).comp (actHom m a⁻¹)

theorem twisted_action (v:Site) (a:Γ ℚ) (g:Γ (atSite v)) (P:Geom m) :
    twistedPoint v a m (act m (twistedRes v a g) P)=
      act (placeMap v m) g (twistedPoint v a m P):=by
  change mapGeom (placeMap v) m (act m a⁻¹ (act m (a*resGal (placeMap v) g*a⁻¹) P))=
    act (placeMap v m) g (mapGeom (placeMap v) m (act m a⁻¹ P))
  rw [←act_mul,show a⁻¹*(a*resGal (placeMap v) g*a⁻¹)=resGal (placeMap v) g*a⁻¹ by group,
    act_mul,mapGeom_act]

theorem twisted_pair (v:Site) (a:Γ ℚ)
    (ht:placeMap v m≠0) (hu:placeMap v m≠1) (n:ℕ) (P Q:Geom m) :
    Units.map (twistedMap v a).toMonoidHom (pairing hm hl n P Q) =
    pairing ht hu n (twistedPoint v a m P) (twistedPoint v a m Q):=by
  change Units.map (closureMap (placeMap v)).toMonoidHom
    (Units.map (a⁻¹).toRingHom.toMonoidHom (pairing hm hl n P Q))=_
  rw [equivariant]
  exact embed hm hl ht hu _ (over_base (placeMap v) m) _ _ _

private theorem fixed_mul {F:Type} [Field F] {t:F} {x y:Geom t} {g:Γ F}
    (e:x=act t g y-y) (hx:((2:ℕ)^n) • x=0) :
    act t g (((2:ℕ)^n) • y)=((2:ℕ)^n) • y:=by
  change actHom t g (((2:ℕ)^n) • y)=_
  rw [e,smul_sub] at hx
  rw [map_nsmul]
  exact sub_eq_zero.mp hx

theorem cup_split
    (hn:∀g∈H,((2:ℕ)^n) • c g=0 ∧ ((2:ℕ)^n) • d g=0)
    (v:Site) (a:Γ ℚ)
    (P Q:Geom (placeMap v m))
    (hc:∀g:Γ (atSite v),twistedRes v a g∈H→
      mapGeom (placeMap v) m (act m a⁻¹ (c (twistedRes v a g)))=act (placeMap v m) g P-P)
    (hd:∀g:Γ (atSite v),twistedRes v a g∈H→
      mapGeom (placeMap v) m (act m a⁻¹ (d (twistedRes v a g)))=act (placeMap v m) g Q-Q) :
    ∃b:Γ (atSite v)→(Ω (atSite v))ˣ,Loc b ∧
      ∀g:Γ (atSite v),twistedRes v a g∈H→(b g)^(2^n:ℕ)=1 ∧
        ∀h:Γ (atSite v),twistedRes v a h∈H→
          Units.map (twistedMap v a).toMonoidHom (cup hm hl n c d (twistedRes v a g) (twistedRes v a h))=
           b g * Units.map g.toRingHom.toMonoidHom (b h) / b (g*h):=by
  let H' := H.comap (twistedRes v a).toMonoidHom
  have ht:placeMap v m≠0:=(map_ne_zero_iff _ (placeMap v).injective).mpr hm
  have hu:placeMap v m≠1:=by
    rw [←map_one (placeMap v)]
    exact fun h=>hl ((placeMap v).injective h)
  have hh (x:Geom m) (hx:((2:ℕ)^n) • x=0):
      ((2:ℕ)^n) • twistedPoint v a m x=0:=by rw [←map_nsmul,hx,map_zero]
  obtain ⟨b,hb,hr,hcup⟩:=relative_cup ht hu n H' P Q
    (fun g hg=>fixed_mul (hc g hg) (hh _ (hn _ hg).1))
    (fun g hg=>fixed_mul (hd g hg) (hh _ (hn _ hg).2))
  refine ⟨b,hb,fun g hg=>⟨hr g hg,?_⟩⟩
  intro h hh'
  have e₁:twistedPoint v a m (c (twistedRes v a g))=act (placeMap v m) g P-P:=hc g hg
  have e₂:twistedPoint v a m (d (twistedRes v a h))=act (placeMap v m) h Q-Q:=hd h hh'
  rw [cup,twisted_pair hm hl v a ht hu,twisted_action,e₁,e₂]
  exact hcup g hg h hh'
end DotsWeil
#print axioms DotsWeil.cup_loc
#print axioms DotsWeil.cup_law
#print axioms DotsWeil.twisted_scalar
#print axioms DotsWeil.twisted_action
#print axioms DotsWeil.twisted_pair
#print axioms DotsWeil.cup_split

end


/-! Read the exact two square-class characters of the original covering
by pairing its full dyadic Kummer torsor with the chosen origin and
unit-root two-torsion. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace DotsWeil
open DotsCurve AstraSelmer
open scoped Classical
variable {F:Type} [Field F] [CharZero F] {m:F} (hm:m≠0) (hl:m≠1)

private lemma tor_kill (u v:ℤˣ) : (2:ℕ) • geomTor hm hl u v=0:=
  (two_smul _ _).trans (geomTor_double hm hl _ _)

private lemma tor_ne {u v:ℤˣ} (h:¬(u=1 ∧ v=1)):geomTor hm hl u v≠0:=
  mt (torsion_eq_zero (emb_zero hm) (emb_one hl)).mp h

theorem tor_read (u v:ℤˣ) :
    (pairing hm hl 1 (geomTor hm hl 1 (-1)) (geomTor hm hl u v)).val =
      AstraSelmer.sign (Ω F) u ∧
    (pairing hm hl 1 (geomTor hm hl (-1) 1) (geomTor hm hl u v)).val =
      AstraSelmer.sign (Ω F) v := by
  have h : (-1:ℤˣ)≠1:=by decide
  have hz : geomTor hm hl 1 1=0:=tor11 _ _
  have e (P:Geom m):pairing hm hl 1 P 0=1:=
    congrArg Additive.toMul ((native hm hl).at_null 2 P)
  constructor
  · rcases Int.units_eq_one_or u with rfl|rfl
    · rcases Int.units_eq_one_or v with rfl|rfl
      · rw [hz,e,Units.val_one,sign_one]
      · rw [pairing_self,Units.val_one,sign_one]
    · have ep:geomTor hm hl 1 (-1)≠geomTor hm hl (-1) v:=fun he=>
        h (torsion_injective (emb_zero hm) (emb_one hl) he).1.symm
      rw [(at_two hm hl (tor_kill hm hl 1 (-1)) (tor_kill hm hl (-1) v)).mpr
        ⟨tor_ne hm hl (fun s=>h s.2),tor_ne hm hl (fun s=>h s.1),ep⟩,sign_neg_one]
      rfl
  · rcases Int.units_eq_one_or v with rfl|rfl
    · rcases Int.units_eq_one_or u with rfl|rfl
      · rw [hz,e,Units.val_one,sign_one]
      · rw [pairing_self,Units.val_one,sign_one]
    · have ep:geomTor hm hl (-1) 1≠geomTor hm hl u (-1):=fun he=>
        h (torsion_injective (emb_zero hm) (emb_one hl) he).2.symm
      rw [(at_two hm hl (tor_kill hm hl (-1) 1) (tor_kill hm hl u (-1))).mpr
        ⟨tor_ne hm hl (fun s=>h s.1),tor_ne hm hl (fun s=>h s.2),ep⟩,sign_neg_one]
      rfl

theorem down_sign (a:ℕ) (Q:Geom m) (g:Γ F) (u v:ℤˣ)
    (h:act m g (((2:ℕ)^a) • Q)=((2:ℕ)^a) • Q+geomTor hm hl u v) :
    (pairing hm hl (a+1) (geomTor hm hl 1 (-1)) (act m g Q-Q)).val =
      AstraSelmer.sign (Ω F) u ∧
    (pairing hm hl (a+1) (geomTor hm hl (-1) 1) (act m g Q-Q)).val =
      AstraSelmer.sign (Ω F) v:=by
  have e:((2:ℕ)^a) • (act m g Q-Q)=geomTor hm hl u v:=by
    change ((2:ℕ)^a) • (actHom m g Q-Q)=_
    rw [smul_sub,←map_nsmul]
    exact (congrArg (fun X=>X-((2:ℕ)^a) • Q) h).trans (add_sub_cancel_left _ _)
  rw [at_bottom hm hl (tor_kill hm hl 1 (-1)),at_bottom hm hl (tor_kill hm hl (-1) 1),e]
  exact tor_read hm hl u v

variable [DecidableEq F]
theorem down_char {x y:F} {χ ψ:Quad F} (hx:Cuts x χ) (hy:Cuts y ψ)
    (P:Points m) (hp:Represents P x y) (a:ℕ) (Q:Geom m)
    (h:((2:ℕ)^(a+1)) • Q=base m P) (g:Γ F) :
    (pairing hm hl (a+1) (geomTor hm hl 1 (-1)) (act m g Q-Q)).val =
      AstraSelmer.sign (Ω F) (χ g) ∧
    (pairing hm hl (a+1) (geomTor hm hl (-1) 1) (act m g Q-Q)).val =
      AstraSelmer.sign (Ω F) (ψ g):=by
  rw [pow_succ',mul_smul,two_smul] at h
  exact down_sign hm hl a Q g _ _ ((represents_iff hm hl hx hy h).mp hp g)
end DotsWeil
#print axioms DotsWeil.tor_read
#print axioms DotsWeil.down_sign
#print axioms DotsWeil.down_char
