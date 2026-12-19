import ReciprocalSums.PrincipalSeries.Bill

/-! Opposite finite-ring rows over a genuine global cocycle.
No division by a group order, passage to a splitting field, or
twist of the coefficient lattice. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace ReciprocalSums.DescentCohomology.Weave
open ReciprocalSums.Selmer ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.EllipticCurves.Tower.Binary.Compass ReciprocalSums.EllipticCurves.Center ReciprocalSums.DescentCohomology.OddBound Filter Finset
open scoped Classical Topology
local notation "O" => ℤ_[2]
variable {K:Type} [Field K] [CharZero K] {m:K} {J V I:Type}
    [CommRing V] [Algebra O V] [AddCommGroup I]
    {H:Subgroup (Γ K)} {b:Γ K→I} {a:I→V} {e:ℕ}
    {X Y:Γ K→V→+Geom m}

def step (m:K) (α:V) (g:Γ K) (x:V→+Geom m) : V→+Geom m :=
  (actHom m g).comp (x.comp (AddMonoidHom.mulLeft α))

theorem step_at (α:V) (g:Γ K) (x:V→+Geom m) (v:V) :
    step m α g x v=act m g (x (α*v)):=rfl

structure Thread (H:Subgroup (Γ K)) (a:I→V) (b:Γ K→I) (e:ℕ)
    (X:Γ K→V→+Geom m) : Prop where
  apt : ∀g∈H,∀j,(2:ℕ)^e • X g j=0
  near : ∀j,Loc (fun g=>X g j)
  law : ∀g∈H,∀f∈H,X (g*f)=X g+step m (a (b g)) g (X f)

def restrictAt {m:ℚ} (v:Site) (d:Γ ℚ) (X:Γ ℚ→V→+Geom m)
    (g:Γ (atSite v)) : V→+Geom (placeMap v m) :=
  (twistedPoint v d m).comp (X (twistedRes v d g))

variable [Fintype J] (M:Dial J V) (hm:m≠0) (hl:m≠1)

def line (e:ℕ) (x y:V→+Geom m) :=
  ∏j,pairing hm hl e (x (M.b j)) (y (M.c j))

def cup (e:ℕ) (a:I→V) (b:Γ K→I) (X Y:Γ K→V→+Geom m) (g f:Γ K) :=
  line M hm hl e (X g) (step m (a (-b g)) g (Y f))

variable {x y z:V→+Geom m}

theorem step_cap (hx:∀v,(2:ℕ)^e • x v=0) (α:V) (g:Γ K) :
    ∀v,(2:ℕ)^e • step m α g x v=0:=by
  intro v
  exact Braid.actuated g (hx _)

theorem step_step (ha:Wave e a) (hx:∀v,(2:ℕ)^e • x v=0) (j k:I) (g f:Γ K) :
    step m (a (j+k)) (g*f) x=step m (a j) g (step m (a k) f x):=by
  apply AddMonoidHom.ext
  intro v
  rw [step_at,step_at,step_at,act_mul]
  have hh:(2:V)^e ∣ a (j+k)*v-a k*(a j*v):=by
    rw [mul_left_comm,←mul_assoc,←sub_mul]
    exact dvd_mul_of_dvd_left (ha.shift j k) _
  rw [Braid.vanish_difference x hx hh]

theorem step_add (α:V) (g:Γ K) (x y:V→+Geom m) :
    step m α g (x+y)=step m α g x+step m α g y:=by
  apply AddMonoidHom.ext
  intro v
  rw [AddMonoidHom.add_apply,step_at,step_at,step_at,AddMonoidHom.add_apply,act_add]

theorem line_left (hx:∀v,(2:ℕ)^e • x v=0) (hy:∀v,(2:ℕ)^e • y v=0)
    (hz:∀v,(2:ℕ)^e • z v=0) :
    line M hm hl e (x+y) z=line M hm hl e x z*line M hm hl e y z:=by
  rw [line,line,line,←prod_mul_distrib]
  exact prod_congr rfl fun j _=>bi_left hm hl (hx _) (hy _) (hz _)

theorem line_right (hx:∀v,(2:ℕ)^e • x v=0) (hy:∀v,(2:ℕ)^e • y v=0)
    (hz:∀v,(2:ℕ)^e • z v=0) :
    line M hm hl e x (y+z)=line M hm hl e x y*line M hm hl e x z:=by
  rw [line,line,line,←prod_mul_distrib]
  exact prod_congr rfl fun j _=>bi_right hm hl (hx _) (hy _) (hz _)

theorem line_root (hx:∀v,(2:ℕ)^e • x v=0) (hy:∀v,(2:ℕ)^e • y v=0) :
    line M hm hl e x y ^ ((2:ℕ)^e)=1:=by
  rw [line,←prod_pow]
  exact prod_eq_one fun j _=>ReciprocalSums.WeilPairing.root hm hl (hx _) (hy _)

/-- Integral scalar transfer, using the finite torsion exponent. -/
theorem scalar (hx:∀v,(2:ℕ)^e • x v=0) (c:O) (v:V) :
    x (c • v)=(PadicInt.toZModPow e c).val • x v:=by
  let r:ℕ:=(PadicInt.toZModPow e c).val
  have h:c-(r:O)∈(Ideal.span {((2:ℕ):O)^e}:Ideal O):=by
    rw [←PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,map_natCast]
    exact sub_eq_zero.mpr (ZMod.natCast_zmod_val _).symm
  obtain ⟨t,ht⟩:=Ideal.mem_span_singleton.mp h
  rw [←map_nsmul,←Nat.cast_smul_eq_nsmul (R:=O),←sub_eq_zero,←map_sub,
    ←sub_smul,show c-((PadicInt.toZModPow e c).val:O)=_ from ht,mul_smul,
    ←Nat.cast_pow,Nat.cast_smul_eq_nsmul,map_nsmul,hx]

private def tone (e:ℕ) (x y:V→+Geom m)
    (hx:∀v,(2:ℕ)^e • x v=0) (hy:∀v,(2:ℕ)^e • y v=0) :
    V →+ V →+ Additive ((Ω K)ˣ):=
  AddMonoidHom.mk' (fun u=>AddMonoidHom.mk'
    (fun v=>Additive.ofMul (pairing hm hl e (x u) (y v)))
    (by intro v w; rw [map_add,bi_right hm hl (hx _) (hy _) (hy _)]; rfl))
    (by
      intro u v
      apply AddMonoidHom.ext
      intro w
      change Additive.ofMul (pairing hm hl e (x (u+v)) (y w))=_
      rw [map_add,bi_left hm hl (hx _) (hx _) (hy _)]
      rfl)

private theorem tone_scale (hx:∀v,(2:ℕ)^e • x v=0) (hy:∀v,(2:ℕ)^e • y v=0)
    (u v:V) (c:O):
    tone hm hl e x y hx hy (c • u) v=tone hm hl e x y hx hy u (c • v):=by
  let n:ℕ:=(PadicInt.toZModPow e c).val
  have he : tone hm hl e x y hx hy (c • u) v=tone hm hl e x y hx hy (n • u) v:=by
    change Additive.ofMul (pairing hm hl e (x (c • u)) (y v))=
      Additive.ofMul (pairing hm hl e (x (n • u)) (y v))
    rw [scalar hx,map_nsmul]
  have he' : tone hm hl e x y hx hy u (c • v)=tone hm hl e x y hx hy u (n • v):=by
    change Additive.ofMul (pairing hm hl e (x u) (y (c • v)))=
      Additive.ofMul (pairing hm hl e (x u) (y (n • v)))
    rw [scalar hy,map_nsmul]
  rw [he,he',map_nsmul,AddMonoidHom.nsmul_apply,map_nsmul]

private theorem balanced (hx:∀v,(2:ℕ)^e • x v=0) (hy:∀v,(2:ℕ)^e • y v=0) (α:V):
    (∏j,pairing hm hl e (x (α*M.b j)) (y (M.c j)))=
    (∏j,pairing hm hl e (x (M.b j)) (y (α*M.c j))):=by
  let t:=tone hm hl e x y hx hy
  have lift : (∑j,t (α*M.b j) (M.c j))=(∑i,t (M.b i) (α*M.c i)):=by
    calc
      _ = ∑j,∑i,t (M.b i) (M.coeff (α*M.b j*M.c i) • M.c j):=by
        refine sum_congr rfl fun j _=>?_
        conv_lhs => rw [←M.b.sum_repr (α*M.b j),map_sum,Dial.apply_sum_hom]
        refine sum_congr rfl fun i _=>?_
        rw [M.coefficient]
        exact tone_scale hm hl hx hy _ _ _
      _ = _:=by
        rw [sum_comm]
        refine sum_congr rfl fun i _=>?_
        conv_rhs => rw [←M.c.sum_repr (α*M.c i),map_sum]
        refine sum_congr rfl fun j _=>?_
        have hh:M.coeff (α*M.b j*M.c i)=M.c.repr (α*M.c i) j:=by
          rw [mul_right_comm]
          exact M.flip.coefficient _ _
        rw [hh]
  have eq:=congrArg Additive.toMul lift
  rw [toMul_sum,toMul_sum] at eq
  exact eq

theorem wave_balance (ha:Wave e a) (hx:∀v,(2:ℕ)^e • x v=0)
    (hy:∀v,(2:ℕ)^e • y v=0) (t:I) (g:Γ K) :
    line M hm hl e (step m (a t) g x) (step m (a (-t)) g y)=
      Units.map g.toRingHom.toMonoidHom (line M hm hl e x y):=by
  let z:=y.comp (AddMonoidHom.mulLeft (a (-t)))
  have hz:∀v,(2:ℕ)^e • z v=0:=fun _=>hy _
  have h₀ (v:V):z (a t*v)=y v:=by
    change y (a (-t)*(a t*v))=y v
    apply Braid.vanish_difference _ hy
    rw [←mul_assoc]
    have h:=ha.shift (-t) t
    rw [neg_add_cancel,ha.origin] at h
    simpa only [neg_sub,sub_mul,one_mul] using dvd_neg.mpr (dvd_mul_of_dvd_left h v)
  have hz' := balanced M hm hl hx hz (a t)
  simp only [h₀] at hz'
  change _=Units.map g.toRingHom.toMonoidHom (∏j,pairing hm hl e (x (M.b j)) (y (M.c j)))
  rw [←hz',map_prod,line]
  exact prod_congr rfl fun j _=>(equivariant hm hl g e _ _).symm

theorem cycle (ha:Wave e a) (hb:Braid.Motion H b)
    (hx:Thread H a b e X) (hy:Thread H a (-b) e Y) :
    Cycle H (2^e) (cup M hm hl e a b X Y):=by
  refine ⟨?_,fun g hg f hf=>⟨line_root M hm hl (hx.apt g hg) (step_cap (hy.apt f hf) _ _),
    fun k hk=>?_⟩⟩
  · rintro ⟨g,f⟩
    have hn (j:J):∀ᶠ u in 𝓝 (g,f),
        pairing hm hl e (X u.1 (M.b j)) (step m (a (-b u.1)) u.1 (Y u.2) (M.c j))=
        pairing hm hl e (X g (M.b j)) (step m (a (-b g)) g (Y f) (M.c j)):=by
      have hs:Tendsto (Prod.fst:Γ K×Γ K→Γ K) (𝓝 (g,f)) (𝓝 g):=continuous_fst.tendsto _
      have ht:Tendsto (Prod.snd:Γ K×Γ K→Γ K) (𝓝 (g,f)) (𝓝 f):=continuous_snd.tendsto _
      filter_upwards [hs.eventually (hx.near (M.b j) g),hs.eventually (hb.near g),
        ht.eventually (hy.near (a (-b g)*M.c j) f),
        hs.eventually (ReciprocalSums.WeilPairing.Clock.loc_act (Y f (a (-b g)*M.c j)) g)] with u ha hc hd he
      rw [step_at,step_at,ha,hc,hd,he]
    filter_upwards [eventually_all.mpr hn] with u hu
    exact prod_congr rfl fun j _=>hu j
  have hw : step m (a (-b (g*f))) (g*f) (Y k)=
      step m (a (-b g)) g (step m (a (-b f)) f (Y k)):=by
    rw [hb.plus g hg f hf,neg_add]
    exact step_step ha (hy.apt k hk) _ _ _ _
  have h₁:=step_cap (hx.apt f hf) (a (b g)) g
  have h₂:=step_cap (hy.apt k hk) (a (-b f)) f
  have h₃:=step_cap h₂ (a (-b g)) g
  have h₄:=step_cap (hy.apt f hf) (a (-b g)) g
  simp only [cup,hx.law g hg f hf,hy.law f hf k hk,Pi.neg_apply,step_add,hw]
  rw [line_left M hm hl (hx.apt g hg) h₁ h₃,line_right M hm hl (hx.apt g hg) h₄ h₃,
    wave_balance M hm hl ha (hx.apt f hf) h₂ (b g) g]
  ac_rfl

section Place
variable {m:ℚ} (hm:m≠0) (hl:m≠1) {X Y:Γ ℚ→V→+Geom m}
    {b:Γ ℚ→I}

theorem cup_at (v:Site) (d:Γ ℚ) (ht:placeMap v m≠0) (hu:placeMap v m≠1) :
    localValue v d (cup M hm hl e a b X Y)=cup M ht hu e a (b ∘ twistedRes v d)
      (restrictAt v d X) (restrictAt v d Y):=by
  funext g f
  change Units.map (twistedMap v d).toMonoidHom
    (cup M hm hl e a b X Y (twistedRes v d g) (twistedRes v d f))=_
  rw [cup,cup,line,line,map_prod]
  refine prod_congr rfl fun j _=>?_
  rw [step_at,step_at,twisted_pair hm hl v d ht hu,twisted_action]
  rfl
end Place

end ReciprocalSums.DescentCohomology.Weave
end
