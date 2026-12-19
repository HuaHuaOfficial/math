import ReciprocalSums.PrincipalSeries.Discount

/-! Common unramified enlargement without the norm-degree loss.
For each pair (i,j) of a low and high address, lift the conserved sum
i + π j exactly once. The first Kummer argument uses its lift minus j.
This avoids summing over a full fibre on the first side. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 420000
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.DescentCohomology ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.DescentCohomology.Bank ReciprocalSums.Selmer Filter ReciprocalSums.WeilPairing Finset
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
variable {V:Type} [CommRing V] [Algebra O V] {m:k} {e:ℕ}
  {I J T:Type} [AddCommGroup I] [AddCommGroup T] [Fintype J] [Fintype I] [Fintype T]
  {a:I→V} {s t:G→T}

namespace Dial
variable (M:Dial J V) (hm:m≠0) (hl:m≠1)

def contracted (a:I→V) (c:V) (z:G→I→Vect m e) (g:G) : Tangent V m e:=
  ∑i,M.atom (c*a i) (z g i)

omit [AddCommGroup I] in
lemma contracted_value (c:V) (z:G→I→Vect m e) (g:G) (v:V) :
    (M.contracted a c z g v).val=∑i,
      (PadicInt.toZModPow e (M.coeff (v*(c*a i)))).val • (z g i).val:=by
  rw [contracted,apply_sum_hom]
  change (layer (Geom m) e).subtype _=_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [atom_at,act_cap,map_nsmul]
  rfl

theorem contracted_eval (p:T→+I) (ha:Wave e a) (ha':Wave e (a ∘ p))
    (hs:Hand s) (ht:Hand t) (ho:∀g,s g+t g=0)
    (c d:V) (z:G→I→Vect m e) (E:Board m t e) (g h:G) :
    ((M.pair hm hl ha' hs ht ho).cup (M.contracted a c z) (M.source (a ∘ p) d E) g h).toMul=
    ∏q:I×T,pairing hm hl e (z g q.1).val
      (act m g (shifted m t E.val h (q.2-t g)))^(M.tariff a e c d (q.1,p q.2)):=by
  change (M.chord hm hl e (M.contracted a c z g)
    (spin (a ∘ p) t m e g (M.source (a ∘ p) d E h))).toMul=_
  rw [M.spin_source ha',contracted,map_sum (M.chord hm hl e),apply_sum_hom,toMul_sum,Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _=>?_
  rw [map_sum,toMul_sum]
  exact Finset.prod_congr rfl fun j _=>M.field_pair hm hl ha c d i (p j) _ _ g

theorem contracted_quiet (p:T→+I) (hp:Function.Surjective p)
    (ha:Wave e a) (ha':Wave e (a ∘ p))
    (hs:Hand s) (ht:Hand t) (ho:∀g,s g+t g=0)
    (c d:V) (z:G→I→Vect m e) (D:Board m s e)
    (hz:∀g j,shifted m s D.val g j=(z g (p j)).val) (E:Board m t e) :
    neutral e ((M.pair hm hl ha' hs ht ho).cup (M.contracted a c z) (M.source (a ∘ p) d E)):=by
  choose ι hι using hp
  let r:G→Equiv.Perm (I×T) := fun g=>Equiv.addRight (-(p (s g),t g))
  let b:I×T→T := fun q=>ι (q.1+p q.2)-q.2
  have hcollect (q:I×T):p (b q)=q.1:=by simp only [b,map_sub,hι,add_sub_cancel_right]
  have hL:Loc r:=by
    intro g
    filter_upwards [hs.near g,ht.near g] with u hu hv
    simp only [r,hu,hv]
  have hstep (g h:G) (q:I×T):r (g*h) q=r h (r g q):=by
    change q+ -(p (s (g*h)),t (g*h))=q+ -(p (s g),t g)+ -(p (s h),t h)
    rw [hs.add,ht.add,map_add,show (p (s g)+p (s h),t g+t h)=(p (s g),t g)+(p (s h),t h)
      from rfl,neg_add,add_assoc]
  have hsum (g:G) (q:I×T):(r g q).1+p (r g q).2=q.1+p q.2:=by
    change q.1+ -p (s g)+p (q.2+ -t g)=q.1+p q.2
    rw [map_add,map_neg,add_add_add_comm,←neg_add,←map_add,ho,map_zero,neg_zero,add_zero]
  have hcost (g:G) (q:I×T):
      M.tariff a e c d ((r g q).1,p (r g q).2)≡M.tariff a e c d (q.1,p q.2) [MOD (2:ℕ)^e]:=by
    rw [tariff,tariff]
    simp only [hsum]
    exact Nat.ModEq.refl _
  have hr (g:G) (q:I×T):(r g q).2=q.2-t g:=by
    simp only [sub_eq_add_neg]; rfl
  have hb (g:G) (q:I×T):b (r g q)=b q-s g:=by
    dsimp only [b]
    rw [hsum,hr]
    have htg:t g= -s g:=eq_neg_of_add_eq_zero_right (ho g)
    rw [htg];abel
  have h₁ (g:G) (q:I×T): act m g (D.val (b (r g q)))-D.val (b q)=(z g q.1).val:=by
    rw [hb]
    exact (hz g (b q)).trans (by rw [hcollect])
  have h₂ (g:G) (q:I×T): act m g (E.val (r g q).2)-E.val q.2=shifted m t E.val g q.2:=by
    simp only [hr,shifted]
  have h:=Permutations.permuted_cup hm hl r hL hstep e
    (fun q=>M.tariff a e c d (q.1,p q.2)) hcost (fun q=>D.val (b q)) (fun q=>E.val q.2)
    (fun g q=>by rw [h₁];exact (z _ _).property) (fun g q=>by rw [h₂];exact E.property g q.2)
  rw [neutral_iff]
  simp_rw [M.contracted_eval hm hl p ha ha' hs ht ho]
  simp only [h₁,h₂] at h
  simp only [hr] at h
  exact h

end Dial
end ReciprocalSums.EllipticCurves.Tower.Binary.Duo

/- A low address is repeated, not summed, at a finer clock.  It suffices to
check the Kummer equation on the kernel of that clock. -/
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.DescentCohomology ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.DescentCohomology.Bank ReciprocalSums.Selmer Filter ReciprocalSums.WeilPairing Finset
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
variable {m:k} {e:ℕ} {I T:Type} [AddCommGroup I] [AddCommGroup T]
  {s:G→T}

theorem Hand.representatives (hs:Hand s):
    ∃a:T→G,∀t g, s (g*a (t-s g))=s (a t):=by
  let ray:T→Set T:=fun t=>{v|∃g:G,v+s g=t}
  have eq (t:T) (g:G) : ray (t-s g)=ray t:=by
    ext v
    constructor
    · rintro ⟨h,hh⟩
      exact ⟨h*g,by rw [hs.add,←add_assoc,hh,sub_add_cancel]⟩
    rintro ⟨h,hh⟩
    have hinv : s (g⁻¹)= -s g:=eq_neg_of_add_eq_zero_left (by
      rw [←hs.add,inv_mul_cancel,hs.origin])
    exact ⟨h*g⁻¹,by rw [hs.add,←add_assoc,hh,hinv,sub_eq_add_neg]⟩
  let pick:Set T→T:=fun D=>if h:D.Nonempty then h.choose else 0
  have hw (t:T):∃g:G,pick (ray t)+s g=t:=by
    have hn:(ray t).Nonempty:=⟨t,1,by rw [hs.origin,add_zero]⟩
    rw [show pick (ray t)=hn.choose from dite_eq_left hn]
    exact hn.choose_spec
  choose a ha using hw
  refine ⟨a,?_⟩
  intro t g
  have hz:=ha (t-s g)
  rw [eq] at hz
  rw [hs.add,add_comm]
  apply add_left_cancel (a:=pick (ray t))
  rw [←add_assoc,hz,sub_add_cancel,ha]

theorem hand_board (p:T→+I) (hs:Hand s) (z:G→I→Vect m e)
    (hz:∀g h j,(z (g*h) j).val=(z g j).val+act m g (z h (j-p (s g))).val)
    (D:I→Geom m) (hd:∀g,s g=0→∀i,(z g i).val=act m g (D i)-D i) :
    ∃E:Board m s e,∀g t,shifted m s E.val g t=(z g (p t)).val := by
  let W:G→T→Geom m:=fun g t=>act m g (D (p (t-s g)))-(z g (p t)).val
  have hkey (g h:G) (t:T) : W (g*h) t =
      act m g (W h (t-s g))-(z g (p t)).val:=by
    change _ = actHom m g (W h (t-s g))-(z g (p t)).val
    unfold W
    rw [hz,hs.add,←sub_sub t (s g) (s h),act_mul,map_sub (actHom m g),map_sub p t (s g)]
    change actHom m g (act m h (D (p (t-s g-s h)))) -
        ((z g (p t)).val + actHom m g (z h (p t-p (s g))).val)=_
    abel
  have hk (g:G) (h:s g=0) (t:T) : W g t=D (p t):=by
    dsimp only [W]
    rw [hd g h,h,sub_zero,sub_sub_cancel]
  have hsnd (v w:G) (h:s v=s w) (t:T) : W v t=W w t:=by
    have he:s (w⁻¹*v)=0:=by
      rw [hs.add,h,←hs.add,inv_mul_cancel,hs.origin]
    calc
      W v t = W (w*(w⁻¹*v)) t := by rw [mul_inv_cancel_left]
      _ = W w t := by simp only [hkey w (w⁻¹*v) t,hk _ he];rfl
  obtain ⟨a,ha⟩:=hs.representatives
  let E:T→Geom m:=fun t=>W (a t) t
  have hr (g:G) (t:T):shifted m s E g t=(z g (p t)).val:=by
    have h:=hsnd _ _ (ha t g) t
    rw [hkey] at h
    change act m g (W (a (t-s g)) (t-s g))-W (a t) t=_
    rw [←h,sub_sub_cancel]
  exact ⟨⟨E,fun g t=>by rw [hr]; exact (z g (p t)).property⟩,hr⟩

end ReciprocalSums.EllipticCurves.Tower.Binary.Duo

end


/-! Enlarge the actual dyadic clock by any finite abelian quotient.
Only the real involution is removed.  Thus the norm cost for a
Kummer row is at most two, regardless of the unramified degree. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 380000
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.DescentCohomology ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.WeilPairing ReciprocalSums.Selmer Filter
open ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open scoped Classical Topology
local notation "G" => Γ ℚ_[2]
local notation "A" => PadicAlgCl 2
local notation "k" => ℚ_[2]
variable {I B T : Type} [AddCommGroup I] [AddCommGroup B] [AddCommGroup T]
  {s:G→I} {t:G→T} {φ:G→B} {r:I} {ζ:A} {m:k}

def signLine (x:B) (hx:x+x=0) : AddSubgroup B where
  carrier:={y|y=0 ∨ y=x}
  zero_mem':=Or.inl rfl
  add_mem':=by
    rintro y z (rfl|rfl) (rfl|rfl)
    · exact Or.inl (zero_add _)
    · exact Or.inr (zero_add _)
    · exact Or.inr (add_zero _)
    · exact Or.inl hx
  neg_mem':=by
    rintro y (rfl|rfl)
    · exact Or.inl neg_zero
    · exact Or.inr (neg_eq_of_add_eq_zero_left hx)

lemma Hand.products {f:G→B} (hs:Hand s) (hf:Hand f) :
    Hand (fun g=>(s g,f g)):=by
  refine ⟨fun g=>?_,fun g h=>?_,?_⟩
  · filter_upwards [hs.near g,hf.near g] with h hh he
    rw [hh,he]
  · exact Prod.ext (hs.add g h) (hf.add g h)
  obtain ⟨a,ha⟩:=hs.high
  obtain ⟨b,hb⟩:=hf.high
  refine ⟨a+b,fun g=>Prod.ext ?_ ?_⟩
  · change (2:ℕ)^(a+b) • s g=0
    rw [pow_add,mul_comm,mul_smul,ha,smul_zero]
  · change (2:ℕ)^(a+b) • f g=0
    rw [pow_add,mul_smul,hb,smul_zero]

lemma Hand.through (hφ:Hand φ) (p:B→+T) : Hand (fun g=>p (φ g)):=by
  refine ⟨fun g=>?_,fun g h=>by rw [hφ.add,map_add],?_⟩
  · filter_upwards [hφ.near g] with h hh
    rw [hh]
  obtain ⟨a,ha⟩:=hφ.high
  exact ⟨a,fun g=>by rw [←map_nsmul,ha,map_zero]⟩

private lemma Hand.fibre {H:G→T} (ht:Hand H)
    (hfix:∀g∈inertia,g ζ=ζ→H g=0)
    {g h:G} (hg:g∈inertia) (hh:h∈inertia) (he:g ζ=h ζ) :
    H g=H h:=by
  have hk:=hfix (g⁻¹*h) (inertia.mul_mem (inertia.inv_mem hg) hh)
    (by rw [AlgEquiv.mul_apply,←he,←AlgEquiv.mul_apply,inv_mul_cancel];rfl)
  have hz:=ht.add g (g⁻¹*h)
  rwa [mul_inv_cancel_left,hk,add_zero,eq_comm] at hz

private lemma Hand.axis_neg {H:G→T} (ht:Hand H)
    (hfix:∀g∈inertia,g ζ=ζ→H g=0) (hreal:∀g∈inertia,g ζ=ζ⁻¹→H g=0) :
    ∃v:T, v+v=0 ∧ Axis H v ζ:=by
  by_cases h:∃g∈inertia,g ζ= -ζ
  · obtain ⟨g,hg,hg'⟩:=h
    refine ⟨H g,?_,ht,hfix,fun f hf hf'=>ht.fibre hfix hf hg (hf'.trans hg'.symm),hreal⟩
    rw [←ht.add]
    exact hfix (g*g) (inertia.mul_mem hg hg)
      (by rw [AlgEquiv.mul_apply,hg',map_neg,hg',neg_neg])
  exact ⟨0,zero_add _,ht,hfix,fun g hg he=>(h ⟨g,hg,he⟩).elim,hreal⟩

structure Halo (s:G→I) (r:I) (ζ:A) (φ:G→B)
    (t:G→T) (r':T) (p:T→+I) (d:G) : Prop where
  axis : Axis t r' ζ
  mid : r'+r'=0
  covers : Function.Surjective p
  commutes : ∀g,p (t g)=s g
  mark : p r'=r
  anchor : s d=0
  twice : φ d+φ d=0
  sign : ∀g,t g=0→φ g=0 ∨ φ g=φ d

theorem Axis.halo [Finite I] [Finite B] (hs:Axis s r ζ) (hr:r+r=0)
    (hφ:Hand φ) (hfix:∀g∈inertia,g ζ=ζ→φ g=0) :
    ∃(T:Type) (_:AddCommGroup T) (_:Fintype T) (t:G→T) (r':T) (p:T→+I) (d:G),
      Halo s r ζ φ t r' p d:=by
  have hreal : ∃d:G,s d=0 ∧ φ d+φ d=0 ∧ ∀g∈inertia,g ζ=ζ⁻¹→φ g=φ d:=by
    by_cases h:∃g∈inertia,g ζ=ζ⁻¹
    · obtain ⟨d,hd,hd'⟩:=h
      refine ⟨d,hs.real d hd hd',?_,fun g hg he=>hφ.fibre hfix hg hd (he.trans hd'.symm)⟩
      rw [←hφ.add]
      exact hfix (d*d) (inertia.mul_mem hd hd)
        (by rw [AlgEquiv.mul_apply,hd',map_inv₀,hd',inv_inv])
    exact ⟨1,hs.origin,by rw [hφ.origin,zero_add],fun g hg he=>(h ⟨g,hg,he⟩).elim⟩
  obtain ⟨d,hd,h2,hda⟩:=hreal
  let L:=signLine (φ d) h2
  let R:=B ⧸ L
  let p:B→+R:=QuotientAddGroup.mk' L
  let u:G→R:=fun g=>p (φ g)
  have hu:Hand u:=hφ.through p
  obtain ⟨v,hv,hU⟩:=hu.axis_neg (ζ:=ζ)
    (fun g hg he=>by dsimp [u];rw [hfix g hg he,map_zero])
    (fun g hg he=>by
      change p (φ g)=0
      rw [hda g hg he]
      exact (QuotientAddGroup.eq_zero_iff _).mpr (show φ d ∈ L from Or.inr rfl))
  refine ⟨I×R, inferInstance, Fintype.ofFinite _, fun g=>(s g,u g),(r,v),
    AddMonoidHom.fst I R,d,?_,Prod.ext hr hv,fun i=>⟨(i,0),rfl⟩,fun _=>rfl,rfl,hd,h2,?_⟩
  · exact ⟨hs.toHand.products hu, fun g hg he=>Prod.ext (hs.fixed g hg he) (hU.fixed g hg he),
      fun g hg he=>Prod.ext (hs.anti g hg he) (hU.anti g hg he),
      fun g hg he=>Prod.ext (hs.real g hg he) (hU.real g hg he)⟩
  · intro g hg
    have hg':p (φ g)=0:=congrArg Prod.snd hg
    exact (QuotientAddGroup.eq_zero_iff (φ g)).mp hg'

theorem Halo.reduce {d:G} {p:T→+I} {r':T} (h:Halo s r ζ φ t r' p d)
    (hs:Hand s) (hφ:Hand φ) (Z:G→Geom m) (D:Geom m)
    (hz:∀g g',s g=0→s g'=0→Z (g*g')=Z g+act m g (Z g'))
    (hfix:∀g,s g=0→φ g=0→Z g=act m g D-D) :
    ∃D':Geom m,∀g,t g=0→(2:ℕ) • Z g=act m g D'-D':=by
  let W:G→Geom m:=fun g=>Z g-(act m g D-D)
  have hW (g x:G) (hg:s g=0) (hx:s x=0) : W (g*x)=W g+actHom m g (W x):=by
    dsimp only [W]
    rw [hz g x hg hx,act_mul,map_sub,map_sub]
    change Z g + act m g (Z x) - (act m g (act m x D) - D) =
      Z g - (act m g D - D) + (act m g (Z x) - (act m g (act m x D) - act m g D))
    abel
  have zero (g:G) (hg:s g=0) (hg':φ g=0) : W g=0:=sub_eq_zero.mpr (hfix g hg hg')
  have eq (g x:G) (hg:s g=0) (hx:s x=0) (he:φ g=φ x) : W g=W x:=by
    have ho:s (x⁻¹*g)=0:=by rw [hs.add,hg.trans hx.symm,←hs.add,inv_mul_cancel,hs.origin]
    have he':φ (x⁻¹*g)=0:=by rw [hφ.add,he,←hφ.add,inv_mul_cancel,hφ.origin]
    have h':=hW x (x⁻¹*g) hx ho
    rwa [mul_inv_cancel_left,zero _ ho he',map_zero,add_zero] at h'
  refine ⟨D+D-W d,fun g hg=>?_⟩
  have hx:s g=0:=by rw [←h.commutes,hg,map_zero]
  have ham:actHom m g (W d)=W d-(W g+W g):=by
    have hh:=hW g d hx h.anchor
    have hs':s (g*d)=0:=by rw [hs.add,hx,h.anchor,zero_add]
    rcases h.sign g hg with h'|h'
    · rw [eq (g*d) d hs' h.anchor (by rw [hφ.add,h',zero_add]),
        zero g hx h',zero_add] at hh
      rw [zero g hx h',zero_add,sub_zero,hh.symm]
    · rw [zero _ hs' (by rw [hφ.add,h'];exact h.twice)] at hh
      rw [eq g d hx h.anchor h'] at hh ⊢
      have ht:=eq_neg_of_add_eq_zero_right hh.symm
      rw [ht]
      abel
  change (2:ℕ) • Z g=actHom m g (D+D-W d)-(D+D-W d)
  rw [map_sub,map_add,ham,two_smul]
  dsimp only [W]
  change Z g+Z g = act m g D+act m g D-
      ((Z d-(act m d D-D))-((Z g-(act m g D-D))+(Z g-(act m g D-D))))-
      (D+D-(Z d-(act m d D-D)))
  abel

end ReciprocalSums.EllipticCurves.Tower.Binary.Duo
end
