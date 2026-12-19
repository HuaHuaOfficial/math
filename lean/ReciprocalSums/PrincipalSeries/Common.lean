import ReciprocalSums.PrincipalSeries.Wash
import ReciprocalSums.PrincipalSeries.Trace


/-! At a common enlarged clock only the fixed ring dimension enters
the defect.  In particular neither the conductor of the tame label
nor the degree of the unramified extension enters the multiplier. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial
open ReciprocalSums.Selmer ReciprocalSums.DescentCohomology ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.DescentCohomology.Bank ReciprocalSums.WeilPairing Finset
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves.Center.Receiver Tube CM ReciprocalSums.DescentCohomology.Pass CM.AxisPair CM.AxisPair.Solving
open ReciprocalSums.DescentCohomology.Wire ReciprocalSums.EllipticCurves.Horizontal
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
local notation "A" => PadicAlgCl 2
local notation "C" => ℂ_[2]
variable {R W:Type} [CommRing R] [Algebra O R] [CommRing W] [Algebra O W]
  {I J J' T:Type} [AddCommGroup I] [Fintype I] [Fintype J] [Fintype J']
  [AddCommGroup T] [Fintype T] {e:ℕ} {m:k}
  {a:I→R} {a':I→W} {s t:G→I} {u v:G→T}
  (M:Dial J R) (N:Dial J' W) (hm:m≠0) (hl:m≠1)

theorem lifted_wave (p:T→+I) (ha:Wave e a) : Wave e (a ∘ p):=by
  refine ⟨by rw [Function.comp_apply,map_zero,ha.origin],fun i j=>?_⟩
  simp only [Function.comp_apply,map_add]
  exact ha.shift _ _

theorem lifted_one (p:T→+I) (hs:Hand s) (hu:Hand u)
    (hu':∀g,p (u g)=s g) (ha:Wave e a)
    {X:G→Tangent R m e} (hx:One (rotor hm hl ha hs) X) :
    One (rotor hm hl (lifted_wave p ha) hu) X:=by
  refine ⟨hx.near,fun g f=>?_⟩
  rw [hx.add]
  apply congrArg (X g+·)
  apply AddMonoidHom.ext
  intro z
  change spin a s m e g (X f) z=spin (a ∘ p) u m e g (X f) z
  rw [spin_at,spin_at,Function.comp_apply,hu']

theorem lifted_cup (p:T→+I) (hs:Hand s) (hu:Hand u)
    (ht:Hand t) (hv:Hand v) (ho:∀g,s g+t g=0) (ho':∀g,u g+v g=0)
    (hv':∀g,p (v g)=t g) (ha:Wave e a) (X Y:G→Tangent R m e) :
    (M.pair hm hl (lifted_wave p ha) hu hv ho').cup X Y=
      (M.pair hm hl ha hs ht ho).cup X Y:=by
  funext g f
  change M.chord hm hl _ (X g) (spin (a ∘ p) v m e g (Y f))=
    M.chord hm hl _ (X g) (spin a t m e g (Y f))
  apply congrArg (M.chord hm hl _ (X g))
  apply AddMonoidHom.ext
  intro y
  rw [spin_at,spin_at,Function.comp_apply,hv']

theorem lifted_quiet (p:T→+I) (hs:Hand s) (hu:Hand u)
    (ht:Hand t) (hv:Hand v) (ho:∀g,s g+t g=0) (ho':∀g,u g+v g=0)
    (hv':∀g,p (v g)=t g) (ha:Wave e a) {X:G→Tangent R m e}
    (hx:Quiet M hm hl ha hs ht ho X) :
    Quiet M hm hl (lifted_wave p ha) hu hv ho' X:=by
  intro w E
  let Y:I→Geom m:=Tr p _ E.val
  have hy (g:G) (i:I) : shifted m t Y g i=(Tr p _ (flux E g) i).val:=by
    change shifted m t Y g i=(layer (Geom m) e).subtype (Tr p _ (flux E g) i)
    rw [Tr_map]
    exact Board.flux_eq p hv' E g i
  let D:Board m t e:=⟨Y,fun g i=>by rw [hy];exact (Tr p _ (flux E g) i).property⟩
  have hf:∀g,flux D g=Tr p _ (flux E g):=fun g=>funext fun i=>Subtype.ext (hy g i)
  have he:=M.source_pile (a:=a ∘ p) (b:=a) p (fun i=>by rw [Function.comp_apply,sub_self];exact dvd_zero _) E D hf w
  rw [lifted_cup M hm hl p hs hu ht hv ho ho' hv' ha,←he]
  exact hx w D

theorem quiet_stages (ha:Wave e a) (hs:Hand s) (ht:Hand t) (ho:∀g,s g+t g=0)
    {X:G→Tangent R m e} (hx:Quiet M hm hl ha hs ht ho X) (c:R) :
    Quiet M hm hl ha hs ht ho (stages X c):=by
  intro d E
  convert hx (c*d) E using 1
  funext g f
  rw [M.read_right hm hl ha,M.read_right hm hl ha]
  refine Finset.sum_congr rfl fun i _=>?_
  change weil hm hl e (X g (c*(d*a i))) _=_
  rw [mul_assoc]

variable {n K:ℕ} {m₀ ε:ℚ} {r:I} {ζ:A} {α:ZMod (2^(n+1))→Tate.U (n+1)}
  {g:ZMod (2^(n+1))→G} {f:G} {x:ℕ→L} {Z:Points (m₀:C)→+C}
  (h₀:(m₀:k)≠0) (h₁:(m₀:k)≠1)

def jointFee (nJ price:ℕ):ℕ:=4*Nat.factorial (2^(6*nJ+2*price*nJ))

theorem jointFee_pos (nJ price:ℕ) : 0<jointFee nJ price:=
  Nat.mul_pos (by decide) (Nat.factorial_pos _)

theorem quiet_fee (sample:Sample K ε m₀) (ha:Wave e a) (hs:Axis s r ζ)
    (ht:Hand t) (ho:∀σ,s σ+t σ=0) (hn:0<n)
    (hr:r+r=0) (hmiddle:a r= -1)
    (mark:High.Mark ζ α g) (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ))
    (hf:cyclo 2 f) (hfix:f ζ=ζ) (hx:Compatible f x) (hZ:NormalLog (m:=m₀) Z)
    {c l:ℕ} (hTag:Tag R (Fintype.card J) (n+1) c l 0)
    {X Y:G→Tangent R (m₀:k) e}
    (hX:One (rotor h₀ h₁ ha hs.toHand) X)
    (hY:One (rotor h₀ h₁ ha ht) Y)
    (hXq:Quiet M h₀ h₁ ha hs.toHand ht ho ((2:ℕ) • X))
    (hYq:Quiet M h₀ h₁ ha ht hs.toHand (fun σ=>(add_comm _ _).trans (ho σ)) ((2:ℕ) • Y))
    (d:R) :
    neutral e (jointFee (Fintype.card J) c •
      (M.pair h₀ h₁ ha hs.toHand ht ho).cup X (stages Y d)):=by
  let ho':=fun σ=>(add_comm _ _).trans (ho σ)
  have ht':=hs.opposite ht hr ho
  obtain ⟨h,hh⟩:=hs.high
  have hht:(2:ℕ)^h • t f=0:=by
    rw [eq_neg_of_add_eq_zero_right (ho f),smul_neg,hh,neg_zero]
  obtain ⟨D,hD⟩:=unit_row sample ha hs hr hmiddle mark hζ hf hfix (hh f)
    (hx.2 h).1 hZ h₀ h₁
  obtain ⟨E,hE⟩:=unit_row sample ha ht' hr hmiddle mark hζ hf hfix hht
    (hx.2 h).1 hZ h₀ h₁
  have hstage:=One_stages h₀ h₁ ha ht hY d
  have hs2:stages ((2:ℕ) • Y) d=(2:ℕ) • stages Y d:=by
    funext γ
    change pre d ((2:ℕ) • Y γ)=(2:ℕ) • pre d (Y γ)
    rw [map_nsmul]
  have hqt:=quiet_stages M h₀ h₁ ha ht hs.toHand ho' hYq d
  rw [hs2] at hqt
  obtain ⟨b,hb,hB,z,p,hp⟩:=quiet_multiple M h₀ h₁ sample ha ht' hs.toHand ho'
    (ht'.center_square mark hζ hn) hr hmiddle mark hζ (hx.2 h).1 hZ
    E hE D hD hTag (ntimes h₀ h₁ hstage 2) hqt
  let P:=M.pair h₀ h₁ ha hs.toHand ht ho
  have hh₁:=P.exact_right (y:=point (rotor h₀ h₁ ha ht) p)
    (ntimes h₀ h₁ hX 2) ⟨p,fun _=>rfl⟩
  have hh₂:neutral e (P.cup ((2:ℕ) • X) (b • ((2:ℕ) • stages Y d))):=by
    rw [hp]
    convert (hXq z E).add hh₁ using 1
    funext σ τ
    simp only [P,Pair.cup,Pi.add_apply,map_add]
  have he:P.cup ((2:ℕ) • X) (b • ((2:ℕ) • stages Y d)) =
      b • ((4:ℕ) • P.cup X (stages Y d)):=by
    funext σ τ
    simp only [Pair.cup,Pi.smul_apply,map_nsmul,AddMonoidHom.nsmul_apply]
    rw [←mul_smul,←mul_smul,←mul_smul]
    congr 1
    ring
  rw [he] at hh₂
  obtain ⟨j,hj⟩:=Nat.dvd_factorial hb hB
  rw [jointFee,hj,Nat.mul_comm 4,Nat.mul_comm b,mul_smul,mul_smul]
  exact hh₂.mul j

end ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial
end


/-! Simultaneous enlargement for two independent actual classes. The
price of clearing the real stabilizer is two per class; neither the
order of the extra deck nor the depth of the CM derivative enters. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 430000
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial
open ReciprocalSums.Selmer ReciprocalSums.DescentCohomology ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.DescentCohomology.Bank ReciprocalSums.WeilPairing Finset
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves.Center.Receiver Tube CM ReciprocalSums.DescentCohomology.Pass CM.AxisPair CM.AxisPair.Solving
open ReciprocalSums.DescentCohomology.Wire ReciprocalSums.EllipticCurves.Horizontal
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
local notation "A" => PadicAlgCl 2
local notation "C" => ℂ_[2]
variable {R W:Type} [CommRing R] [Algebra O R] [CommRing W] [Algebra O W]
  {I J J' T:Type} [AddCommGroup I] [Fintype I] [Fintype J] [Fintype J']
  [AddCommGroup T] [Fintype T] {e:ℕ} {m:k}
  {a:I→R} {a':I→W} {s t:G→I} {u v:G→T}
  (M:Dial J R) (N:Dial J' W) (hm:m≠0) (hl:m≠1)


variable {ζ:A} {r:I}

def Quietly (ha:Wave e a) (s:G→I) (r:I) (ζ:A)
    (X:G→Tangent R m e) : Prop :=
  ∃(B:Type) (_:AddCommGroup B) (_:Finite B) (φ:G→B),
    Hand φ ∧ (∀g∈inertia,g ζ=ζ→φ g=0) ∧
    ∀{U:Type} [AddCommGroup U] [Fintype U]
      {u:G→U} {r':U} {p:U→+I} {d:G} (h:Halo s r ζ φ u r' p d)
      (v:G→U) (hv:Hand v) (ho:∀g,u g+v g=0),
        Quiet M hm hl (lifted_wave p ha) h.axis.toHand hv ho ((2:ℕ) • X)

theorem quietly_of_quiet (ha:Wave e a) (hs:Axis s r ζ)
    (ht:Hand t) (ho:∀g,s g+t g=0) {X:G→Tangent R m e}
    (hx:Quiet M hm hl ha hs.toHand ht ho X) : Quietly M hm hl ha s r ζ X:=by
  refine ⟨I,inferInstance,inferInstance,s,hs.toHand,hs.fixed,?_⟩
  intro U hU hU' u r' p d h v hv ho'
  refine lifted_quiet M hm hl p hs.toHand h.axis.toHand ht hv ho ho' ?_ ha (Quiet.times M hm hl hx 2)
  intro g
  apply add_left_cancel (a:=s g)
  rw [ho g,←h.commutes,←map_add,ho',map_zero]

theorem lifted_point (p:T→+I) (hs:Hand s) (hu:Hand u)
    (hu':∀g,p (u g)=s g) (ha:Wave e a) (x:Tangent R m e) :
    point (rotor hm hl (lifted_wave p ha) hu) x=point (rotor hm hl ha hs) x:=by
  funext g
  change spin (a ∘ p) u m e g x-x=spin a s m e g x-x
  apply congrArg (·-x)
  apply AddMonoidHom.ext
  intro y
  rw [spin_at,spin_at,Function.comp_apply,hu']

theorem doubled_contract (p:T→+I) (hs:Hand s)
    {B:Type} [AddCommGroup B] {φ:G→B} (hφ:Hand φ)
    {d:G} {r':T} (h:Halo s r ζ φ u r' p d)
    (hv:Hand v) (ho:∀g,u g+v g=0)
    (ha:Wave e a) (z:G→I→Vect m e)
    (hz:∀g f j,(z (g*f) j).val=(z g j).val+act m g (z f (j-s g)).val)
    (D:I→Geom m) (hd:∀g,φ g=0→∀j,(z g j).val=act m g (D j)-D j)
    (c:R) :
    Quiet M hm hl (lifted_wave p ha) h.axis.toHand hv ho ((2:ℕ) • M.contracted a c z):=by
  choose D' hD' using fun j:I=>h.reduce hs hφ (fun g=>(z g j).val) (D j)
    (fun g f hg _=>by simpa only [hg,sub_zero] using hz g f j)
    (fun g _ hg=>hd _ hg j)
  let Z:G→I→Vect m e:=(2:ℕ) • z
  have hZ (g:G) (j:I) : (Z g j).val=(2:ℕ) • (z g j).val:=rfl
  obtain ⟨E,hE⟩:=hand_board p h.axis.toHand Z (fun g f j=>by
    rw [hZ,hZ,hZ,hz,h.commutes,smul_add]
    exact congrArg ((2:ℕ) • (z g j).val+·)
      (map_nsmul (actHom m g) 2 (z f (j-s g)).val).symm)
    D' (fun g hg j=>by rw [hZ,hD' j g hg])
  have he:(2:ℕ) • M.contracted a c z=M.contracted a c Z:=by
    funext g
    change (2:ℕ) • (∑j,M.atom (c*a j) (z g j))=∑j,M.atom (c*a j) (Z g j)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _=>AddMonoidHom.ext fun t=>?_
    change (2:ℕ) • (M.coeff (t*(c*a j)) • z g j)=M.coeff (t*(c*a j)) • ((2:ℕ) • z g j)
    rw [two_smul,two_smul,smul_add]
  rw [he]
  intro b E'
  exact contracted_quiet M hm hl p h.covers ha _ h.axis.toHand hv ho c b Z E hE E'

theorem quietly_of_ledger (ha:Wave e a) (ha':Wave e a') (hs:Hand s)
    {P:R→+*W} (hP:∀j,P (a j)=a' j) (hp:Function.Surjective P)
    {B:Type} [AddCommGroup B] [Finite B] {φ:G→B} (hφ:Hand φ)
    (hfix:∀g∈inertia,g ζ=ζ→φ g=0)
    (z:G→I→Vect m e)
    (hz:∀g f j,(z (g*f) j).val=(z g j).val+act m g (z f (j-s g)).val)
    (D:I→Geom m) (hd:∀g,φ g=0→∀j,(z g j).val=act m g (D j)-D j)
    {X:G→Tangent W m e} {c:R} {w:Tangent R m e}
    (hx:carry P ∘ X=M.contracted a c z-point (rotor hm hl ha hs) w) :
    Quietly N hm hl ha' s r ζ X:=by
  refine ⟨B,inferInstance,inferInstance,φ,hφ,hfix,?_⟩
  intro U hU hU' u r' p d h v hv ho
  apply quiet_drop M N hm hl (P:=P) (fun i=>hP (p i)) hp (lifted_wave p ha)
    (lifted_wave p ha') h.axis.toHand hv ho
  have hX':carry P ∘ ((2:ℕ) • X)=(2:ℕ) • (carry P ∘ X):=by
    funext g
    exact map_nsmul (carry P) 2 (X g)
  rw [hX',hx,smul_sub,←lifted_point hm hl p hs h.axis.toHand h.commutes ha w]
  have hq:=doubled_contract M hm hl p hs hφ h hv ho ha z hz D hd c
  have he:Quiet M hm hl (lifted_wave p ha) h.axis.toHand hv ho
      (point (rotor hm hl (lifted_wave p ha) h.axis.toHand) w):=by
    intro b E
    exact (M.pair hm hl (lifted_wave p ha) h.axis.toHand hv ho).exact_left
      ⟨w,fun _=>rfl⟩ (M.source_one hm hl _ _ b E)
  simpa only [one_smul] using hq.diff (Quiet.times M hm hl he 2) 1

theorem together (ha:Wave e a) (hs:Axis s r ζ) (hr:r+r=0)
    (ho:∀g,s g+t g=0) {X Y:G→Tangent R m e}
    (hx:Quietly M hm hl ha s r ζ X) (hy:Quietly M hm hl ha t r ζ Y) :
    ∃(U:Type) (_:AddCommGroup U) (_:Fintype U) (u:G→U) (r':U) (p:U→+I)
      (h:Axis u r' ζ),
      r'+r'=0 ∧ p r'=r ∧ (∀g,p (u g)=s g) ∧ (∀g,p ((-u) g)=t g) ∧
      Quiet M hm hl (lifted_wave p ha) h.toHand h.toHand.minus
        (fun g=>add_neg_cancel (u g)) ((2:ℕ) • X) ∧
      Quiet M hm hl (lifted_wave p ha) h.toHand.minus h.toHand
        (fun g=>neg_add_cancel (u g)) ((2:ℕ) • Y):=by
  obtain ⟨B,hB,hB',φ,hφ,hfix,hx⟩:=hx
  obtain ⟨B',hC,hC',ψ,hψ,hfix',hy⟩:=hy
  obtain ⟨U,hU,hU',u,r',p,d,h⟩:=hs.halo hr (hφ.products hψ)
    (fun g hg he=>Prod.ext (hfix g hg he) (hfix' g hg he))
  have hp (g:G):p ((-u) g)=t g:=by
    rw [Pi.neg_apply,map_neg,h.commutes]
    exact (eq_neg_of_add_eq_zero_right (ho g)).symm
  have h₁:Halo s r ζ φ u r' p d:=by
    refine ⟨h.axis,h.mid,h.covers,h.commutes,h.mark,h.anchor,congrArg Prod.fst h.twice,?_⟩
    intro g hg
    exact (h.sign g hg).imp (congrArg Prod.fst) (congrArg Prod.fst)
  have h₂:Halo t r ζ ψ (-u) r' p d:=by
    refine ⟨h.axis.minus h.mid,h.mid,h.covers,hp,h.mark,?_,congrArg Prod.snd h.twice,?_⟩
    · simpa only [h.anchor,zero_add] using ho d
    · intro g hg
      exact (h.sign g (neg_eq_zero.mp hg)).imp (congrArg Prod.snd) (congrArg Prod.snd)
  exact ⟨U,hU,hU',u,r',p,h.axis,h.mid,h.mark,h.commutes,hp,
    hx h₁ (-u) h.axis.toHand.minus (fun g=>add_neg_cancel (u g)),
    hy h₂ u h.axis.toHand (fun g=>neg_add_cancel (u g))⟩


variable {n K:ℕ} {m₀ ε:ℚ} {α:ZMod (2^(n+1))→Tate.U (n+1)}
  {g:ZMod (2^(n+1))→G} {f:G} {x:ℕ→L} {Z:Points (m₀:C)→+C}
  (h₀:(m₀:k)≠0) (h₁:(m₀:k)≠1)

theorem common_fee (sample:Sample K ε m₀) (ha:Wave e a) (hs:Axis s r ζ)
    (ht:Hand t) (ho:∀σ,s σ+t σ=0) (hn:0<n)
    (hr:r+r=0) (hmiddle:a r= -1)
    (mark:High.Mark ζ α g) (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ))
    (hf:cyclo 2 f) (hfix:f ζ=ζ) (hx:Compatible f x) (hZ:NormalLog (m:=m₀) Z)
    {c l:ℕ} (hTag:Tag R (Fintype.card J) (n+1) c l 0)
    {X Y:G→Tangent R (m₀:k) e}
    (hX:One (rotor h₀ h₁ ha hs.toHand) X)
    (hY:One (rotor h₀ h₁ ha ht) Y)
    (hXq:Quietly M h₀ h₁ ha s r ζ X)
    (hYq:Quietly M h₀ h₁ ha t r ζ Y)
    (d:R) :
    neutral e (jointFee (Fintype.card J) c •
      (M.pair h₀ h₁ ha hs.toHand ht ho).cup X (stages Y d)):=by
  obtain ⟨U,hU,hU',u,r',p,h,hd,hp,hs',ht',hq,hq'⟩:=
    together M h₀ h₁ ha hs hr ho hXq hYq
  have hm':(a ∘ p) r'= -1:=by rw [Function.comp_apply,hp,hmiddle]
  have hu:=lifted_one h₀ h₁ p hs.toHand h.toHand hs' ha hX
  have hv:=lifted_one h₀ h₁ p ht h.toHand.minus ht' ha hY
  let ho':=fun g:G=>add_neg_cancel (u g)
  rw [←lifted_cup M h₀ h₁ p hs.toHand h.toHand ht h.toHand.minus ho ho' ht' ha]
  exact quiet_fee M h₀ h₁ sample (lifted_wave p ha) h h.toHand.minus ho' hn
    hd hm' mark hζ hf hfix hx hZ hTag hu hv hq hq' d

end ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial
end
