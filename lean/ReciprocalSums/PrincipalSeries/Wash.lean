import ReciprocalSums.PrincipalSeries.Discount
import ReciprocalSums.PrincipalSeries.Sweep

/-! A high ordinary class need only land in shorter torsion; no equality
of the precision loss with the order of its multiplier is required. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 310000
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial
open ReciprocalSums.Selmer ReciprocalSums.DescentCohomology ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.DescentCohomology.Bank ReciprocalSums.WeilPairing Finset
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
variable {R:Type} [CommRing R] [Algebra O R] {m:k} {e:ℕ}
  {I J:Type} [AddCommGroup I] [Fintype I] [Fintype J] {a:I→R} {s t:G→I}
  (M:Dial J R) (hm:m≠0) (hl:m≠1)

theorem tighter {d:ℕ} {P:Geom m} (hP:(2:ℕ)^e • P=0) (Y:Geom m) :
    pairing hm hl (e+d) P Y=pairing hm hl e P ((2:ℕ)^d • Y):=by
  induction d generalizing Y with
  | zero=>simp
  | succ d ih=>
    have hz:(2:ℕ)^(e+d) • P=0:=by
      rw [pow_add,mul_smul,smul_comm,hP,smul_zero]
    rw [Nat.add_succ,ReciprocalSums.WeilPairing.Dyadic.shorter_pair hm hl hz,ih,pow_succ,mul_smul,
      two_smul]

theorem trim_value {d:ℕ} {C:G→G→OmegaAdd}
    (h:neutral (e+d) C) (hc:∀g f,(2:ℕ)^e • C g f=0) : neutral e C := by
  induction d with
  | zero => exact h
  | succ d ih =>
    apply ih
    rw [neutral_iff] at h ⊢
    rw [Nat.add_succ,pow_succ] at h
    refine Descent.trim (by simp) (by positivity) ?_ h
    intro g _ f _
    have hs:(2:ℕ)^(e+d) • C g f=0:=by rw [pow_add,mul_smul,smul_comm,hc,smul_zero]
    exact congrArg Additive.toMul hs

include hm hl in
theorem more_divisions (E:Board m t e) (d:ℕ) :
    ∃Y:Board m t (e+d),∀g i,(2:ℕ)^d • shifted m t Y.val g i=shifted m t E.val g i := by
  choose D hD using fun i:I=>ReciprocalSums.WeilPairing.Dyadic.divide hm hl (E.val i) d
  have hh (g:G) (i:I) : (2:ℕ)^d • shifted m t D g i=shifted m t E.val g i:=by
    change (2:ℕ)^d • (actHom m g (D (i-t g)) - D i)=_
    rw [smul_sub,←map_nsmul,hD,hD]
    rfl
  have dh:D ∈ Board m t (e+d):=by
    intro g i
    rw [pow_add,mul_smul,hh]
    exact E.property g i
  exact ⟨⟨D,dh⟩,hh⟩

theorem read_right (ha:Wave e a) (hs:Hand s) (ht:Hand t) (ho:∀g,s g+t g=0)
    (X:G→Tangent R m e) (d:R) (E:Board m t e) (g f:G) :
    ((M.pair hm hl ha hs ht ho).cup X (M.source a d E) g f) =
      ∑i,weil hm hl e (X g (d*a i)) (vectors m e g (flux E f (i-t g))) := by
  change M.chord hm hl e (X g) (spin a t m e g (M.source a d E f))=_
  rw [M.spin_source ha,map_sum]
  exact Finset.sum_congr rfl fun _ _=>M.right_atom hm hl _ _ _

def Quiet (ha:Wave e a) (hs:Hand s) (ht:Hand t) (ho:∀g,s g+t g=0)
    (X:G→Tangent R m e) : Prop :=
  ∀d:R,∀E:Board m t e,neutral e ((M.pair hm hl ha hs ht ho).cup X (M.source a d E))

variable {M hm hl} {ha:Wave e a} {hs:Hand s} {ht:Hand t} {ho:∀g,s g+t g=0}
    {X X':G→Tangent R m e}

theorem Quiet.ordinary {D:Board m s e} {c:R} {b:Tangent R m e}
    (hX:X=M.source a c D+point (rotor hm hl ha hs) b) :
    Quiet M hm hl ha hs ht ho X := by
  intro w E
  let P:=M.pair hm hl ha hs ht ho
  have he:=P.exact_left (x:=point (rotor hm hl ha hs) b) ⟨b,fun _=>rfl⟩
    (M.source_one hm hl ha ht w E)
  have h:=M.source_neutral hm hl ha hs ht ho c w D E
  rw [hX]
  convert h.add he using 1
  funext g f
  exact P.add _ _ _

theorem Quiet.diff (hx:Quiet M hm hl ha hs ht ho X) (hy:Quiet M hm hl ha hs ht ho X')
    (b:ℕ) :
    Quiet M hm hl ha hs ht ho (b • (X-X')) := by
  intro d E
  let P:=M.pair hm hl ha hs ht ho
  have h:=((hx d E).sub (hy d E)).mul b
  rw [←P.sub_left] at h
  convert h using 1
  funext g f
  simp only [Pair.cup,Pi.smul_apply,map_nsmul,AddMonoidHom.nsmul_apply]
  rfl

theorem Quiet.lower {d:ℕ} {hB:Wave (e+d) a} {Z:G→Tangent R m (e+d)}
    (h:Quiet M hm hl hB hs ht ho Z)
    (hX:∀g v,(X g v).val=(Z g v).val) :
    Quiet M hm hl ha hs ht ho X := by
  intro c E
  obtain ⟨Y,hY⟩:=more_divisions hm hl E d
  let P:=M.pair hm hl ha hs ht ho
  have he: P.cup X (M.source a c E)=(M.pair hm hl hB hs ht ho).cup Z (M.source a c Y):=by
    funext g f
    unfold P
    rw [M.read_right hm hl ha,M.read_right hm hl hB]
    refine Finset.sum_congr rfl fun i _=>?_
    apply Additive.toMul.injective
    change pairing hm hl e (X g (c*a i)).val (actHom m g (shifted m t E.val f (i-t g)))=
      pairing hm hl (e+d) (Z g (c*a i)).val (actHom m g (shifted m t Y.val f (i-t g)))
    rw [←hX,tighter hm hl (X g (c*a i)).property,←map_nsmul,hY]
  refine trim_value (d:=d) ?_ (fun _ _=>P.torsion _ _)
  rw [show (M.pair hm hl ha hs ht ho).cup X (M.source a c E)=_ from he]
  exact h c Y

theorem Quiet.cut {b:ℕ} (hd:e≤b) {hB:Wave b a} {Z:G→Tangent R m b}
    (h:Quiet M hm hl hB hs ht ho Z)
    (hX:∀g v,(X g v).val=(Z g v).val) :
    Quiet M hm hl ha hs ht ho X := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hd
  exact h.lower hX

end ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial
end

/-! In the new lower clock, the true ordinary condition follows after a
constant charge, independent of all torsion precisions and moving primes. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 360000
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial
open ReciprocalSums.Selmer ReciprocalSums.DescentCohomology ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.DescentCohomology.Bank ReciprocalSums.WeilPairing Finset
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves.Center.Receiver Tube CM ReciprocalSums.DescentCohomology.Pass
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
variable {R W:Type} [CommRing R] [Algebra O R] [CommRing W] [Algebra O W] {m:k} {e:ℕ}
  {I J J':Type} [AddCommGroup I] [Fintype I] [Fintype J] [Fintype J']
  {a:I→R} {a':I→W} {s t:G→I}
  (M:Dial J R) (N:Dial J' W) (hm:m≠0) (hl:m≠1)

theorem carry_one {P:R→+*W} (hP:∀j,P (a j)=a' j)
    (ha:Wave e a) (ha':Wave e a') (hs:Hand s) {Y:G→Tangent W m e}
    (hY:One (rotor hm hl ha' hs) Y) :
    One (rotor hm hl ha hs) (carry P ∘ Y) := by
  refine ⟨fun g=>(hY.near g).mono fun _ h=>congrArg (carry P) h,fun g f=>?_⟩
  change carry P (Y (g*f))=carry P (Y g)+ spin a s m e g (carry P (Y f))
  rw [hY.add,map_add]
  exact congrArg (carry P (Y g) + ·) (carry_spin hP _ _)

theorem quiet_raise {P:R→+*W} (hP:∀j,P (a j)=a' j)
    (ha:Wave e a) (ha':Wave e a') (hs:Hand s) (ht:Hand t) (ho:∀g,s g+t g=0)
    {Y:G→Tangent W m e} (hY:Quiet N hm hl ha' hs ht ho Y) :
    Quiet M hm hl ha hs ht ho (carry P ∘ Y) := by
  intro d E
  have he:(M.pair hm hl ha hs ht ho).cup (carry P ∘ Y) (M.source a d E)=
       (N.pair hm hl ha' hs ht ho).cup Y (N.source a' (P d) E) := by
    funext g f
    rw [M.read_right hm hl ha,N.read_right hm hl ha']
    refine Finset.sum_congr rfl fun i _=>?_
    change weil hm hl e (Y g (P (d*a i))) _=_
    rw [map_mul P,hP]
  rw [he]
  exact hY _ _


theorem quiet_drop {P:R→+*W} (hP:∀j,P (a j)=a' j) (hp:Function.Surjective P)
    (ha:Wave e a) (ha':Wave e a') (hs:Hand s) (ht:Hand t) (ho:∀g,s g+t g=0)
    {X:G→Tangent W m e}
    (hx:Quiet M hm hl ha hs ht ho (carry P ∘ X)) :
    Quiet N hm hl ha' hs ht ho X := by
  intro c E
  obtain ⟨d,rfl⟩:=hp c
  have he:(M.pair hm hl ha hs ht ho).cup (carry P ∘ X) (M.source a d E)=
       (N.pair hm hl ha' hs ht ho).cup X (N.source a' (P d) E) := by
    funext g f
    rw [M.read_right hm hl ha,N.read_right hm hl ha']
    refine Finset.sum_congr rfl fun i _=>?_
    change weil hm hl e (X g (P (d*a i))) _=_
    rw [map_mul P,hP]
  rw [←he]
  exact hx _ _

theorem descended_quiet {P:R→+*W} (hP:∀j,P (a j)=a' j) (hp:Function.Surjective P)
    {ha:Wave e a} (ha':Wave e a') {hs:Hand s} (ht:Hand t) (ho:∀g,s g+t g=0)
    {X:G→Tangent W m e} {δ:R} {D:Board m s e}
    (hc:Descends M hm hl ha hs P δ D X) (c:W) :
    Quiet N hm hl ha' hs ht ho (stages X c) := by
  obtain ⟨u,rfl⟩:=hp c
  apply quiet_drop M N hm hl hP hp ha ha' hs ht ho
  obtain ⟨p,hp'⟩:=hc.scaled u
  refine Quiet.ordinary (c:=u*δ) (D:=D) (b:=-p) ?_
  funext g
  have he:=hp' g
  rw [Pi.sub_apply] at he
  rw [Pi.add_apply,←sub_eq_zero]
  change carry P (stages X (P u) g) - (M.source a (u*δ) D g +
    ((rotor hm hl ha hs).run g (-p) - -p))=0
  rw [point] at he
  rw [map_neg]
  simp only [Function.comp_apply] at he
  rw [show carry P (stages X (P u) g)=M.source a (u*δ) D g -
    ((rotor hm hl ha hs).run g p-p) by rw [←he]; abel]
  abel

theorem repetitions {N:ℕ} (φ:Fin (N+1)→Fin N) :
    ∃i j,i.val<j.val ∧ φ j=φ i := by
  have hn:¬Function.Injective φ:=by
    intro hi
    have h:=Fintype.card_le_of_injective φ hi
    rw [Fintype.card_fin,Fintype.card_fin] at h
    omega
  rw [Function.Injective] at hn
  push Not at hn
  obtain ⟨i,j,h,hne⟩:=hn
  rcases lt_or_gt_of_ne hne with hh|hh
  · exact ⟨i,j,hh,h.symm⟩
  · exact ⟨j,i,hh,h⟩

theorem ntimes {X:G→Tangent R m e} {ha:Wave e a} {hs:Hand s}
    (hX:One (rotor hm hl ha hs) X) (n:ℕ) : One (rotor hm hl ha hs) (n • X) := by
  induction n with
  | zero => rw [zero_nsmul];exact zero_one _
  | succ n ih => rw [succ_nsmul];exact ih.added hX

theorem Quiet.times {ha:Wave e a} {hs:Hand s} {ht:Hand t} {ho:∀g,s g+t g=0}
    {X:G→Tangent R m e} (hX:Quiet M hm hl ha hs ht ho X) (n:ℕ) :
    Quiet M hm hl ha hs ht ho (n • X) := by
  intro d E
  convert (hX d E).mul n using 1
  funext g f
  simp only [Pair.cup,Pi.smul_apply,map_nsmul,AddMonoidHom.nsmul_apply]

local notation "A" => PadicAlgCl 2
local notation "C" => ℂ_[2]
variable {n h K:ℕ} {m₀ ε:ℚ} {r:I} {ζ:A} {u:ZMod (2^n)→Tate.U n} {g:ZMod (2^n)→G}
  {f:G} {x:L} {Z:Points (m₀:C)→+C}
  (h₀:(m₀:k)≠0) (h₁:(m₀:k)≠1)

theorem units_separate (sample:Sample K ε m₀) (ha:Wave e a) (hs:Axis s r ζ)
    (hmiddle:a r= -1)
    (mark:High.Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hx:Normal f (2^h) x) (hZ:NormalLog (m:=m₀) Z)
    {D:Board (m₀:k) s e} (hD:UnitRow m₀ g ζ Z f x h s r a e D)
    {U:Finset R}
    (hu:∀v∈U,∀w∈U,(2:R)^e∣(v-w)*(2:R)^(2*(n+2)+3)→v=w) :
    ∀v∈U,∀w∈U,Exact (rotor h₀ h₁ ha hs.toHand) (M.source a (v-w) D)→v=w:=by
  obtain ⟨hd,_,b,hb,hval⟩:=hD
  intro v hv w hw he
  apply hu v hv w hw
  have hdiv:=M.source_signal h₀ h₁ ha hs.toHand (v-w) D mark hζ hx hb sample hZ
    r hmiddle hd hs.fixed hs.anti he
  rw [hval] at hdiv
  convert hdiv using 1
  ring

theorem quiet_multiple (sample:Sample K ε m₀) (ha:Wave e a) (hs:Axis s r ζ)
    (ht:Hand t) (ho:∀σ,s σ+t σ=0) {y:G} (hy:s (y*y)=r)
    (hr:r+r=0) (hmiddle:a r= -1)
    (mark:High.Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hx:Normal f (2^h) x) (hZ:NormalLog (m:=m₀) Z)
    (D:Board (m₀:k) s e) (hD:UnitRow m₀ g ζ Z f x h s r a e D)
    (E:Board (m₀:k) t e) (hE:UnitRow m₀ g ζ Z f x h t r a e E)
    {c l:ℕ} (hTag:Tag R (Fintype.card J) n c l 0)
    {X:G→Tangent R (m₀:k) e}
    (hX:One (rotor h₀ h₁ ha hs.toHand) X)
    (hq:Quiet M h₀ h₁ ha hs.toHand ht ho X) :
    ∃b:ℕ, 0<b ∧ b≤2^(6*Fintype.card J+2*c*Fintype.card J) ∧
      ∃v p,b • X=M.source a v D+point (rotor h₀ h₁ ha hs.toHand) p := by
  let N:=2^(6*Fintype.card J+2*c*Fintype.card J)
  have hp:(∃φ:Fin (N+1)→Fin N,∀i j,φ i=φ j→∃v p,
      i.val • X-j.val • X=M.source a v D+point (rotor h₀ h₁ ha hs.toHand) p):=by
    obtain ⟨U,_,hU,_,hu,_⟩:=hTag e
    have h:=M.panel h₀ h₁ ha hs.toHand ht ho (g:=y) (f:=y)
      (by rw [hy,hmiddle]) (by rw [resonance hs ht hr ho hy,hmiddle]) D E U U hU hU
      (M.units_separate h₀ h₁ sample ha hs hmiddle mark hζ hx hZ hD hu)
      (M.units_separate h₀ h₁ sample ha (hs.opposite ht hr ho) hmiddle mark hζ hx hZ hE hu)
      (fun i:Fin (N+1)=>i.val • X) (fun i=>ntimes h₀ h₁ hX i.val)
      (fun i v=>Quiet.times M h₀ h₁ hq i.val v E)
    rw [show e*(Fintype.card J-Fintype.card J)+6*Fintype.card J+c*Fintype.card J+
      c*Fintype.card J=6*Fintype.card J+2*c*Fintype.card J by rw [Nat.sub_self];ring] at h
    exact h
  obtain ⟨φ,hφ⟩:=hp
  obtain ⟨i,j,hij,he⟩:=repetitions φ
  refine ⟨j.val-i.val,by omega,show j.val-i.val≤N by omega,?_⟩
  rw [sub_nsmul X hij.le,←sub_eq_add_neg]
  exact hφ j i he


/-- The same integral multiplier works on every precision and orientation. -/
theorem fixed_fee {ha:Wave e a} {hs:Hand s} {ht:Hand t} {ho:∀g,s g+t g=0}
    {P:R→+*W} (hP:∀j,P (a j)=a' j) (hp:Function.Surjective P)
    {ha':Wave e a'} {X Y:G→Tangent W m e}
    {E:Board m t e} {D:Board m s e} {δ:R}
    (hY:One (rotor hm hl ha' ht) Y)
    (hc:Descends M hm hl ha ht P δ E Y)
    {B:ℕ} (hb:∃b:ℕ,0<b ∧ b≤B ∧ ∃v p,
      b • X=N.source a' v D+point (rotor hm hl ha' hs) p) (c:W) :
    neutral e (B.factorial • (N.pair hm hl ha' hs ht ho).cup X (stages Y c)):=by
  obtain ⟨b,h₁,h₂,v,p,h⟩:=hb
  let T:=N.pair hm hl ha' hs ht ho
  have ha₀:=hc.neutral N hP hp ha' hs ho D v c
  have hc₀:=T.exact_left (x:=point (rotor hm hl ha' hs) p) ⟨p,fun _=>rfl⟩
    (One_stages hm hl ha' ht hY c)
  have hj:neutral e (T.cup (b • X) (stages Y c)):=by
    rw [h]
    convert ha₀.add hc₀ using 1
    funext g f
    exact T.add _ _ _
  obtain ⟨j,hj'⟩:=Nat.dvd_factorial h₁ h₂
  rw [hj',Nat.mul_comm,mul_smul]
  have ht':b • T.cup X (stages Y c) = T.cup (b • X) (stages Y c):=by
    funext g f
    simp only [Pair.cup,Pi.smul_apply,map_nsmul,AddMonoidHom.nsmul_apply]
  rw [←ht'] at hj
  exact hj.mul j


end ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial
end

/-! Keep both ordinary and odd information on the *same* pre-stripe family. -/
set_option autoImplicit false
set_option maxHeartbeats 380000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius Filter
open ReciprocalSums.DescentCohomology.Pass.Lens (Address)
open ReciprocalSums.WeilPairing ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.DescentCohomology.Wire
open ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.DescentCohomology.Repair ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.DescentCohomology.Ink (I)
open scoped Classical Topology
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2
local notation "C₂" => ℂ_[2]

variable {χ:Quad ℚ} {m d:ℚ} {h e n k C C₀:ℕ} {S:Finset ℕ} {r l:ℕ} {ε:ℚ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:Anchor χ ρ) {F₁ F₂:cutField χ→+*k₂} {a₀ b₀:Γ ℚ}
    {p:ArithmeticFiber n} {Q:Lens p} {s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))}
    {a:Address n h→Q.space k} {b:Γ ℚ→Address n h}
    {P D:Address n h→Geom m} {u t:G₂→Address n h}
    (M:Dial (Q.Index k) (Q.space k))
    {γ:ZMod (2^(n+1))→G₂} {ζ:A₂} {f:G₂} {x:Unram.L}
    {Z:Points (m:C₂)→+C₂} {z:Q.space k}


open ReciprocalSums.DescentCohomology.First


def Cluster (hm:m≠0) (hl:m≠1) (i:AA ≃ₐ[cutField χ] Ω (cutField χ))
    (F₁ F₂:cutField χ→+*k₂) (s v:Γ (cutField χ)→ℕ) (B:Set (Γ (cutField χ)))
    (a:Address n h→Q.space k) (b:GI→Address n h) (u:G₂→Address n h)
    (e L:ℕ) (Y:Fin L → Tape (m:cutField χ) (Q.raised k)):Prop:=
  ∃(hv:Wave e a) (hu:Hand u) (D₀:Board (m:k₂) u e),
      ∀l,∃hx:Strict (m:cutField χ) s v B F₂ (Q.raised k) e (Y l),
      (∃v₀ w,hx.atSite F₁=M.source a v₀ D₀+
        point (rotor (show (m:k₂)≠0 from place_ne_zero dyad hm) (show (m:k₂)≠1 from place_ne_one dyad hl) hv hu) w) ∧
      ∀c:Q.space k,∀p':ℕ,∀[Fact p'.Prime],p'≠2→∀z':GI,
        cleared (cutGroup χ) b e (strand A i m a (Y l) c) 0 p' z'

variable {A M} {hm:m≠0} {hl:m≠1} {E L t₀ D₁:ℕ}
    {Y:Fin L → Tape (m:cutField χ) (Q.raised k)} {X:Fin (2^D₁+1) → Tape (m:cutField χ) (Q.raised k)} {b₁:ℕ}
    {q:Fin (2^D₁+1)→Fin L}

theorem Crowd.cluster (hC:Crowd A M hm hl i F₁ F₂ s v B a b u γ ζ f x Z E L) :
    ∃Y:Fin L → Tape (m:cutField χ) (Q.raised k),Function.Injective Y ∧
    (∀l,Strict (m:cutField χ) s v B F₂ (Q.raised k) E (Y l)) ∧
    Cluster A M hm hl i F₁ F₂ s v B a b u E L Y := by
  obtain ⟨hw,hu,D,_,Y,hy,hY⟩:=hC
  exact ⟨Y,hy,fun l=>(hY l).choose,hw,hu,D,hY⟩

theorem Cluster.precision (h:Cluster A M hm hl i F₁ F₂ s v B a b u E L Y)
    (hi:Function.Injective (fun l=>(2:ℕ)^t₀ • X l))
    (hx:∀l,X l=(2:ℕ)^b₁ • (Y (q l)-Y (q 0))) : t₀+1 ≤ E := by
  apply Nat.le_of_not_lt
  intro hn
  obtain ⟨hw,hu,D,hY⟩:=h
  have h0 (l:Fin L):(2:ℕ)^t₀ • Y l=0:=by
    obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le (show E ≤ t₀ from Nat.lt_succ_iff.mp hn)
    rw [hd,pow_add,mul_smul,smul_comm]
    have he:(2:ℕ)^E • Y l=0:=by
      funext g
      apply AddMonoidHom.ext
      intro z
      exact (hY l).choose.capped g z
    rw [he,smul_zero]
  have h1 (l:Fin (2^D₁+1)):(2:ℕ)^t₀ • X l=0:=by
    rw [hx,smul_comm,smul_sub,h0,h0,sub_self,smul_zero]
  have hh:0<(2:ℕ)^D₁:=by positivity
  have hh' : (⟨1,by omega⟩:Fin (2^D₁+1))=0 := hi ((h1 _).trans (h1 _).symm)
  exact Nat.one_ne_zero (congrArg Fin.val hh')

theorem Cluster.quiet (h:Cluster A M hm hl i F₁ F₂ s v B a b u E L Y)
    (hi:Function.Injective (fun l=>(2:ℕ)^t₀ • X l))
    (hx:∀l,X l=(2:ℕ)^b₁ • (Y (q l)-Y (q 0)))
    (ha:Wave (t₀+1) a) (hu:Hand u) (ht:Hand t) (ho:∀g,u g+t g=0)
    (l:Fin (2^D₁+1)) (hX:Strict (m:cutField χ) s v B F₂ (Q.raised k) (t₀+1) (X l)):
    Dial.Quiet M (place_ne_zero dyad hm) (place_ne_one dyad hl) ha hu ht ho (hX.atSite F₁):=by
  have hE:t₀+1 ≤ E:=Cluster.precision h hi hx
  obtain ⟨hw,_,D,hY⟩:=h
  obtain ⟨h₁,⟨c₁,p₁,hc₁⟩,_⟩:=hY (q l)
  obtain ⟨h₂,⟨c₂,p₂,hc₂⟩,_⟩:=hY (q 0)
  have hY₁:Dial.Quiet M (place_ne_zero dyad hm) (place_ne_one dyad hl)
      hw hu ht ho (h₁.atSite F₁):=Dial.Quiet.ordinary hc₁
  have hY₂:Dial.Quiet M (place_ne_zero dyad hm) (place_ne_one dyad hl)
      hw hu ht ho (h₂.atSite F₁):=Dial.Quiet.ordinary hc₂
  refine Dial.Quiet.cut hE (hY₁.diff hY₂ ((2:ℕ)^b₁)) ?_
  intro g z
  refine (hX.atSite_apply F₁ g z).trans ?_
  rw [hx]
  simp only [Pi.smul_apply,Pi.sub_apply,AddMonoidHom.nsmul_apply,
    AddMonoidHom.sub_apply,map_nsmul,map_sub] <;> rfl

end ReciprocalSums.DescentCohomology.Braid
end
