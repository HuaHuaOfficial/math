import ReciprocalSums.LevelStructures.CrossKDDiscount
import ReciprocalSums.PrincipalSeries.Wash

/-! Finite dyadic testing directly on the three-root curve. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ReciprocalSums.CrossPrime.Triad.Duo
open ReciprocalSums.Selmer (Γ Ω ι emb_zero)
open ReciprocalSums.EllipticCurves.Tower (Loc)
open Filter
open scoped Classical Topology
open ReciprocalSums.EllipticCurves (layer)
open ReciprocalSums.WeilPairing (push times_nat)
open ReciprocalSums.DescentCohomology.Bank OddBound Finset
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Dial OmegaAdd Hand Wave Mode Pair neutral neutral_iff)
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial (apply_sum_hom coefficient tariff stepper)
open scoped ReciprocalSums.DescentCohomology.Bank
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
open ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.DescentCohomology.LocalTwo.Unram (L inertia cyclo)
open ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator (Normal)
open ReciprocalSums.EllipticCurves.Center.Receiver

open ReciprocalSums.DescentCohomology.Pass (imageRank)
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Axis point Exact resonance)
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial (Tag)
local notation "C" => ℂ_[2]
local notation "A" => PadicAlgCl 2
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial (trim_value repetitions)
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (zero_one)
namespace Dial
section
variable {R:Type} [CommRing R] [Algebra O R] {α β:k} {e:ℕ}
  {I J:Type} [AddCommGroup I] [Fintype I] [Fintype J] {a:I→R} {s t:G→I}
  (M:Dial J R) (hα:α≠0) (hm:β≠0) (hl:α≠β)

theorem tighter {d:ℕ} {P:Geom α β} (hP:(2:ℕ)^e • P=0) (Y:Geom α β) :
    pairing hα hm hl (e+d) P Y=pairing hα hm hl e P ((2:ℕ)^d • Y):=by
  induction d generalizing Y with
  | zero=>simp
  | succ d ih=>
    have hz:(2:ℕ)^(e+d) • P=0:=by
      rw [pow_add,mul_smul,smul_comm,hP,smul_zero]
    rw [Nat.add_succ,shorter_pair hα hm hl hz,ih,pow_succ,mul_smul,
      two_smul]

include hα hm hl in
theorem more_divisions (E:Board α β t e) (d:ℕ) :
    ∃Y:Board α β t (e+d),∀g i,(2:ℕ)^d • shifted α β t Y.val g i=shifted α β t E.val g i := by
  choose D hD using fun i:I=>divide hα hm hl (E.val i) d
  have hh (g:G) (i:I) : (2:ℕ)^d • shifted α β t D g i=shifted α β t E.val g i:=by
    change (2:ℕ)^d • (G5.CTSk.actHom (stable α β) g (D (i-t g)) - D i)=_
    rw [nsmul_sub,←map_nsmul,hD,hD]
    rfl
  have dh:D ∈ Board α β t (e+d):=by
    intro g i
    rw [pow_add,mul_smul,hh]
    exact E.property g i
  exact ⟨⟨D,dh⟩,hh⟩

theorem read_right (ha:Wave e a) (hs:Hand s) (ht:Hand t) (ho:∀g,s g+t g=0)
    (X:G→Tangent R α β e) (d:R) (E:Board α β t e) (g f:G) :
    (((Dial.pair M) hα hm hl ha hs ht ho).cup X ((Dial.source M) a d E) g f) =
      ∑i,weil hα hm hl e (X g (d*a i)) (vectors α β e g (flux E f (i-t g))) := by
  change (Dial.chord M) hα hm hl e (X g) (spin a t α β e g ((Dial.source M) a d E f))=_
  rw [(Dial.spin_source M) ha,map_sum]
  exact Finset.sum_congr rfl fun _ _=>(Dial.right_atom M) hα hm hl _ _ _

def Quiet (ha:Wave e a) (hs:Hand s) (ht:Hand t) (ho:∀g,s g+t g=0)
    (X:G→Tangent R α β e) : Prop :=
  ∀d:R,∀E:Board α β t e,neutral e (((Dial.pair M) hα hm hl ha hs ht ho).cup X ((Dial.source M) a d E))

variable {M hα hm hl} {ha:Wave e a} {hs:Hand s} {ht:Hand t} {ho:∀g,s g+t g=0}
    {X X':G→Tangent R α β e}

theorem Quiet.ordinary {D:Board α β s e} {c:R} {b:Tangent R α β e}
    (hX:X=(Dial.source M) a c D+point (rotor hα hm hl ha hs) b) :
    Quiet M hα hm hl ha hs ht ho X := by
  intro w E
  let P:=(Dial.pair M) hα hm hl ha hs ht ho
  have he:=P.exact_left (x:=point (rotor hα hm hl ha hs) b) ⟨b,fun _=>rfl⟩
    ((Dial.source_one M) hα hm hl ha ht w E)
  have h:=(Dial.source_neutral M) hα hm hl ha hs ht ho c w D E
  rw [hX]
  convert h.add he using 1
  funext g f
  exact P.add _ _ _

theorem Quiet.diff (hx:Quiet M hα hm hl ha hs ht ho X) (hy:Quiet M hα hm hl ha hs ht ho X')
    (b:ℕ) :
    Quiet M hα hm hl ha hs ht ho (b • (X-X')) := by
  intro d E
  let P:=(Dial.pair M) hα hm hl ha hs ht ho
  have h:=((hx d E).sub (hy d E)).mul b
  rw [←P.sub_left] at h
  convert h using 1
  funext g f
  simp only [Pair.cup,Pi.smul_apply,map_nsmul,AddMonoidHom.nsmul_apply]
  rfl

theorem Quiet.lower {d:ℕ} {hB:Wave (e+d) a} {Z:G→Tangent R α β (e+d)}
    (h:Quiet M hα hm hl hB hs ht ho Z)
    (hX:∀g v,(X g v).val=(Z g v).val) :
    Quiet M hα hm hl ha hs ht ho X := by
  intro c E
  obtain ⟨Y,hY⟩:=more_divisions hα hm hl E d
  let P:=(Dial.pair M) hα hm hl ha hs ht ho
  have he: P.cup X ((Dial.source M) a c E)=((Dial.pair M) hα hm hl hB hs ht ho).cup Z ((Dial.source M) a c Y):=by
    funext g f
    unfold P
    rw [(Dial.read_right M) hα hm hl ha,(Dial.read_right M) hα hm hl hB]
    refine Finset.sum_congr rfl fun i _=>?_
    apply Additive.toMul.injective
    change pairing hα hm hl e (X g (c*a i)).val (G5.CTSk.actHom (stable α β) g (shifted α β t E.val f (i-t g)))=
      pairing hα hm hl (e+d) (Z g (c*a i)).val (G5.CTSk.actHom (stable α β) g (shifted α β t Y.val f (i-t g)))
    rw [←hX,tighter hα hm hl (X g (c*a i)).property,←map_nsmul,hY]
  refine trim_value (d:=d) ?_ (fun _ _=>P.torsion _ _)
  rw [show ((Dial.pair M) hα hm hl ha hs ht ho).cup X ((Dial.source M) a c E)=_ from he]
  exact h c Y

theorem Quiet.cut {b:ℕ} (hd:e≤b) {hB:Wave b a} {Z:G→Tangent R α β b}
    (h:Quiet M hα hm hl hB hs ht ho Z)
    (hX:∀g v,(X g v).val=(Z g v).val) :
    Quiet M hα hm hl ha hs ht ho X := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hd
  exact h.lower hX


end
section
variable {R W:Type} [CommRing R] [Algebra O R] [CommRing W] [Algebra O W] {α β:k} {e:ℕ}
  {I J J':Type} [AddCommGroup I] [Fintype I] [Fintype J] [Fintype J']
  {a:I→R} {a':I→W} {s t:G→I}
  (M:Dial J R) (N:Dial J' W) (hα:α≠0) (hm:β≠0) (hl:α≠β)

theorem carry_one {P:R→+*W} (hP:∀j,P (a j)=a' j)
    (ha:Wave e a) (ha':Wave e a') (hs:Hand s) {Y:G→Tangent W α β e}
    (hY:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.One (rotor hα hm hl ha' hs) Y) :
    ReciprocalSums.EllipticCurves.Tower.Binary.Duo.One (rotor hα hm hl ha hs) (carry P ∘ Y) := by
  refine ⟨fun g=>(hY.near g).mono fun _ h=>congrArg (carry P) h,fun g f=>?_⟩
  change carry P (Y (g*f))=carry P (Y g)+ spin a s α β e g (carry P (Y f))
  rw [hY.add,map_add]
  exact congrArg (carry P (Y g) + ·) (carry_spin hP _ _)

theorem quiet_raise {P:R→+*W} (hP:∀j,P (a j)=a' j)
    (ha:Wave e a) (ha':Wave e a') (hs:Hand s) (ht:Hand t) (ho:∀g,s g+t g=0)
    {Y:G→Tangent W α β e} (hY:Quiet N hα hm hl ha' hs ht ho Y) :
    Quiet M hα hm hl ha hs ht ho (carry P ∘ Y) := by
  intro d E
  have he:((Dial.pair M) hα hm hl ha hs ht ho).cup (carry P ∘ Y) ((Dial.source M) a d E)=
       ((Dial.pair N) hα hm hl ha' hs ht ho).cup Y ((Dial.source N) a' (P d) E) := by
    funext g f
    rw [(Dial.read_right M) hα hm hl ha,(Dial.read_right N) hα hm hl ha']
    refine Finset.sum_congr rfl fun i _=>?_
    change weil hα hm hl e (Y g (P (d*a i))) _=_
    rw [map_mul P,hP]
  rw [he]
  exact hY _ _


theorem quiet_drop {P:R→+*W} (hP:∀j,P (a j)=a' j) (hp:Function.Surjective P)
    (ha:Wave e a) (ha':Wave e a') (hs:Hand s) (ht:Hand t) (ho:∀g,s g+t g=0)
    {X:G→Tangent W α β e}
    (hx:Quiet M hα hm hl ha hs ht ho (carry P ∘ X)) :
    Quiet N hα hm hl ha' hs ht ho X := by
  intro c E
  obtain ⟨d,rfl⟩:=hp c
  have he:((Dial.pair M) hα hm hl ha hs ht ho).cup (carry P ∘ X) ((Dial.source M) a d E)=
       ((Dial.pair N) hα hm hl ha' hs ht ho).cup X ((Dial.source N) a' (P d) E) := by
    funext g f
    rw [(Dial.read_right M) hα hm hl ha,(Dial.read_right N) hα hm hl ha']
    refine Finset.sum_congr rfl fun i _=>?_
    change weil hα hm hl e (X g (P (d*a i))) _=_
    rw [map_mul P,hP]
  rw [←he]
  exact hx _ _

theorem ntimes {X:G→Tangent R α β e} {ha:Wave e a} {hs:Hand s}
    (hX:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.One (rotor hα hm hl ha hs) X) (n:ℕ) : ReciprocalSums.EllipticCurves.Tower.Binary.Duo.One (rotor hα hm hl ha hs) (n • X) := by
  induction n with
  | zero => rw [zero_nsmul];exact zero_one _
  | succ n ih => rw [succ_nsmul];exact ih.added hX

theorem Quiet.times {ha:Wave e a} {hs:Hand s} {ht:Hand t} {ho:∀g,s g+t g=0}
    {X:G→Tangent R α β e} (hX:Quiet M hα hm hl ha hs ht ho X) (n:ℕ) :
    Quiet M hα hm hl ha hs ht ho (n • X) := by
  intro d E
  convert (hX d E).mul n using 1
  funext g f
  simp only [Pair.cup,Pi.smul_apply,map_nsmul,AddMonoidHom.nsmul_apply]

variable {n h:ℕ} {α₀ β₀:ℚ} {r:I} {ζ:A} {u:ZMod (2^n)→ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate.U n} {g:ZMod (2^n)→G}
  {f:G} {x:L} {Z:Points (α₀:C) (β₀:C)→+C}
  (h₂:(α₀:k)≠0) (h₀:(β₀:k)≠0) (h₁:(α₀:k)≠(β₀:k))

theorem units_separate (sample:RadicalFrame α₀ β₀) (ha:Wave e a) (hs:Axis s r ζ)
    (hmiddle:a r= -1)
    (mark:ReciprocalSums.DescentCohomology.LocalTwo.Unram.High.Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hx:Normal f (2^h) x) (hZ:Triad.NormalLog (α:=α₀) (β:=β₀) Z) (ss:Packet α₀ β₀)
    {D:Board (α₀:k) (β₀:k) s e} (hD:UnitRow α₀ β₀ g ζ Z f x h s r a e D)
    {U:Finset R}
    (hu:∀v∈U,∀w∈U,(2:R)^e∣(v-w)*(2:R)^(2*(n+2)+3)→v=w) :
    ∀v∈U,∀w∈U,Exact (rotor h₂ h₀ h₁ ha hs.toHand) ((Dial.source M) a (v-w) D)→v=w:=by
  intro v hv w hw he
  apply hu v hv w hw

  exact unit_test M h₂ h₀ h₁ ha hs hmiddle mark hζ hx ss hD (v-w) he

theorem quiet_multiple (sample:RadicalFrame α₀ β₀) (ha:Wave e a) (hs:Axis s r ζ)
    (ht:Hand t) (ho:∀σ,s σ+t σ=0) {y:G} (hy:s (y*y)=r)
    (hr:r+r=0) (hmiddle:a r= -1)
    (mark:ReciprocalSums.DescentCohomology.LocalTwo.Unram.High.Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hx:Normal f (2^h) x) (hZ:Triad.NormalLog (α:=α₀) (β:=β₀) Z) (ss:Packet α₀ β₀)
    (D:Board (α₀:k) (β₀:k) s e) (hD:UnitRow α₀ β₀ g ζ Z f x h s r a e D)
    (E:Board (α₀:k) (β₀:k) t e) (hE:UnitRow α₀ β₀ g ζ Z f x h t r a e E)
    {c l:ℕ} (hTag:Tag R (Fintype.card J) n c l 0)
    {X:G→Tangent R (α₀:k) (β₀:k) e}
    (hX:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.One (rotor h₂ h₀ h₁ ha hs.toHand) X)
    (hq:Quiet M h₂ h₀ h₁ ha hs.toHand ht ho X) :
    ∃b:ℕ, 0<b ∧ b≤2^(6*Fintype.card J+2*c*Fintype.card J) ∧
      ∃v p,b • X=(Dial.source M) a v D+point (rotor h₂ h₀ h₁ ha hs.toHand) p := by
  let N:=2^(6*Fintype.card J+2*c*Fintype.card J)
  have hp:(∃φ:Fin (N+1)→Fin N,∀i j,φ i=φ j→∃v p,
      i.val • X-j.val • X=(Dial.source M) a v D+point (rotor h₂ h₀ h₁ ha hs.toHand) p):=by
    obtain ⟨U,_,hU,_,hu,_⟩:=hTag e
    have h:=(Dial.panel M) h₂ h₀ h₁ ha hs.toHand ht ho (g:=y) (f:=y)
      (by rw [hy,hmiddle]) (by rw [resonance hs ht hr ho hy,hmiddle]) D E U U hU hU
      ((Dial.units_separate M) h₂ h₀ h₁ sample ha hs hmiddle mark hζ hx hZ ss hD hu)
      ((Dial.units_separate M) h₂ h₀ h₁ sample ha (hs.opposite ht hr ho) hmiddle mark hζ hx hZ ss hE hu)
      (fun i:Fin (N+1)=>i.val • X) (fun i=>ntimes h₂ h₀ h₁ hX i.val)
      (fun i v=>Quiet.times M h₂ h₀ h₁ hq i.val v E)
    rw [show e*(Fintype.card J-Fintype.card J)+6*Fintype.card J+c*Fintype.card J+
      c*Fintype.card J=6*Fintype.card J+2*c*Fintype.card J by rw [Nat.sub_self];ring] at h
    exact h
  obtain ⟨φ,hφ⟩:=hp
  obtain ⟨i,j,hij,he⟩:=repetitions φ
  refine ⟨j.val-i.val,by omega,show j.val-i.val≤N by omega,?_⟩
  rw [sub_nsmul X hij.le,←sub_eq_add_neg]
  exact hφ j i he


end
end Dial

end ReciprocalSums.CrossPrime.Triad.Duo
end
