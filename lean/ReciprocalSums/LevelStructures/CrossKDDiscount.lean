import ReciprocalSums.LevelStructures.CrossKDTicket
import ReciprocalSums.PrincipalSeries.Discount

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
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial (scaled_rank)
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (credit)
namespace Dial
variable {R W:Type} [CommRing R] [Algebra O R] [CommRing W] [Algebra O W]
    {α β:k} {e:ℕ} {J I J':Type} [AddCommGroup I] [Fintype J] [Fintype J']
    {a:I→R} {a':I→W} {s t:G→I}
    (M:Dial J R) (N:Dial J' W)
    (hα:α≠0) (hm:β≠0) (hl:α≠β)

def carry (P:R→+*W) : Tangent W α β e →+ Tangent R α β e :=
  AddMonoidHom.mk' (fun f=>f.comp P.toAddMonoidHom) (fun _ _=>AddMonoidHom.ext fun _=>rfl)

theorem carry_inj {P:R→+*W} (hs:Function.Surjective P) :
    Function.Injective (carry (α:=α) (β:=β) (e:=e) P) := by
  intro f g he
  apply AddMonoidHom.ext
  intro x
  obtain ⟨x,rfl⟩:=hs x
  exact congrArg (fun h:Tangent R α β e=>h x) he

theorem carry_spin {P:R→+*W} (hP:∀j,P (a j)=a' j)
    (f:Tangent W α β e) (g:G) :
    carry P (spin a' t α β e g f) = spin a t α β e g (carry P f) := by
  apply AddMonoidHom.ext
  intro x
  change spin a' t α β e g f (P x) = _
  rw [spin_at,spin_at]
  change _ = vectors α β e g (f (P (a (t g)*x)))
  rw [map_mul P,hP]

theorem carry_exact {P:R→+*W} (hP:∀j,P (a j)=a' j)
    (ha:Wave e a) (ha':Wave e a') (ht:Hand t) {Y:G→Tangent W α β e}
    (hY:Exact (rotor hα hm hl ha' ht) Y) :
    Exact (rotor hα hm hl ha ht) (carry P ∘ Y) := by
  obtain ⟨v,hv⟩:=hY
  refine ⟨carry P v, fun g=>?_⟩
  change carry P (Y g) = spin a t α β e g (carry P v)-carry P v
  rw [hv]
  change carry P (spin a' t α β e g v-v)=_
  rw [map_sub,carry_spin hP]

theorem scaled_spin (x:W) (f:Tangent W α β e) (g:G) :
    pre x (spin a' t α β e g f) = spin a' t α β e g (pre x f) := by
  apply AddMonoidHom.ext
  intro y
  change vectors α β e g (f (a' (t g)*(x*y)))=vectors α β e g (f (x*(a' (t g)*y)))
  rw [mul_left_comm]

theorem scaled_exact (x:R) (ha:Wave e a) (ht:Hand t) {Y:G→Tangent R α β e}
    (hY:Exact (rotor hα hm hl ha ht) Y) :
    Exact (rotor hα hm hl ha ht) (pre x ∘ Y) := by
  obtain ⟨v,hv⟩:=hY
  refine ⟨pre x v, fun g=>?_⟩
  change pre x (Y g) = spin a t α β e g (pre x v)-pre x v
  rw [hv]
  change pre x (spin a t α β e g v-v)=_
  rw [map_sub,scaled_spin]

def stages (Y:G→Tangent W α β e) : W →+ (G→Tangent W α β e) :=
  AddMonoidHom.mk' (fun x=>pre x ∘ Y) (by
    intro x y
    funext g
    apply AddMonoidHom.ext
    intro t
    change Y g ((x+y)*t) = Y g (x*t)+Y g (y*t)
    rw [add_mul,map_add])

theorem One_stages (ha':Wave e a') (ht:Hand t) {Y:G→Tangent W α β e}
    (hY:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.One (rotor hα hm hl ha' ht) Y) (x:W) :
    ReciprocalSums.EllipticCurves.Tower.Binary.Duo.One (rotor hα hm hl ha' ht) (stages Y x) := by
  refine ⟨fun g=>(hY.near g).mono fun u hu=>congrArg (pre x) hu,fun g h=>?_⟩
  change pre x (Y (g*h))=pre x (Y g)+spin a' t α β e g (pre x (Y h))
  rw [hY.add,map_add]
  exact congrArg (pre x (Y g)+·) (scaled_spin x _ _)

variable [Fintype I]

/-- Equality of cups uses the atom expansion.  There is no division
by the order of the clock group or by its conductor. -/
theorem carry_cup {P:R→+*W} (hP:∀j,P (a j)=a' j)
    (ha:Wave e a) (ha':Wave e a') (hs:Hand s) (ht:Hand t) (ho:∀g,s g+t g=0)
    (x:R) (D:Board α β s e) (Y:G→Tangent W α β e) :
    ((Dial.pair M) hα hm hl ha hs ht ho).cup ((Dial.source M) a x D) (carry P ∘ Y) =
      ((Dial.pair N) hα hm hl ha' hs ht ho).cup ((Dial.source N) a' (P x) D) Y := by
  funext g f
  change (Dial.chord M) hα hm hl e ((Dial.source M) a x D g) (spin a t α β e g (carry P (Y f)))=
    (Dial.chord N) hα hm hl e ((Dial.source N) a' (P x) D g) (spin a' t α β e g (Y f))
  rw [←carry_spin hP]
  simp only [source,map_sum,apply_sum_hom,left_atom]
  apply Finset.sum_congr rfl
  intro i _
  change weil hα hm hl e (flux D g i) (spin a' t α β e g (Y f) (P (x*a i))) = _
  rw [map_mul P,hP]

/-- A low class is legitimate if its pullback is the specified actual
high class up to a coboundary, with one common scalar. -/
def Descends (ha:Wave e a) (ht:Hand t) (P:R→+*W) (δ:R)
    (E:Board α β t e) (Y:G→Tangent W α β e) : Prop :=
  Exact (rotor hα hm hl ha ht) ((Dial.source M) a δ E - carry P ∘ Y)

theorem Descends.scaled {P:R→+*W} {δ:R}
    {ha:Wave e a} {ht:Hand t} {E:Board α β t e} {Y:G→Tangent W α β e}
    {M:Dial J R} {hα:α≠0} {hm:β≠0} {hl:α≠β}
    (h:Descends M hα hm hl ha ht P δ E Y) (x:R) :
    Descends M hα hm hl ha ht P (x*δ) E (stages Y (P x)) := by
  have he:pre x ∘ ((Dial.source M) a δ E - carry P ∘ Y)=
      (Dial.source M) a (x*δ) E - carry P ∘ stages Y (P x) := by
    funext g
    simp only [Function.comp_apply,Pi.sub_apply,map_sub]
    congr 1
    · simp only [source,map_sum,pre_atom,mul_assoc]
    · apply AddMonoidHom.ext
      intro u
      change Y g (P (x*u))=Y g (P x*P u)
      rw [map_mul]
  unfold Descends
  rw [←he]
  exact scaled_exact hα hm hl x ha ht h

theorem Descends.neutral {P:R→+*W} {δ:R}
    {ha:Wave e a} {ht:Hand t} {E:Board α β t e} {Y:G→Tangent W α β e}
    {M:Dial J R} {hα:α≠0} {hm:β≠0} {hl:α≠β}
    (h:Descends M hα hm hl ha ht P δ E Y) (hP:∀j,P (a j)=a' j)
    (hp:Function.Surjective P) (ha':Wave e a') (hs:Hand s) (ho:∀g,s g+t g=0)
    (D:Board α β s e) (x y:W) :
    neutral e (((Dial.pair N) hα hm hl ha' hs ht ho).cup ((Dial.source N) a' x D) (stages Y y)) := by
  obtain ⟨x,rfl⟩:=hp x
  obtain ⟨y,rfl⟩:=hp y
  rw [←carry_cup M N hα hm hl hP ha ha' hs ht ho x D]
  have h₀:=(Dial.source_neutral M) hα hm hl ha hs ht ho x (y*δ) D E
  have h₁:=((Dial.pair M) hα hm hl ha hs ht ho).exact_right ((Dial.source_one M) hα hm hl ha hs x D)
    (h.scaled y)
  rw [Pair.sub_right] at h₁
  simpa only [sub_sub_cancel] using h₀.sub h₁

theorem Descends.paid {P:R→+*W} {δ:R}
    {ha:Wave e a} {ht:Hand t} {E:Board α β t e} {Y:G→Tangent W α β e}
    {M:Dial J R} {hα:α≠0} {hm:β≠0} {hl:α≠β}
    (h:Descends M hα hm hl ha ht P δ E Y) (hP:∀j,P (a j)=a' j)
    (ha':Wave e a') {x:R} (hx:Exact (rotor hα hm hl ha' ht) (stages Y (P x))) :
    Exact (rotor hα hm hl ha ht) ((Dial.source M) a (x*δ) E) := by
  obtain ⟨p,hp⟩:=h.scaled x
  obtain ⟨q,hq⟩:=carry_exact hα hm hl hP ha ha' ht hx
  refine ⟨p+q,fun g=>?_⟩
  have he:=hp g
  rw [Pi.sub_apply,hq] at he
  rw [sub_eq_iff_eq_add.mp he,point,point,point,map_add]
  abel

theorem Descends.chosen {P:R→+*W} {δ:R}
    {ha:Wave e a} {ht:Hand t} {E:Board α β t e} {Y:G→Tangent W α β e}
    {M:Dial J R} {hα:α≠0} {hm:β≠0} {hl:α≠β}
    (h:Descends M hα hm hl ha ht P δ E Y) (hP:∀j,P (a j)=a' j)
    (ha':Wave e a') (V:Finset R)
    (hv:∀x∈V,∀y∈V,Exact (rotor hα hm hl ha ht) ((Dial.source M) a ((x-y)*δ) E)→x=y) :
    ∃T:Finset W,T.card=V.card ∧
      ∀x∈T,∀y∈T,Exact (rotor hα hm hl ha' ht) (stages Y (x-y)) → x=y := by
  have ht₀ (x:R) (hx:x∈V) (y:R) (hy:y∈V)
      (he:Exact (rotor hα hm hl ha' ht) (stages Y (P x-P y))) : x=y :=
    hv x hx y hy (h.paid hP ha' (x:=x-y) (by rw [map_sub]; exact he))
  refine ⟨V.image P,Finset.card_image_iff.mpr ?_,?_⟩
  · intro x hx y hy he
    refine ht₀ x hx y hy ?_
    rw [he,sub_self,map_zero]
    exact ⟨0,fun g=>by rw [point,map_zero,sub_zero]; rfl⟩
  · intro x hx y hy he
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨v,hv',rfl⟩:=Finset.mem_image.mp hy
    exact congrArg P (ht₀ u hu v hv' he)


theorem discount {α₀ β₀:ℚ} (h₂:(α₀:k)≠0) (h₀:(β₀:k)≠0) (h₁:(α₀:k)≠(β₀:k))
    {n h c l c₀ l₀:ℕ} {j:I} {ζ:PadicAlgCl 2} {u:ZMod (2^n)→ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate.U n} {g:ZMod (2^n)→G} {f:G} {x:L}
    {Z:Points (α₀:ℂ_[2]) (β₀:ℂ_[2])→+ℂ_[2]} (sample:RadicalFrame α₀ β₀)
    (ha:Wave e a) (ha':Wave e a') (hs:Axis s j ζ)
    (ht:Hand t) (ho:∀σ,s σ+t σ=0) {y:G} (hy:s (y*y)=j)
    (hj:j+j=0) (hmiddle:a' j= -1)
    (mark:ReciprocalSums.DescentCohomology.LocalTwo.Unram.High.Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hx:Normal f (2^h) x) (hZ:Triad.NormalLog (α:=α₀) (β:=β₀) Z) (ss:Packet α₀ β₀)
    (D:Board (α₀:k) (β₀:k) s e) (hD:UnitRow α₀ β₀ g ζ Z f x h s j a' e D)
    {z:R} {P:R→+*W} {δ:O} (hδ:δ≠0) (hP:∀i,P (a i)=a' i)
    (hp:Function.Surjective P)
    (hTag:Tag R (Fintype.card J) n c₀ l (algebraMap O R δ*z))
    (hLow:Tag W (Fintype.card J') n c l₀ 0)
    (E:Board (α₀:k) (β₀:k) t e) (hy':(Dial.Detected M) h₂ h₀ h₁ ha ht n E z)
    {Y:G→Tangent W (α₀:k) (β₀:k) e} (hY:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.One (rotor h₂ h₀ h₁ ha' ht) Y)
    (hd:(Dial.Descends M) h₂ h₀ h₁ ha ht P (algebraMap O R δ) E Y)
    {ι:Type} (X:ι→G→Tangent W (α₀:k) (β₀:k) e)
    (hX:∀i,ReciprocalSums.EllipticCurves.Tower.Binary.Duo.One (rotor h₂ h₀ h₁ ha' hs.toHand) (X i))
    (he:∀i v,neutral e (((Dial.pair N) h₂ h₀ h₁ ha' hs.toHand ht ho).cup (X i) (stages Y v))) :
    ∃φ:ι→Fin (2^(e*(Fintype.card J'-imageRank z)+6*Fintype.card J'+c*Fintype.card J'+l*imageRank z)),
    ∀i i',φ i=φ i'→∃v p,X i-X i'=(Dial.source N) a' v D+point (rotor h₂ h₀ h₁ ha' hs.toHand) p:=by
  obtain ⟨U,_,hU,_,hu,_⟩:=hLow e
  obtain ⟨_,vvA,_,hA,_,hA'⟩:=hTag e
  obtain ⟨w,hw,hbound⟩:=hy'
  rw [scaled_rank M.b hδ] at hA
  have hv:∀r∈vvA,∀v∈vvA,Exact (rotor h₂ h₀ h₁ ha ht)
      ((Dial.source M) a ((r-v)*algebraMap O R δ) E) → r = v := by
    intro r hr v hv he
    apply hA' (algebraMap O R δ*w)
      (by rw [←mul_sub]; exact dvd_mul_of_dvd_right hw _) r hr v hv
    convert hbound _ he using 1
    ring
  obtain ⟨B,hB,hB'⟩:=hd.chosen hP ha' vvA hv
  have hB₀:2^((e-l)*imageRank z)≤B.card:=hA.trans_eq hB.symm
  letI:=finite_tangent N.b h₂ h₀ h₁ e
  refine ((Dial.pair N) h₂ h₀ h₁ ha' hs.toHand ht ho).taring
    (F:=(Dial.voice N) a' D) (H:=stages Y) X
    (fun v=>(Dial.source_one N) h₂ h₀ h₁ ha' hs.toHand v D)
    (One_stages h₂ h₀ h₁ ha' ht hY)
    (Descends.neutral N hd hP hp ha' hs.toHand ho D) hX he U B ?_ hB'
    (credit hU hB₀ (fixed_count h₂ h₀ h₁ ha' hs.toHand N.b
      (g:=y) (by rw [hy,hmiddle]))
      (fixed_count h₂ h₀ h₁ ha' ht N.b
        (g:=y) (by rw [resonance hs ht hj ho hy,hmiddle])) (order_tangent N.b h₂ h₀ h₁ e))
  intro v hv r hr h
  apply hu v hv r hr
  exact unit_test N h₂ h₀ h₁ ha' hs hmiddle mark hζ hx ss hD (v-r) h

end Dial

end ReciprocalSums.CrossPrime.Triad.Duo
end
