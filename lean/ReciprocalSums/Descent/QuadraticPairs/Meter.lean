import ReciprocalSums.Descent.QuadraticPairs.Detect
import ReciprocalSums.LocalOperators.BeamTag

/-! From the actual addressed, reconstructed sheet to the local index
of an arbitrary prescribed primitive Kummer row.  The tame height may
grow after fixing e, n and the distinguished quotient. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.DescentCohomology ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Wire
open ReciprocalSums.EllipticCurves.Center.Receiver CM CM.AxisPair CM.AxisPair.Solving
open ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Ink ReciprocalSums.Selmer Filter Finset
open ReciprocalSums.DescentCohomology.Pass.Lens (Address)
open scoped Classical Topology
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
local notation "A" => PadicAlgCl 2
local notation "C" => ℂ_[2]
variable {m ε:ℚ} {K n j:ℕ} {Z:Points (m:C)→+C}
    {f:G} {v:ℕ→Unram.L} {γ:I (n+1)→G} {α:I (n+1)→Tate.U (n+1)} {ζ:A}
    {t:G→*Multiplicative (I (n+1))} {h:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    {p:∀i,G→*Multiplicative (I (h i))} {B:∀i,Address n (h i)→Geom (m:k)}
    {P:I (n+1)→Tape} {u c₀:Oˣ} {π:ArithmeticFiber n}

namespace Dial
variable {J V B₀:Type} [Fintype J] [CommRing V] [Algebra O V]
    [Fintype B₀] [AddCommGroup B₀]

def Priced (M:Dial J V) (hm:(m:k)≠0) (hl:(m:k)≠1)
    (t:G→B₀) (Y:B₀→Geom (m:k)) (a:B₀→V) (z:V) (n e:ℕ) : Prop :=
  ∀(ha:Wave e a) (ht:Hand t) (D:Board (m:k) t e),
    (∀i,(2:ℕ)^e • D.val i=Y i) → M.Detected hm hl ha ht n D z

end Dial

namespace Physical

def way (r:Bool) (B:Type) [AddCommGroup B] : B ≃+ B:=
  if r then AddEquiv.neg B else AddEquiv.refl B

theorem way_way (r:Bool) {B:Type} [AddCommGroup B] (x:B) : way r B (way r B x)=x:=by
  cases r
  · rfl
  exact neg_neg x

theorem way_mid (r:Bool) {B:Type} [AddCommGroup B] (x:B) (hx:x+x=0) : way r B x=x:=by
  cases r
  · rfl
  exact neg_eq_of_add_eq_zero_left hx

theorem way_map (r:Bool) {B F:Type} [AddCommGroup B] [AddCommGroup F]
    (p:B→+F) (x:B) : way r F (p (way r B x))=p x:=by
  cases r
  · rfl
  exact (congrArg Neg.neg (map_neg p x)).trans (neg_neg _)

theorem way_trace (r:Bool) {B F T:Type} [AddCommGroup B] [AddCommGroup F]
    [AddCommGroup T] [Fintype B] (p:B→+F) (Y:B→T) (l:ℕ) (d:B) (hd:d+d=0) :
    Tr (p.comp (way r B).toAddMonoidHom) _
      (l • (fun i=>Y (way r B i)-Y (way r B (i+d))))=
    Tr p _ (l • (fun i=>Y i-Y (i+d))):=by
  funext w
  change Integral.pile (p.comp (way r B).toAddMonoidHom) (l • (fun i=>Y (way r B i)-Y (way r B (i+d)))) w=
    Integral.pile p (l • (fun i=>Y i-Y (i+d))) w
  unfold Integral.pile
  conv_rhs=>rw [←Equiv.sum_comp (way r B).toEquiv]
  refine Finset.sum_congr rfl fun i _=>?_
  simp only [Pi.smul_apply,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
    map_add,way_mid r d hd]
  rfl

def entry (r:Bool) (P:I (n+1)→Tape):I (n+1)→Tape:=if r then flippedRow P else P

variable (L₀:Lens π) (hj:0<j) (φ:PowerSeries (Store n)→+*L₀.space j)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (L₀.raised j) g)
    (hm:(m:k)≠0) (hl:(m:k)≠1)

include hφ in
theorem price_sheet (r:Bool) (sample:Sample K ε m)
    (ht:Measured n ζ t) (mark:High.Mark ζ α γ)
    (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ))
    (hx:Compatible f v) (hZ:NormalLog (m:=m) Z)
    (hd:Pulse.DeepReads m n f v Z γ ζ c₀ h U₀ t p B P u) (e:ℕ) :
    ∀ᶠ i in U₀,(dial L₀ hj).Priced hm hl ((way r _) ∘ coords t (p i)) (B i ∘ way r _)
      (L₀.unbeam u j (h i)) (φ (wheel n (stamp (entry r P)))) (n+1) e:=by
  have read:∀ᶠ b:ℕ in atTop,∀z:Address n b→O,
      (∀l,wrap b∣P (Pulse.unbeam u (n+1) l)-stamp (fun i:I b=>z (l,i))) →
      (2:L₀.space j)^e∣(∑i,z i • L₀.unbeam u j b (way r _ i))-φ (wheel n (stamp (entry r P))):=by
    cases r
    · filter_upwards [L₀.from_sheet u φ hφ hj e] with b hb
      exact fun z=>hb z P
    filter_upwards [L₀.from_sheet_flip u φ hφ hj e] with b hb
    exact fun z=>hb z P
  obtain ⟨b,hn,hlow,hkeep,hread⟩:=((eventually_ge_atTop (n+1)).and ((L₀.turns hj e).and
    ((L₀.unbeam_keep u hj e).and read))).exists
  obtain ⟨p',z,Q,hp,hi,hz,_,_,hQ,hrest⟩:=hd b hn
  have hbaxis:=ht.axis hp hi hn
  let a:=L₀.unbeam u j b ∘ way r (Address n b)
  have hbo:Wave e a:=by
    refine ⟨by simp only [a,Function.comp_apply,map_zero,L₀.unbeam_origin],fun i l=>?_⟩
    simp only [a,Function.comp_apply,map_add]
    exact L₀.unbeam_law u hlow _ _
  have hflip:∀i,a (i+halfAddress n b)= -a i:=by
    intro i
    simp only [a,Function.comp_apply,map_add,way_mid r _ (half_twice n b)]
    exact L₀.unbeam_flip u j b _
  filter_upwards [hrest e] with i hlocal
  obtain ⟨hb,hp',hprice⟩:=hlocal
  intro ha hs D hD
  have hmap:∀σ,keep (n+1) hb (coords t (p i) σ)=coords t p' σ:=by
    intro σ
    have h' :=keep_combine hb t (p i)
    rw [hp'] at h'
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h' σ)
  let cut:=(keep (n+1) hb).comp (way r (Address n (h i))).toAddMonoidHom
  have hcut:∀σ,cut (((way r _) ∘ coords t (p i)) σ)=coords t p' σ:=by
    intro σ
    simp only [cut,Function.comp_apply,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
      way_way,hmap]
  have hmatch:∀j',(2:L₀.space j)^e∣L₀.unbeam u j (h i) j' - a (cut j'):=by
    intro j'
    simp only [a,cut,Function.comp_apply,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
      way_map]
    exact hkeep _ hb _
  refine (dial L₀ hj).detect hm hl sample mark hζ (hx.2 b).1 hZ cut
    hcut hmatch ha hbo hs hbaxis (half_twice n _) (half_twice n _)
    (L₀.unbeam_flip u j _) hflip (middle c₀ n b) hQ D ?_
    _ (hread z hz)
  simp only [hD,Function.comp_apply,←mul_smul]
  unfold cut
  rw [way_trace r (keep (n+1) hb) (B i) _ _ (half_twice n _)]
  rw [mul_smul]
  exact hprice


def Marks {j':ℕ} (M:Dial (L₀.Index j) (L₀.space j)) (a:Address n j'→L₀.space j)
    (Y:Address n j'→Geom (m:k)) (t:G→Address n j') (e C₀:ℕ)
    (γ:I (n+1)→G) (ζ:A) (f:G) (x:Unram.L) (Z:Points (m:C)→+C)
    (z:L₀.space j) : Prop :=
  ∃(ha:Wave e a) (ht:Hand t),∀ (s:G→Address n j') (hs:Hand s) (ho:∀σ,s σ+t σ=0),
    (∃D:Board (m:k) s e,UnitRow m γ ζ Z f x j' s (halfAddress n j') a e D) ∧
    ∀D:Board (m:k) s e,UnitRow m γ ζ Z f x j' s (halfAddress n j') a e D→
    ∀Y':Board (m:k) t e,(∀i,(2:ℕ)^e • Y'.val i=Y i)→
    ∀{ι:Type} (X:ι→G→Tangent (L₀.space j) (m:k) e),
       (∀i,One (rotor hm hl ha hs) (X i))→
       (∀i v,neutral e ((M.pair hm hl ha hs ht ho).cup (X i) (M.source a v Y')))→
    ∃φ:ι→Fin (2^(e*(Fintype.card (L₀.Index j)-imageRank z)+C₀)),
      ∀i j,φ i=φ j→∃v p,X i-X j=M.source a v D+point (rotor hm hl ha hs) p

include hφ in
theorem meter (r:Bool) (sample:Sample K ε m)
    (ht:Measured n ζ t) (mark:High.Mark ζ α γ) (hn:0<n)
    (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ))
    (hf:cyclo 2 f) (hfix:f ζ=ζ)
    (hx:Compatible f v) (hZ:NormalLog (m:=m) Z)
    (hh:Tendsto h U₀ atTop)
    (hp:∀ᶠ i in U₀,IsLocallyConstant (p i) ∧ ∀σ∈inertia,p i σ=1)
    (hd:Pulse.DeepReads m n f v Z γ ζ c₀ h U₀ t p B P u) :
    ∃C₀:ℕ,∀e:ℕ,∀ᶠ i in U₀,Marks L₀ hm hl (dial L₀ hj) (L₀.unbeam u j (h i)) (B i ∘ way r _)
      ((way r _) ∘ coords t (p i)) e C₀ γ ζ f (v (h i)) Z (φ (wheel n (stamp (entry r P)))) :=by
  let M:=dial L₀ hj
  let z:=φ (wheel n (stamp (entry r P)))
  obtain ⟨c,l,hTag⟩:=M.tag (n+1) z
  let J:=Fintype.card (L₀.Index j)
  refine ⟨6*J+c*J+l*imageRank z,fun e=>?_⟩
  filter_upwards [hp,hh.eventually (eventually_ge_atTop (n+1)),hh.eventually (L₀.turns hj e),
    price_sheet L₀ hj φ hφ hm hl r sample ht mark hζ hx hZ hd e] with i hi hbig hperiod hprice
  let a:=L₀.unbeam u j (h i)
  have ha:Wave e a:=⟨L₀.unbeam_origin u j _,L₀.unbeam_law u hperiod⟩
  have haxis:Axis ((way r _) ∘ coords t (p i)) (halfAddress n (h i)) ζ:=by
    cases r
    · exact ht.axis hi.1 hi.2 hbig
    exact (ht.axis hi.1 hi.2 hbig).minus (half_twice n _)
  refine ⟨ha,haxis.toHand,fun s hs ho=>?_⟩
  have hs':=haxis.opposite hs (half_twice n _) (fun σ=>(add_comm _ _).trans (ho σ))
  have hmid:a (halfAddress n (h i))= -1:=L₀.unbeam_mid u j _
  refine ⟨unit_row sample ha hs' (half_twice n _) hmid mark hζ hf hfix (exposed hbig _)
    (hx.2 _).1 hZ hm hl,?_⟩
  intro D hD Y hY ι X hX he
  rw [←Nat.add_assoc,←Nat.add_assoc]
  exact M.ticket hm hl sample ha hs' haxis.toHand ho (hs'.center_square mark hζ hn)
    (half_twice n _) hmid mark hζ (hx.2 _).1 hZ D hD hTag Y (hprice ha haxis.toHand Y hY) X hX he


end Physical
end ReciprocalSums.EllipticCurves.Tower.Binary.Duo
end
